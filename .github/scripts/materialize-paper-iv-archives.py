#!/usr/bin/env python3
"""Reassemble frozen ZIPs without extraction, symlinks or file replacement.

All parts are checked before installation. Each complete archive is staged in
its destination directory, verified, fsynced and atomically installed by a hard
link. Directory-relative O_NOFOLLOW operations protect every path component.
"""
from __future__ import annotations

import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import secrets
import stat

ROOT = Path(__file__).resolve().parents[2]
PARTS = PurePosixPath("archives/PSD-QUADRATIC-IV/archive-parts")
MANIFEST = PARTS / "manifest.json"
SCHEMA = "paper-iv-archive-parts-v1"
MAX_PART_BYTES = 8 * 1024 * 1024
DESTINATIONS = {
    "archives/PSD-QUADRATIC-IV/psd-quadratic-paper-iv-v1.0.2.zip",
    "preprints/PAPER_IV/05_formalization/psd-iv-formal-preprint-1.0.2.zip",
}
# The frozen transport manifest records the paths used before the 2026-12-13
# restructuring; they are mapped through the repository's path migration table.
MIGRATION = "publication/PATH_MIGRATION_2026-12-13.json"
DIRECTORY_FLAGS = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW


def relative_path(name):
    if not isinstance(name, str) or not name or "\\" in name or "\0" in name:
        raise ValueError("Invalid transport path")
    path = PurePosixPath(name)
    if path.is_absolute() or ".." in path.parts or not path.parts or path.as_posix() != name:
        raise ValueError("Unsafe transport path: " + name)
    return path


@contextmanager
def parent_directory(root_fd, name, create=False):
    path = relative_path(name)
    directory = os.dup(root_fd)
    try:
        for component in path.parts[:-1]:
            if create:
                try:
                    os.mkdir(component, mode=0o755, dir_fd=directory)
                except FileExistsError:
                    pass
            child = os.open(component, DIRECTORY_FLAGS, dir_fd=directory)
            os.close(directory)
            directory = child
        yield directory, path.name
    finally:
        os.close(directory)


@contextmanager
def regular_file(root_fd, name):
    with parent_directory(root_fd, name) as (directory, basename):
        descriptor = os.open(basename, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK,
                             dir_fd=directory)
    with os.fdopen(descriptor, "rb") as stream:
        if not stat.S_ISREG(os.fstat(stream.fileno()).st_mode):
            raise ValueError("Transport member is not a regular file: " + name)
        yield stream


def validate_record(record, label):
    if not isinstance(record, dict) or type(record.get("bytes")) is not int or record["bytes"] <= 0:
        raise ValueError("Invalid byte count: " + label)
    if not isinstance(record.get("sha256"), str) or not re.fullmatch(r"[0-9a-f]{64}", record["sha256"]):
        raise ValueError("Invalid SHA-256: " + label)
    if "git_blob_sha" in record and (not isinstance(record["git_blob_sha"], str) or
                                     not re.fullmatch(r"[0-9a-f]{40}", record["git_blob_sha"])):
        raise ValueError("Invalid Git blob identifier: " + label)


def fingerprint(record):
    return hashlib.sha256(), hashlib.sha1(f"blob {record['bytes']}\0".encode())


def check_fingerprint(record, size, hashes, label):
    if size != record["bytes"] or hashes[0].hexdigest() != record["sha256"]:
        raise ValueError("Missing or changed frozen bytes: " + label)
    if "git_blob_sha" in record and hashes[1].hexdigest() != record["git_blob_sha"]:
        raise ValueError("Git blob identifier differs: " + label)


def copy_checked(root_fd, record, name, output=None, aggregate=None):
    hashes, size = fingerprint(record), 0
    with regular_file(root_fd, name) as stream:
        if os.fstat(stream.fileno()).st_size != record["bytes"]:
            raise ValueError("Frozen member size differs: " + name)
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            size += len(block)
            if size > record["bytes"]:
                raise ValueError("Frozen member grew during verification: " + name)
            for digest in hashes:
                digest.update(block)
            if output is not None:
                output.write(block)
            if aggregate is not None:
                for digest in aggregate:
                    digest.update(block)
    check_fingerprint(record, size, hashes, name)
    return size


def read_migration(root_fd):
    with regular_file(root_fd, MIGRATION) as stream:
        table = json.load(stream)
    files, directories = table["files"], table["directories"]

    def migrate(name):
        relative_path(name)
        if name in files:
            return files[name]
        for old in sorted(directories, key=len, reverse=True):
            if name == old or name.startswith(old + "/"):
                return directories[old] + name[len(old):]
        return name
    return migrate


def read_plan(root_fd):
    migrate = read_migration(root_fd)
    with regular_file(root_fd, str(MANIFEST)) as stream:
        manifest = json.load(stream)
    if not isinstance(manifest, dict) or manifest.get("schema") != SCHEMA:
        raise ValueError("Unexpected archive transport schema")
    artifacts = manifest.get("artifacts")
    if not isinstance(artifacts, list) or len(artifacts) != 2:
        raise ValueError("Unexpected archive transport inventory")
    destinations, all_parts = set(), set()
    for artifact in artifacts:
        validate_record(artifact, "archive")
        destination = migrate(artifact.get("destination"))
        artifact["destination"] = destination
        relative_path(destination)
        if destination not in DESTINATIONS or destination in destinations:
            raise ValueError("Unexpected or duplicate archive destination")
        destinations.add(destination)
        parts = artifact.get("parts")
        if not isinstance(parts, list) or not parts:
            raise ValueError("Missing archive parts")
        for index, part in enumerate(parts, 1):
            validate_record(part, "part")
            name = migrate(part.get("path"))
            part["path"] = name
            relative_path(name)
            expected = str(PARTS / f"{PurePosixPath(destination).name}.part{index:03d}")
            if name != expected or name in all_parts or part["bytes"] > MAX_PART_BYTES:
                raise ValueError("Unexpected, duplicate, out-of-order, or oversized archive part")
            all_parts.add(name)
        if sum(part["bytes"] for part in parts) != artifact["bytes"]:
            raise ValueError("Archive byte count differs from its parts")
    if destinations != DESTINATIONS:
        raise ValueError("Incomplete archive transport inventory")
    return artifacts


def existing_archive(root_fd, artifact):
    try:
        copy_checked(root_fd, artifact, artifact["destination"])
        return True
    except FileNotFoundError:
        return False


def stage_archive(root_fd, artifact):
    with parent_directory(root_fd, artifact["destination"], create=True) as (parent, basename):
        directory = os.dup(parent)
        temporary = basename + "." + secrets.token_hex(16) + ".tmp"
        created = False
        try:
            descriptor = os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                                 0o600, dir_fd=directory)
            created = True
            hashes, size = fingerprint(artifact), 0
            with os.fdopen(descriptor, "wb") as output:
                for part in artifact["parts"]:
                    size += copy_checked(root_fd, part, part["path"], output, hashes)
                check_fingerprint(artifact, size, hashes, artifact["destination"])
                output.flush()
                os.fsync(output.fileno())
            return directory, temporary, basename, artifact
        except BaseException:
            if created:
                try:
                    os.unlink(temporary, dir_fd=directory)
                except FileNotFoundError:
                    pass
            os.close(directory)
            raise


def materialize(root):
    root = root.resolve(strict=True)
    root_fd = os.open(root, DIRECTORY_FLAGS)
    staged, results = [], []
    try:
        artifacts = read_plan(root_fd)
        present = []
        # Existing archives never exempt their repository parts from validation.
        for artifact in artifacts:
            for part in artifact["parts"]:
                copy_checked(root_fd, part, part["path"])
            present.append(existing_archive(root_fd, artifact))
        for artifact, exists in zip(artifacts, present):
            if not exists:
                staged.append(stage_archive(root_fd, artifact))
        # Both complete archives have been verified before the first installation.
        installed = set()
        for directory, temporary, basename, artifact in staged:
            try:
                os.link(temporary, basename, src_dir_fd=directory, dst_dir_fd=directory,
                        follow_symlinks=False)
                os.fsync(directory)
                installed.add(artifact["destination"])
            except FileExistsError:
                if not existing_archive(root_fd, artifact):
                    raise RuntimeError("Archive disappeared during concurrent installation")
        for artifact in artifacts:
            if not existing_archive(root_fd, artifact):
                raise RuntimeError("Installed archive is missing")
            results.append({"destination": artifact["destination"], "bytes": artifact["bytes"],
                            "sha256": artifact["sha256"], "status": "MATERIALIZED" if
                            artifact["destination"] in installed else "ALREADY_VERIFIED"})
        return {"status": "PASS", "artifacts": results}
    finally:
        for directory, temporary, _, _ in staged:
            try:
                os.unlink(temporary, dir_fd=directory)
            except FileNotFoundError:
                pass
            finally:
                os.close(directory)
        os.close(root_fd)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", "--repository-root", dest="repository_root",
                        type=Path, default=ROOT)
    arguments = parser.parse_args()
    print(json.dumps(materialize(arguments.repository_root), indent=2))

