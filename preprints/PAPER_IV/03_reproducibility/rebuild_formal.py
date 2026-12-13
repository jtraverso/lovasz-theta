#!/usr/bin/env python3
"""Reproduce Paper IV in a fresh directory, using only pinned dependency caches.

The distribution is read-only. Every supplied local Lean module is compiled,
including diagnostics outside the public API, before the aggregate, exhaustive
export and independent public-import gates run. Python 3.11 or later is required.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import time
import tomllib

PAPER = Path(__file__).resolve().parents[1]
SOURCE = PAPER / "05_formalization/source"
VERSION = "4.35.0-rc3"
TOOLCHAIN = "leanprover/lean4:v" + VERSION
LEAN_COMMIT = "470d5ce1400764999581fd26d5d72b00d990b0f4"
MATHLIB = "c55e6e786f49471c72fbddbec5415808896aec1e"
PERMITTED = ["Classical.choice", "Quot.sound", "propext"]
IGNORED = {".lake", ".git", "__pycache__", "runtime"}


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def run(command, cwd, environment, log):
    started = time.monotonic()
    with log.open("w") as stream:
        completed = subprocess.run(command, cwd=cwd, env=environment,
                                   stdout=stream, stderr=subprocess.STDOUT)
    if completed.returncode:
        print(log.read_text(errors="replace")[-8000:], file=sys.stderr)
        raise RuntimeError(f"Command failed ({completed.returncode}); see {log}")
    return {"command": command, "exit_code": 0,
            "seconds": round(time.monotonic() - started, 3),
            "log": log.name, "log_sha256": sha(log)}


def check_source_manifest(source):
    path = source / "SOURCE-MANIFEST.json"
    manifest = json.loads(path.read_text())
    entries = manifest.get("files")
    if not isinstance(entries, list) or not entries:
        raise ValueError("Source manifest must contain a nonempty file inventory")
    recorded = set()
    for entry in entries:
        rel = PurePosixPath(entry["path"])
        if (rel.is_absolute() or ".." in rel.parts or set(rel.parts) & IGNORED
                or rel.as_posix() != entry["path"] or entry["path"] in recorded):
            raise ValueError("Unsafe or duplicate source manifest path: " + entry["path"])
        recorded.add(entry["path"])
        member = source / rel
        if (not member.is_file() or member.is_symlink()
                or source not in member.resolve().parents):
            raise ValueError("Missing or nonregular frozen source: " + entry["path"])
        if sha(member) != entry["sha256"] or member.stat().st_size != entry["bytes"]:
            raise ValueError("Distributed source differs from its freeze: " + entry["path"])
    materialized = set()
    for name, entry in manifest.get("materialized_files", {}).items():
        rel = PurePosixPath(name)
        if (rel.is_absolute() or ".." in rel.parts or set(rel.parts) & IGNORED
                or rel.as_posix() != name or name in recorded):
            raise ValueError("Unsafe materialized source path: " + name)
        member = source / rel
        if member.exists() or member.is_symlink():
            if (not member.is_file() or member.is_symlink()
                    or source not in member.resolve().parents
                    or member.stat().st_size != entry["bytes"] or sha(member) != entry["sha256"]):
                raise ValueError("Materialized source differs from its freeze: " + name)
            materialized.add(name)
    actual = {p.relative_to(source).as_posix() for p in source.rglob("*")
              if p.is_file() and p != path
              and not set(p.relative_to(source).parts) & IGNORED}
    if actual != recorded | materialized:
        raise ValueError("Source manifest is not exhaustive: " + repr(sorted(actual ^ (recorded | materialized))))
    return sha(path)


def check_pins(project):
    if (project / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise ValueError("The frozen Lean toolchain pin is incorrect")
    config = tomllib.loads((project / "lakefile.toml").read_text())
    mathlib = [r for r in config.get("require", []) if r.get("name") == "mathlib"]
    if (len(mathlib) != 1 or mathlib[0].get("rev") != MATHLIB
            or "-DwarningAsError=true" not in config.get("moreLeanArgs", [])):
        raise ValueError("Expected the frozen Mathlib pin and warnings-as-errors")
    raw = (project / "lake-manifest.json").read_bytes()
    manifest = json.loads(raw)
    packages = manifest.get("packages", [])
    if manifest.get("packagesDir") != ".lake/packages" or not packages:
        raise ValueError("Unexpected dependency package directory or empty dependency manifest")
    names = set()
    for entry in packages:
        name = entry.get("name", "")
        if (not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9-]*", name) or name in names
                or entry.get("type") != "git" or entry.get("subDir") is not None
                or not re.fullmatch(r"[0-9a-f]{40}", entry.get("rev", ""))
                or not entry.get("url", "").startswith("https://github.com/")):
            raise ValueError("Unsafe or unpinned dependency: " + name)
        names.add(name)
    if {p["name"]: p["rev"] for p in packages}.get("mathlib") != MATHLIB:
        raise ValueError("Resolved Mathlib revision differs from the freeze")
    return packages, raw


def check_dependencies(project, packages, environment):
    for entry in packages:
        folder = project / ".lake/packages" / entry["name"]
        revision = subprocess.check_output(
            ["git", "-C", str(folder), "rev-parse", "HEAD"], text=True, env=environment).strip()
        if revision != entry["rev"]:
            raise RuntimeError("Dependency revision mismatch: " + entry["name"])
        changes = subprocess.check_output(
            ["git", "--no-optional-locks", "-C", str(folder), "status", "--porcelain", "--untracked-files=no"],
            text=True, env=environment).strip()
        if changes:
            raise RuntimeError("Dependency has modified tracked sources: " + entry["name"])


def fetch_dependencies(project, packages, environment, logs):
    """Fetch manifest commits directly; lake update could advance branch inputRev pins."""
    directory = project / ".lake/packages"
    directory.mkdir(parents=True)
    commands = []
    for entry in packages:
        folder = directory / entry["name"]
        plan = [
            ["git", "init", "--quiet", str(folder)],
            ["git", "-C", str(folder), "remote", "add", "origin", entry["url"]],
            ["git", "-C", str(folder), "fetch", "--quiet", "--depth=1", "origin", entry["rev"]],
            ["git", "-C", str(folder), "checkout", "--quiet", "--detach", entry["rev"]],
        ]
        for index, command in enumerate(plan, 1):
            commands.append(run(command, project, environment,
                                logs / f"dependency-{entry['name']}-{index}.log"))
    return commands


def local_modules(project):
    modules = sorted(".".join(p.relative_to(project).with_suffix("").parts)
                     for p in project.rglob("*.lean")
                     if not any(part.startswith(".") for part in p.relative_to(project).parts))
    if not modules or len(modules) != len(set(modules)):
        raise ValueError("Empty or ambiguous local Lean module inventory")
    return modules


def check_all_local_receipts(work, modules):
    project = work / "lean"
    objects = project / ".lake/build/lib/lean"
    for module in modules:
        relative = Path(*module.split("."))
        receipt = json.loads((work / "logs" /
                              (module.replace(".", "-") + "-strict-direct-receipt.json")).read_text())
        if (receipt.get("status") != "PASS" or receipt.get("exit_code") != 0
                or receipt.get("source_sha256") != sha((project / relative).with_suffix(".lean"))
                or receipt.get("olean_sha256") != sha((objects / relative).with_suffix(".olean"))
                or receipt.get("source_unchanged_during_check") is not True
                or receipt.get("local_dependencies_unchanged_during_check") is not True
                or not (work / receipt["log"]).is_file()):
            raise RuntimeError("Missing or stale strict build receipt: " + module)
        for dependency, digest in receipt["local_dependency_olean_sha256"].items():
            if sha(objects / (dependency.replace(".", "/") + ".olean")) != digest:
                raise RuntimeError("Stale dependency object in build receipt: " + module)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument("--lean-prefix", type=Path,
                        help="Installed Lean 4.35.0-rc3 prefix; defaults to lean --print-prefix")
    parser.add_argument("--jobs", type=int, default=2)
    cache = parser.add_mutually_exclusive_group(required=True)
    cache.add_argument("--get-cache", action="store_true",
                       help="Fetch exact dependency revisions and download their Mathlib cache")
    cache.add_argument("--dependency-cache", type=Path,
                       help="Read an existing .lake/packages directory; never reuse local objects")
    parser.add_argument("--prepare-only", action="store_true",
                        help="Verify sources and pins and prepare the isolated output without compiling")
    args = parser.parse_args()
    source = SOURCE.resolve()
    output = args.output_dir.resolve()
    if output == PAPER or PAPER in output.parents or output == source or source in output.parents:
        raise ValueError("Choose an output directory outside the distributed package")
    if output.exists() and any(output.iterdir()):
        raise ValueError("Output directory must be empty")
    if args.jobs < 1:
        raise ValueError("--jobs must be positive")
    source_digest = check_source_manifest(source)
    packages, original_pins = check_pins(source / "lean")
    prefix = args.lean_prefix
    if prefix is None:
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"],
                                             cwd=source / "lean", text=True).strip())
    prefix = prefix.resolve()
    lean, lake = prefix / "bin/lean", prefix / "bin/lake"
    for binary in [lean, lake]:
        if not binary.is_file():
            raise FileNotFoundError(binary)
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if (not re.search(r"\bversion " + re.escape(VERSION) + r"(?=,|\))", version)
            or "commit " + LEAN_COMMIT not in version):
        raise ValueError(f"Expected Lean {VERSION} at {LEAN_COMMIT}; received {version}")
    output.mkdir(parents=True, exist_ok=True)
    commands = []
    try:
        work = output / "source"
        shutil.copytree(source, work, ignore=shutil.ignore_patterns(*IGNORED))
        logs = output / "reproduction-logs"
        logs.mkdir()
        project = work / "lean"
        runtime = work / "runtime"
        runtime.mkdir()
        (runtime / f"lean-{VERSION}-linux").symlink_to(prefix, target_is_directory=True)
        environment = dict(os.environ)
        environment["PATH"] = str(prefix / "bin") + os.pathsep + environment.get("PATH", "")
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        environment["PAPERIV_LEAN_LOCK"] = str(output / "lean-compile.lock")
        if args.dependency_cache:
            directory = args.dependency_cache.resolve()
            if not directory.is_dir():
                raise FileNotFoundError(directory)
            (project / ".lake").mkdir()
            (project / ".lake/packages").symlink_to(directory, target_is_directory=True)
        else:
            commands.extend(fetch_dependencies(project, packages, environment, logs))
        check_dependencies(project, packages, environment)
        if args.get_cache:
            commands.append(run([str(lake), "exe", "cache", "get"], project, environment,
                                logs / "02-mathlib-cache.log"))
        check_dependencies(project, packages, environment)
        if (project / "lake-manifest.json").read_bytes() != original_pins:
            raise RuntimeError("Dependency setup changed the frozen manifest")
        if (project / ".lake/build").exists():
            raise RuntimeError("Fresh output unexpectedly contains a local project build")
        modules = local_modules(project)
        preparation = {
            "status": "PREPARED", "lean_version": version,
            "lean_binary_sha256": sha(lean), "lake_binary_sha256": sha(lake),
            "source_manifest_sha256": source_digest,
            "local_object_cache_present_before_build": False,
            "local_module_count": len(modules),
            "local_module_sequence_sha256": hashlib.sha256(("\n".join(modules) + "\n").encode()).hexdigest(),
            "dependencies": {p["name"]: p["rev"] for p in packages}, "commands": commands,
        }
        write_json(output / "preparation-receipt.json", preparation)
        if args.prepare_only:
            print(json.dumps(preparation, indent=2))
            return
        plan = [
            ["audit/build_selected.py", "--jobs", str(args.jobs), *modules],
            ["audit/export_run.py", "build"],
            ["audit/verify_all_sources.py"],
            ["audit/verify_final_freeze.py"],
            ["audit/verify_optimization_compatibility.py"],
            ["audit/export_run.py", "export"],
            ["audit/export_verify.py"],
            ["audit/export_run.py", "client"],
            ["audit/prepare_catalog_parts.py"],
            ["audit/verify_export_closure.py"],
            ["audit/verify_manuscript_exports.py"],
            ["audit/verify_all_sources.py", "--check"],
            ["audit/verify_optimization_compatibility.py", "--check"],
            ["audit/verify_export_closure.py", "--check"],
            ["audit/verify_manuscript_exports.py", "--check"],
        ]
        for index, arguments in enumerate(plan, 1):
            print(f"[{index}/{len(plan)}] {arguments[0]}", flush=True)
            commands.append(run([sys.executable, *arguments], work, environment,
                                logs / f"gate-{index:02d}-{Path(arguments[0]).stem}.log"))
            if index == 1:
                check_all_local_receipts(work, modules)
        all_sources = json.loads((work / "audit/ALL-SOURCE-COMPILE-RECEIPT.json").read_text())
        selected = json.loads((work / "audit/FINAL-FREEZE-RECEIPT.json").read_text())
        exported = json.loads((work / "audit/EXPORT-CLOSURE-RECEIPT.json").read_text())
        manuscript = json.loads((work / "audit/MANUSCRIPT-EXPORT-RECEIPT.json").read_text())
        for label, receipt in [("all sources", all_sources), ("selected", selected),
                               ("export", exported), ("manuscript", manuscript)]:
            if receipt.get("status") != "PASS":
                raise RuntimeError(label + " gate did not pass")
        if (all_sources["local_source_modules"] != len(modules)
                or all_sources["strict_passes"] != len(modules)
                or all_sources["modules"] != modules):
            raise RuntimeError("The all-source gate does not cover the complete supplied module inventory")
        if (set(exported["permitted_axioms"]) != set(PERMITTED)
                or not set(exported["observed_axioms"]) <= set(PERMITTED)):
            raise RuntimeError("Unexpected axiom scope")
        check_all_local_receipts(work, modules)
        check_dependencies(project, packages, environment)
        if check_source_manifest(source) != source_digest:
            raise RuntimeError("The distributed source changed during reproduction")
        result = {
            **preparation, "status": "PASS",
            "all_local_project_modules_compiled_from_source": True,
            "compiled_local_modules": len(modules),
            "all_source_strict_passes": all_sources["strict_passes"],
            "selected_endpoints": selected["unique_endpoints"],
            "selected_kinds": selected["endpoint_kinds"],
            "full_export": {k: exported[k] for k in ["local_modules", "source_files", "declarations",
                            "theorems", "proofs", "public_proofs", "public_theorems"]},
            "manuscript_public_endpoints": manuscript["public_endpoints"],
            "axiom_union": sorted(exported["observed_axioms"]),
            "permitted_axioms": PERMITTED, "standard_axioms_only": True,
            "native_or_external_kernel_replay": False, "commands": commands,
            "receipt_hashes": {name: sha(work / "audit" / name) for name in [
                "ALL-SOURCE-COMPILE-RECEIPT.json", "FINAL-FREEZE-RECEIPT.json",
                "EXPORT-CLOSURE-RECEIPT.json", "MANUSCRIPT-EXPORT-RECEIPT.json"]},
        }
        write_json(output / "verification-receipt.json", result)
        print(json.dumps(result, indent=2))
    except BaseException as error:
        write_json(output / "verification-failure.json", {
            "status": "FAIL", "error": str(error), "completed_commands": commands,
            "logs": str(output / "reproduction-logs"), "publication_gate": "CLOSED"})
        raise


if __name__ == "__main__":
    main()

