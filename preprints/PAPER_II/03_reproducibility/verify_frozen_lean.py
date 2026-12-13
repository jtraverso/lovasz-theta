#!/usr/bin/env python3
"""Verify the frozen Lean sources, their Git ancestry, and the exact axiom output.

Run without arguments for an offline check of the distribution. To check a fresh
Lean run as well, pass --observed followed by its UTF-8 text output.
"""

import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "05_formalization"
RECORDS = ROOT / "04_integrity"
COMMIT = "94dd85abf873f58861bb0ab5bd24a83079c7a149"
TREE = "8f8217c14cac1891788b83b8ff32757b77c405c5"
MATHLIB = "c55e6e786f49471c72fbddbec5415808896aec1e"
LEAN = "leanprover/lean4:v4.35.0-rc3"
ARCHIVE = "psd-edmonds-lean-94dd85a.zip"
AUDIT = "MatchingPolytope/PSDAudit.lean"
AXIOMS = frozenset(("propext", "Classical.choice", "Quot.sound"))
STAR = "PSDEdmonds.twoLeafStar_noTriangle"
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(\S+)", re.M)
OUTPUT = re.compile(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$"
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git_object(kind, data):
    header = f"{kind} {len(data)}".encode("ascii") + b"\0"
    return hashlib.sha1(header + data).hexdigest()


def verified_git_blobs():
    commit = (RECORDS / "lean-git-commit.txt").read_bytes()
    require(git_object("commit", commit) == COMMIT, "Git commit object ID")
    require(commit.splitlines()[0] == b"tree " + TREE.encode(), "Commit tree")
    dirs = json.loads((RECORDS / "lean-git-trees.json").read_text(encoding="utf-8"))
    trees = {".": TREE}
    blobs = {}
    for parent in sorted(dirs, key=lambda d: (d.count("/"), d != ".", d)):
        entries = dirs[parent]
        ordered = sorted(entries, key=lambda e: (
            e["name"] + ("/" if e["mode"] == "040000" else "")
        ).encode("utf-8"))
        require(len({e["name"] for e in entries}) == len(entries), f"Duplicate path in {parent}")
        raw = bytearray()
        for entry in ordered:
            mode = entry["mode"].lstrip("0")
            name = entry["name"]
            raw.extend((mode + " " + name).encode("utf-8") + b"\0" + bytes.fromhex(entry["sha"]))
            full = name if parent == "." else parent + "/" + name
            if mode == "40000":
                trees[full] = entry["sha"]
            else:
                blobs[full] = entry["sha"]
        require(git_object("tree", bytes(raw)) == trees[parent], f"Git tree {parent}")
    return blobs


def frozen_queries(metadata):
    with (FORMAL / "lean-source-files.tsv").open(encoding="utf-8", newline="") as f:
        entries = list(csv.DictReader(f, delimiter="\t"))
    paths = {r["file"] for r in entries}
    archive = FORMAL / ARCHIVE
    require(hashlib.sha256(archive.read_bytes()).hexdigest() == metadata["archive"]["sha256"],
            "Archive SHA-256")
    blobs = verified_git_blobs()
    imports = {}
    with ZipFile(archive) as source:
        require(len(entries) == len(paths) == len(source.infolist()) == 29
                and set(source.namelist()) == paths, "Archive path list")
        for row in entries:
            name = row["file"]
            data = source.read(name)
            require(len(data) == int(row["bytes"]), name + " byte count")
            require(hashlib.sha256(data).hexdigest() == row["sha256"], name + " SHA-256")
            require(git_object("blob", data) == row["git_blob_sha1"] == blobs[name],
                    name + " Git blob")
            if name.endswith(".lean"):
                content = data.decode("utf-8")
                require(re.search(r"\b(?:sorry|admit)\b|^\s*(?:public\s+)?axiom\s+",
                                  content, re.M) is None, name + " placeholder or axiom")
                module = name[:-5].replace("/", ".")
                imports[module] = {k for k in IMPORT.findall(content)
                                   if not (k == "Mathlib" or k.startswith("Mathlib."))}
        reached = set()
        stack = ["MatchingPolytope.PSDAudit"]
        while stack:
            module = stack.pop()
            if module in reached:
                continue
            require(module in imports, "Missing imported source " + module)
            reached.add(module)
            stack.extend(imports[module] - reached)
        require(reached == set(imports) and len(reached) == 24, "Audit import closure")
        historical = metadata["archive"]["edmonds_blobs"]
        require(len(historical) == 7 and all(name in paths and blobs[name] == digest
                for name, digest in historical.items()), "Historical Edmonds source blobs")
        require(source.read("lean-toolchain").decode().strip() == LEAN, "Lean toolchain")
        packages = json.loads(source.read("lake-manifest.json"))["packages"]
        require([p["rev"] for p in packages if p["name"] == "mathlib"] == [MATHLIB],
                "mathlib revision")
        queries = re.findall(r"^#print axioms (\S+)$", source.read(AUDIT).decode(), re.M)
    require(len(queries) == len(set(queries)) == 72, "Distinct audit queries")
    return queries


def axiom_output(text):
    result = {}
    for line in text.splitlines():
        match = OUTPUT.fullmatch(line.strip())
        if match:
            name, raw = match.groups()
            parts = [part.strip() for part in (raw or "").split(",") if part.strip()]
            require(name not in result and len(parts) == len(set(parts)),
                    "Duplicate declaration or axiom in " + name)
            result[name] = frozenset(parts)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--observed", type=Path, help="Fresh lake env lean audit transcript")
    args = parser.parse_args()
    meta = json.loads((RECORDS / "lean-ci.json").read_text(encoding="utf-8"))
    require(meta["source"]["commit"] == meta["run"]["head_sha"] == COMMIT
            and meta["source"]["tree"] == TREE, "CI source pin")
    require(meta["source"]["mathlib"] == MATHLIB and meta["source"]["toolchain"] == LEAN,
            "CI dependency pins")
    require(meta["run"]["id"] == 48160615956 and meta["job"]["id"] == 147811798249
            and meta["run"]["conclusion"] == meta["job"]["conclusion"] == "success",
            "CI run and job")
    require(all(s["status"] == "completed" and s["conclusion"] == "success"
                for s in meta["job"]["steps"]), "Failed or missing CI steps")
    require({"Build Paper II and imported Edmonds theorem", "Audit exact axiom dependencies"}
            <= {s["name"] for s in meta["job"]["steps"]}, "Build and audit job steps")
    queries = frozen_queries(meta)
    transcript = (RECORDS / "axiom-audit-72.txt").read_bytes()
    require(hashlib.sha256(transcript).hexdigest() == meta["audit"]["sha256"], "Transcript hash")
    text = transcript.decode("utf-8")
    require({f"Source: {COMMIT}", f"Mathlib: {MATHLIB}", "Conclusion: success",
             "CI: " + meta["run"]["url"], "Job: " + meta["job"]["url"],
             meta["log"]["build"], meta["log"]["audit"]} <= set(text.splitlines()),
            "Transcript header and job summary")
    observed = axiom_output(text)
    require(list(observed) == queries, "Query names or order differ from the CI transcript")
    for name, axioms in observed.items():
        require(axioms == (AXIOMS - {"Classical.choice"} if name == STAR else AXIOMS),
                "Unexpected axiom list for " + name)
    if args.observed:
        require(axiom_output(args.observed.read_text(encoding="utf-8")) == observed,
                "Fresh axiom output differs from archived CI transcript")
    print("PASS — Git commit and trees, 29 source files, 24 Lean modules, 7 historical Edmonds blobs.")
    print("PASS — CI build (8,981 Lake jobs); 72 distinct axiom queries: 71 three-axiom lists, one two-axiom list.")


if __name__ == "__main__":
    main()
