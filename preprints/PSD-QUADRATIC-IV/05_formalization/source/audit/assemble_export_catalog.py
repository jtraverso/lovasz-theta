"""Reassemble the exact kernel catalog from versioned, SHA-256 checked parts."""
from __future__ import annotations
import argparse, hashlib, json, pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
INDEX = "audit/export/catalog-parts.json"
CATALOG = "audit/export/kernel-declarations.jsonl.gz"
MAX_PART_BYTES = 8 * 1024 * 1024

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1048576), b""): h.update(chunk)
    return h.hexdigest()

def relative_path(root, value):
    rel = pathlib.PurePosixPath(value)
    if rel.is_absolute() or ".." in rel.parts: raise ValueError("unsafe catalog path")
    path = root / str(rel)
    if not path.resolve().is_relative_to(root.resolve()): raise ValueError("catalog path escapes project")
    return path

def validate_parts(root=ROOT):
    index = json.loads((root / INDEX).read_text())
    if index.get("schema") != "paper-iv-catalog-parts-v1" or index.get("status") != "BYTE_EXACT":
        raise ValueError("unrecognized or incomplete catalog parts index")
    catalog = index["catalog"]
    if catalog["path"] != CATALOG: raise ValueError("unexpected catalog target")
    size = index["part_size_bytes"]
    if not 0 < size <= MAX_PART_BYTES: raise ValueError("invalid catalog part size")
    if not index["parts"]: raise ValueError("empty catalog parts index")
    combined = hashlib.sha256(); total = 0
    for ordinal, part in enumerate(index["parts"], 1):
        expected_path = f"audit/export/catalog-parts/kernel-declarations.jsonl.gz.part{ordinal:03d}"
        if part["ordinal"] != ordinal or part["path"] != expected_path:
            raise ValueError("catalog parts are not in their exact order")
        path = relative_path(root, part["path"])
        count = path.stat().st_size
        if count != part["bytes"] or not 0 < count <= size:
            raise ValueError(f"catalog part size mismatch: {part['path']}")
        if ordinal < len(index["parts"]) and count != size:
            raise ValueError("short nonfinal catalog part")
        h = hashlib.sha256()
        with path.open("rb") as stream:
            for chunk in iter(lambda: stream.read(1048576), b""):
                h.update(chunk); combined.update(chunk)
        if h.hexdigest() != part["sha256"]: raise ValueError(f"catalog part hash mismatch: {part['path']}")
        total += count
    if total != catalog["bytes"] or combined.hexdigest() != catalog["sha256"]:
        raise ValueError("combined catalog hash/size mismatch")
    return index

def assemble(root=ROOT):
    root = pathlib.Path(root).resolve()
    index = validate_parts(root)
    path = relative_path(root, index["catalog"]["path"])
    if path.exists():
        if path.stat().st_size != index["catalog"]["bytes"] or digest(path) != index["catalog"]["sha256"]:
            raise ValueError("existing catalog differs from parts; regenerate parts for a newer export")
        return {"status": "VERIFIED_EXISTING", "path": CATALOG, "sha256": digest(path)}
    temporary = path.with_name(path.name + ".assembling")
    try:
        with temporary.open("wb") as out:
            for part in index["parts"]:
                with relative_path(root, part["path"]).open("rb") as stream:
                    for chunk in iter(lambda: stream.read(1048576), b""): out.write(chunk)
        if temporary.stat().st_size != index["catalog"]["bytes"] or digest(temporary) != index["catalog"]["sha256"]:
            raise ValueError("catalog changed during assembly")
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)
    return {"status": "ASSEMBLED", "path": CATALOG, "sha256": digest(path)}

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path, default=ROOT)
    args = parser.parse_args()
    print(json.dumps(assemble(args.root)))
