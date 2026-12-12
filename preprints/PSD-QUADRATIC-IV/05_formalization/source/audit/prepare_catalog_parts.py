"""Package a verified kernel census as binary parts at most 8 MiB each."""
from __future__ import annotations
import argparse, hashlib, json, pathlib
from assemble_export_catalog import CATALOG, INDEX, MAX_PART_BYTES, ROOT, digest, validate_parts

def prepare(root=ROOT):
    root = pathlib.Path(root).resolve()
    source = root / CATALOG
    receipt_path = root / "audit/export/kernel-export-receipt.json"
    receipt = json.loads(receipt_path.read_text())
    full_sha = digest(source); full_bytes = source.stat().st_size
    if receipt.get("status") != "PASS" or receipt.get("catalog_sha256") != full_sha or receipt.get("catalog_bytes") != full_bytes:
        raise ValueError("catalog has no matching successful kernel export receipt")
    directory = root / "audit/export/catalog-parts"; directory.mkdir(parents=True, exist_ok=True)
    parts = []
    with source.open("rb") as stream:
        while block := stream.read(MAX_PART_BYTES):
            ordinal = len(parts) + 1
            path = directory / f"kernel-declarations.jsonl.gz.part{ordinal:03d}"
            temporary = path.with_name(path.name + ".tmp")
            temporary.write_bytes(block); temporary.replace(path)
            parts.append({"ordinal": ordinal, "path": str(path.relative_to(root)),
                          "bytes": len(block), "sha256": hashlib.sha256(block).hexdigest()})
    if digest(source) != full_sha: raise ValueError("catalog changed during packaging")
    index = {"schema": "paper-iv-catalog-parts-v1", "status": "BYTE_EXACT",
             "catalog": {"path": CATALOG, "bytes": full_bytes, "sha256": full_sha},
             "part_size_bytes": MAX_PART_BYTES, "parts": parts,
             "kernel_export_receipt_sha256": digest(receipt_path),
             "assembly_command": "python3 audit/assemble_export_catalog.py"}
    target = root / INDEX; temporary = target.with_name(target.name + ".tmp")
    temporary.write_text(json.dumps(index, indent=2) + "\n"); temporary.replace(target)
    validate_parts(root)
    retained = {p["path"] for p in parts}
    for old in directory.glob("kernel-declarations.jsonl.gz.part[0-9][0-9][0-9]"):
        if str(old.relative_to(root)) not in retained: old.unlink()
    return index

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path, default=ROOT)
    args = parser.parse_args(); result = prepare(args.root)
    print(json.dumps({"status": result["status"], "parts": len(result["parts"]), **result["catalog"]}))
