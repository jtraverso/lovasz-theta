"""Validate a complete kernel census and build proof indexes without sampling."""
from __future__ import annotations
import argparse, collections, gzip, hashlib, json, pathlib
from export_run import dump, module_names, sha, snapshot

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
KINDS = {"axiom", "definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}

def verify(root, scope_path, write=True):
    directory = root / "audit/export"
    scope = json.loads(scope_path.read_text()); modules = module_names(scope)
    receipt = json.loads((directory / "kernel-export-receipt.json").read_text())
    if receipt.get("status") != "PASS": raise ValueError("kernel export receipt is not PASS")
    catalog = directory / "kernel-declarations.jsonl.gz"
    if sha(catalog) != receipt["catalog_sha256"] or catalog.stat().st_size != receipt["catalog_bytes"]:
        raise ValueError("kernel catalog hash/size mismatch")
    if sha(scope_path) != receipt["scope_sha256"]: raise ValueError("module scope changed")
    if snapshot(root, list(receipt["sources_and_objects"])) != receipt["sources_and_objects"]:
        raise ValueError("source or object changed after export")
    if sha(root / "audit/export_run.py") != receipt["driver_source_sha256"]:
        raise ValueError("export driver changed after export")
    header = None; trailer = None; seen = set(); kinds = collections.Counter(); owners = collections.Counter()
    proofs = []; public_names = hashlib.sha256(); all_axioms = set(); proof_kinds = collections.Counter()
    with gzip.open(catalog, "rt", encoding="utf-8") as stream:
        for line_number, line in enumerate(stream, 1):
            row = json.loads(line)
            record = row.get("record")
            if record == "header":
                if header is not None or line_number != 1: raise ValueError("invalid header position")
                header = row
                if header.get("schema") != "paper-iv-kernel-census-v1" or header.get("modules") != modules:
                    raise ValueError("wrong export schema or scope")
                continue
            if record == "trailer":
                if trailer is not None: raise ValueError("duplicate trailer")
                trailer = row; continue
            if record != "declaration" or header is None or trailer is not None:
                raise ValueError(f"invalid catalog record at {line_number}")
            name = row["name"]
            if name in seen: raise ValueError(f"duplicate declaration {name}")
            seen.add(name)
            if row["module"] not in modules: raise ValueError(f"out-of-scope declaration {name}")
            if row["kind"] not in KINDS: raise ValueError(f"unknown constant kind {name}")
            if row["visibility"] not in {"private", "public"}: raise ValueError(f"invalid visibility {name}")
            if not isinstance(row["type"], str) or not row["type"] or "⋯" in row["type"] or "…" in row["type"]:
                raise ValueError(f"incomplete type {name}")
            if not isinstance(row["name_components"], list) or not row["name_components"]:
                raise ValueError(f"missing exact name encoding {name}")
            unexpected = set(row["axioms"]) - ALLOWED_AXIOMS
            if unexpected: raise ValueError(f"unexpected axioms in {name}: {sorted(unexpected)}")
            all_axioms.update(row["axioms"]); kinds[row["kind"]] += 1; owners[row["module"]] += 1
            if row["kind"] == "theorem" and not row["is_prop"]: raise ValueError(f"non-Prop theorem {name}")
            if row["is_prop"]:
                if row["unsafe"] or row["partial"]: raise ValueError(f"unsafe/partial proof {name}")
                proof_kinds[row["kind"]] += 1
                proof = {key: row[key] for key in ["name", "name_components", "module", "kind", "visibility", "universes", "axioms"]}
                proof.update(catalog_line=line_number, type_sha256=hashlib.sha256(row["type"].encode()).hexdigest())
                proofs.append(proof)
                if row["visibility"] == "public": public_names.update((name + "\n").encode())
    public = sum(p["visibility"] == "public" for p in proofs)
    public_theorems = sum(p["visibility"] == "public" and p["kind"] == "theorem" for p in proofs)
    actual = {"declarations": len(seen), "theorems": kinds["theorem"], "proofs": len(proofs), "public_proofs": public}
    if not header or not trailer or trailer.get("status") != "PASS" or not seen:
        raise ValueError("incomplete or empty kernel census")
    if header["declarations"] != len(seen) or any(trailer.get(k) != v for k, v in actual.items()):
        raise ValueError("kernel census count mismatch")
    index = directory / "all-proofs-index.jsonl"
    human = directory / "THEOREMS.md"
    if write:
        index.write_text("".join(json.dumps(p, ensure_ascii=False, separators=(",", ":")) + "\n" for p in proofs))
        human.write_text("# Complete proof declaration index\n\n"
            "This index includes reused support libraries and generated helpers; its size is not a count of new manuscript theorems. "
            "Private declarations are documented without changing their visibility. Full types and dependencies are in the kernel catalog.\n\n"
            "| Name | Module | Kind | Visibility |\n| --- | --- | --- | --- |\n" +
            "".join(f"| `{p['name']}` | `{p['module']}` | {p['kind']} | {p['visibility']} |\n" for p in proofs))
    result = {"status": "PASS", **actual, "public_theorems": public_theorems,
              "private_proofs": len(proofs) - public, "kind_counts": dict(kinds), "proof_kind_counts": dict(proof_kinds),
              "module_declaration_counts": {m: owners[m] for m in modules}, "module_count": len(modules),
              "allowed_axioms": sorted(ALLOWED_AXIOMS), "observed_axioms": sorted(all_axioms),
              "catalog_sha256": sha(catalog), "export_receipt_sha256": sha(directory / "kernel-export-receipt.json"),
              "scope_sha256": sha(scope_path), "public_name_sequence_sha256": public_names.hexdigest(),
              "proof_index_sha256": sha(index), "human_index_sha256": sha(human),
              "verifier_source_sha256": sha(pathlib.Path(__file__))}
    if write: dump(directory / "EXPORT-VERIFICATION.json", result)
    else:
        if json.loads((directory / "EXPORT-VERIFICATION.json").read_text()) != result:
            raise ValueError("saved export verification differs from fresh verification")
    return result

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path, default=pathlib.Path(__file__).resolve().parent.parent)
    parser.add_argument("--scope", type=pathlib.Path, default=pathlib.Path("audit/export/module-scope.json"))
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(); root = args.root.resolve()
    scope = args.scope if args.scope.is_absolute() else root / args.scope
    r = verify(root, scope, write=not args.check)
    print(json.dumps({k: r[k] for k in ["status", "declarations", "theorems", "proofs", "public_proofs", "module_count"]}))
