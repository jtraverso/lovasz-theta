"""Rebuild unbound mathematical modules in dependency order (two jobs).

The standard strict compiler receipt is extended with direct local-import
hashes. This closes source-to-artifact provenance for this continuation.
It does not replace the complete manuscript coverage and complexity gates.
"""
import concurrent.futures
import argparse
import hashlib
import functools
import json
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PROJECT = ROOT / "lean"
OUTPUT = PROJECT / ".lake/build/lib/lean"
AUDIT = ROOT / "audit"
parser = argparse.ArgumentParser()
parser.add_argument("--inventory", default="continuation-full-mathematical-build-inventory.json")
parser.add_argument("--order", default="continuation-mathematical-rebuild-order.json")
parser.add_argument("--progress", default="continuation-mathematical-rebuild-progress.json")
parser.add_argument("--skip", nargs="*", default=["PaperIVMathematicalAudit"])
args = parser.parse_args()
SKIP = set(args.skip)
ROWS = json.loads((AUDIT / args.inventory).read_text())
INITIAL = [m for m in json.loads((AUDIT / args.order).read_text()) if m not in SKIP]
DEPS = {row["module"]: row["imports"] for row in ROWS}
ORDER = [row["module"] for row in ROWS if row["module"] not in SKIP]
PENDING = set(INITIAL)
REVERSE = {m: set() for m in DEPS}
for m, ds in DEPS.items():
    for d in ds:
        REVERSE[d].add(m)
@functools.cache
def ancestors(m):
    result = set()
    for d in DEPS[m]:
        result.add(d)
        result.update(ancestors(d))
    return result
ANCESTORS = {m: ancestors(m) for m in DEPS}
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.exists() else None
def source(m):
    return PROJECT / (m.replace(".", "/") + ".lean")
def artifact(m):
    return OUTPUT / (m.replace(".", "/") + ".olean")
def imports(m):
    return {d: {"source_sha256": digest(source(d)),
                "olean_sha256": digest(artifact(d))} for d in DEPS[m]}
def check(m):
    before = imports(m)
    old = digest(artifact(m))
    result = subprocess.run([sys.executable, str(AUDIT / "run_lean.py"), m],
        cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (ROOT / "logs" / (m.replace(".", "-") + "-continuation-driver.log")).write_text(result.stdout)
    rp = ROOT / "logs" / (m.replace(".", "-") + "-strict-direct-receipt.json")
    receipt = json.loads(rp.read_text()) if rp.exists() else {
        "module": m, "status": "FAIL", "exit_code": result.returncode}
    stable = before == imports(m)
    receipt["local_imports"] = before
    receipt["local_imports_unchanged_during_check"] = stable
    if not stable:
        receipt["status"] = "FAIL"
        receipt["failure_reason"] = "A local import changed while the module was checked"
    rp.write_text(json.dumps(receipt, indent=2) + "\n")
    return dict(module=m, status=receipt["status"],
        exit_code=result.returncode, elapsed_seconds=receipt.get("elapsed_seconds"),
        olean_changed=(old != digest(artifact(m))))
DONE = []
FAILED = []
ACTIVE = {}
started = time.monotonic()
def save():
    (AUDIT / args.progress).write_text(json.dumps({
        "status": "FAIL" if FAILED else "RUNNING" if PENDING or ACTIVE else "PASS",
        "elapsed_seconds": round(time.monotonic()-started,3),
        "initial_modules": INITIAL, "done": DONE, "failed": FAILED,
        "pending": [m for m in ORDER if m in PENDING],
        "active": list(ACTIVE.values())
    },indent=2)+"\n")
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    while PENDING or ACTIVE:
        if not FAILED:
            for m in ORDER:
                if len(ACTIVE) >= 2:
                    break
                if m not in PENDING or m in ACTIVE.values():
                    continue
                if ANCESTORS[m] & PENDING:
                    continue
                ACTIVE[pool.submit(check,m)] = m
                print("START " + m, flush=True)
        save()
        if not ACTIVE:
            if PENDING:
                raise SystemExit("No ready modules; unresolved dependency cycle or failure")
            break
        complete,_ = concurrent.futures.wait(ACTIVE,
            return_when=concurrent.futures.FIRST_COMPLETED)
        for future in complete:
            m=ACTIVE.pop(future)
            receipt=future.result()
            print(json.dumps(receipt),flush=True)
            PENDING.discard(m)
            if receipt["status"] != "PASS":
                FAILED.append(receipt)
            else:
                DONE.append(receipt)
                if receipt["olean_changed"]:
                    for d in REVERSE[m]:
                        if d not in SKIP:
                            PENDING.add(d)
        if FAILED and not ACTIVE:
            break
save()
raise SystemExit(1 if FAILED else 0)

