"""Bind the mathematical audit's current local sources to compiled artifacts."""
import hashlib
import json
import re
import subprocess
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
PROJECT = ROOT/"lean"
OUTPUT = PROJECT/".lake/build/lib/lean"
AUDIT = ROOT/"audit"
seen=set()
order=[]
deps={}
def visit(m):
    if m in seen:
        return
    seen.add(m)
    f=PROJECT/(m.replace(".","/")+".lean")
    if not f.exists():
        return
    deps[m]=[n for n in re.findall(r"^import (\S+)",f.read_text(),re.M)
        if (PROJECT/(n.replace(".","/")+".lean")).exists()]
    for n in deps[m]:
        visit(n)
    order.append(m)
visit("PaperIVMathematicalAudit")
paths=[]
for m in order:
    for p in [PROJECT/(m.replace(".","/")+".lean"),
              OUTPUT/(m.replace(".","/")+".olean")]:
        if p.exists():
            paths.append(str(p))
r=subprocess.run([str(ROOT/"runtime/lean-4.35.0-rc3-linux/bin/lean"),
    "--run",str(AUDIT/"CheckSourceHashes.lean"),*paths],
    text=True,capture_output=True,cwd=ROOT)
if r.returncode:
    raise SystemExit(r.stdout+r.stderr)
hashes={x["path"]:x["lake_hash"] for line in r.stdout.splitlines()
    if (x:=json.loads(line))}
rows=[]
for m in order:
    s=PROJECT/(m.replace(".","/")+".lean")
    o=OUTPUT/(m.replace(".","/")+".olean")
    t=OUTPUT/(m.replace(".","/")+".trace")
    rp=ROOT/"logs"/(m.replace(".","-")+"-strict-direct-receipt.json")
    sh=hashlib.sha256(s.read_bytes()).hexdigest()
    oh=hashlib.sha256(o.read_bytes()).hexdigest() if o.exists() else None
    receipt=json.loads(rp.read_text()) if rp.exists() else {}
    strict=receipt.get("status")=="PASS" and receipt.get("source_sha256")==sh and receipt.get("olean_sha256")==oh
    trace={}
    if t.exists():
        tr=json.loads(t.read_text())
        expected=dict(tr["inputs"]).get(str(s.resolve()))
        expected_output=next((x.removesuffix(".olean") for x in tr["outputs"]["o"]
            if x.endswith(".olean")),None)
        trace=dict(source=expected==hashes[str(s)],
            olean=o.exists() and expected_output==hashes[str(o)])
    rows.append(dict(module=m,imports=deps[m],source_sha256=sh,
        olean_sha256=oh,strict_bound=strict,
        lake_bound=trace.get("source",False) and trace.get("olean",False),
        lake_check=trace))
(AUDIT/"continuation-full-mathematical-build-inventory.json").write_text(
    json.dumps(rows,indent=2)+"\n")
pending=[x["module"] for x in rows
    if not x["strict_bound"] and not x["lake_bound"]
    and x["module"]!="PaperIVMathematicalAudit"]
(AUDIT/"continuation-mathematical-rebuild-order.json").write_text(
    json.dumps(pending,indent=2)+"\n")
print(json.dumps({"local_modules":len(rows),"pending":len(pending),
    "pending_order":pending}),flush=True)

