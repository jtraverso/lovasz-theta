"""Freeze verified sources and the private author review; never publish."""
from pathlib import Path
import argparse,hashlib,json
from verify_preprint_review import verify as verify_review
ROOT=Path(__file__).resolve().parent.parent
CATALOG='audit/export/kernel-declarations.jsonl.gz'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main(check=False):
    review=verify_review(write=False)
    selected=json.loads((ROOT/'audit/FINAL-FREEZE-RECEIPT.json').read_text())
    export=json.loads((ROOT/'audit/EXPORT-CLOSURE-RECEIPT.json').read_text())
    target=ROOT/'FREEZE-MANIFEST.json'
    if check:
        m=json.loads(target.read_text())
        for name,row in (m['files']|m['materialized_files']).items():
            p=ROOT/name;assert p.stat().st_size==row['bytes'] and sha(p)==row['sha256'],name
        print(json.dumps({'status':'PASS','files':len(m['files']),'edition':m['edition']}));return
    checkpoint=f'''# Paper IV — optimized formalization and private Preprint 1.0.1

## Current gate: PASS; private author review

The proved statements and computational clauses of the bilingual review edition
are covered by the verified Lean interfaces. Conjecture 7.1 and the explicitly
open research questions in Section 7 remain open.

The selected audit checks {selected['unique_endpoints']} interfaces:
{selected['endpoint_kinds']['theorem']} theorems and {selected['endpoint_kinds']['definition']} definitions,
across {selected['local_modules']} local modules. The original 200 endpoint identities
and all 606 previously frozen endpoint types, kinds, and axiom sets are preserved.
The new optimization adds 16 theorems and 3 definitions. Interface counts are not
counts of independent mathematical results.

The full strict build covers {export['local_modules']} local modules. The kernel census
contains {export['declarations']} declarations, including {export['theorems']} theorems
and {export['proofs']} proposition-valued declarations. An independent client checks
all {export['public_proofs']} public proofs through `import PaperIV`. Private proofs
are cataloged with their original visibility. Reused support libraries and
generated helpers are included. Only `propext`, `Classical.choice`, and `Quot.sound`
occur in the transitive axiom sets. All local Lean files are classified.

## Mathematical improvement

For each block routed to the book routine, including B_0=K_2 when applicable:

```text
C_B = 4*(1 + ell_B + choose(ell_B,2))
e_B = 2*ell_B+1
2*C_B = e_B^2+7
T = m + sum_B C_B
2*T <= m^2+9*m
0 < D <= 2^(64*(L+1)*T) <= 2^(32*(L+1)*(m^2+9*m))
den(message) divides D
```

The same constant table and denominator satisfy the sharper bound, including the
actual execution trace and returned value. If every book block has at most k
edges, T <= m+4*k*m. The auxiliary hub used to count values does not change the
actual parent or the optimizer. Execution transports rational squared coordinates
and a feasible vertex assignment; the real PSD matrix occurs in correctness.
Numerator and modified-weight height bounds remain H_old and H_old+2, where
H_old=64*(L+1)*(m+32*m^2)+m+L.

## Review and evidence

Private review files: `review/preprint-1.0.1/`. English PDF: {review['pages']['en']} pages;
Spanish PDF: {review['pages']['es']} pages. The 84 equation tags and
{review['bilingual_math_expressions']} matching bilingual mathematical expressions
are preserved. Source Markdown, companions, diffs, and observed PDF visual QA
are included.

- `audit/FINAL-FREEZE-RECEIPT.json`: selected kernel audit.
- `audit/OPTIMIZATION-COMPATIBILITY.json`: exact preservation of the 606 baseline interfaces.
- `audit/EXPORT-CLOSURE-RECEIPT.json`: exhaustive kernel/export/import checks.
- `audit/export/THEOREMS.md`: complete proof index.
- `audit/PREPRINT-101-REVIEW-RECEIPT.json`: formal, editorial, and PDF conjunction.
- `FREEZE-MANIFEST.json`: exact frozen source and artifact inventory.

The earlier complete baseline is commit 233c05b73ec9a1133dd8772bc888ac7ec5dc1032.
WIP checkpoints and earlier failure logs are historical. This private freeze does
not change any public tag, release, alphaXiv entry, or DOI record.

For reproduction, see `RUNTIME.md`, `audit/EXPORT-REPRODUCTION.md`, and
`review/preprint-1.0.1/source/README.md`. Reassemble the exact compressed catalog
with `python3 audit/assemble_export_catalog.py` after a fresh checkout.
'''
    (ROOT/'CHECKPOINT.md').write_text(checkpoint)
    (ROOT/'README.md').write_text('''# Paper IV — private Preprint 1.0.1 review

Start with [CHECKPOINT.md](CHECKPOINT.md), then the
[English PDF](review/preprint-1.0.1/paper-iv-preprint-1.0.1-en.pdf) or
[Spanish PDF](review/preprint-1.0.1/paper-iv-preprint-1.0.1-es.pdf).
This is a private author-review edition; it has not been released.

## Lean API

```lean
import PaperIV
#check UnifiedPSD.ConcreteGraphScale.denominator_budget_sharp
#check UnifiedPSD.ConcreteGraphExecutionScale.optimize_value_denominator_sharp
```

This pinned project uses legacy Lean modules; omit the newer `module` command
in consumers. Every public proof is checked by a separate import client.
Private declarations retain their original visibility and are also cataloged.

The compressed catalog is stored as verified binary parts. Recreate it with
`python3 audit/assemble_export_catalog.py`. See
[audit/EXPORT-REPRODUCTION.md](audit/EXPORT-REPRODUCTION.md) for the complete checks.
''')
    gate_paths=['audit/FINAL-FREEZE-RECEIPT.json','audit/EXPORT-CLOSURE-RECEIPT.json','audit/PREPRINT-101-REVIEW-RECEIPT.json']
    cp={'status':'PASS','edition':'1.0.1','publication_status':'PRIVATE_REVIEW','anchors':{n:sha(ROOT/n) for n in gate_paths+['CHECKPOINT.md','README.md','RUNTIME.md']}}
    (ROOT/'audit/CHECKPOINT-OPTIMIZED-RECEIPT.json').write_text(json.dumps(cp,indent=2)+'\n')
    paths=[p for name in ['lean','audit','logs','review','manuscript-baseline'] for p in (ROOT/name).rglob('*') if p.is_file()]
    paths += [p for p in ROOT.iterdir() if p.is_file() and p.suffix in {'.py','.md'}]
    files={}
    for p in sorted(set(paths)):
        name=str(p.relative_to(ROOT))
        if any(part.startswith('.') or part=='__pycache__' for part in p.relative_to(ROOT).parts):continue
        if name==CATALOG or p.suffix in {'.pyc','.tmp','.partial'}:continue
        if name in {'audit/RECOVERY-PRIORITY-BUILD.log','audit/RECOVERY-GRAPH-CUT.log'}:continue
        b=p.read_bytes();files[name]={'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
    c=export['catalog'];gate_paths+=['audit/CHECKPOINT-OPTIMIZED-RECEIPT.json']
    m={'status':'PASS — PRIVATE OPTIMIZED FORMALIZATION AND AUTHOR REVIEW','edition':'Paper IV · Preprint 1.0.1 · 2026-12-12','publication_status':'PRIVATE_REVIEW','repository':'jtraverso/combinatorics-graph-theory-papers','branch':'repair/paper-iv-complete-lean-20261210','commit_binding':'The immutable Git commit containing this manifest identifies the source freeze.','baseline_formal_commit':'233c05b73ec9a1133dd8772bc888ac7ec5dc1032','public_baseline_commit':'7ae469a93a9990c6697fcb7516320654beb049ec','historical_endpoints':200,'preserved_previous_endpoints':606,'selected_endpoints':selected['unique_endpoints'],'strict_local_modules':export['local_modules'],'kernel_declarations':export['declarations'],'public_proofs':export['public_proofs'],'permitted_axioms':export['permitted_axioms'],'gate_receipts':{n:sha(ROOT/n)for n in gate_paths},'files':files,'materialized_files':{CATALOG:{'bytes':c['bytes'],'sha256':c['sha256'],'parts_index':'audit/export/catalog-parts.json','command':'python3 audit/assemble_export_catalog.py'}}}
    target.write_text(json.dumps(m,indent=2,ensure_ascii=False)+'\n')
    print(json.dumps({'status':'PASS','files':len(files),'selected_endpoints':m['selected_endpoints'],'strict_modules':m['strict_local_modules'],'freeze_manifest_sha256':sha(target)}))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');main(p.parse_args().check)
