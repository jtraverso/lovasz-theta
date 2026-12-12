"""Classify every local Lean module and generate the public import root.
Diagnostics and export implementation are recorded separately; no mathematical
module is silently omitted. Legacy imports intentionally preserve private API.
"""
from pathlib import Path
import hashlib,json,tomllib,re
from build_selected import graph,deps
ROOT=Path(__file__).resolve().parent.parent
LEAN=ROOT/'lean'; OUT=ROOT/'audit/export';OUT.mkdir(exist_ok=True)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
DIAGNOSTICS={'ApiProbe','SeriesProbe','CheckLocalClock','CheckRationalComplexity'}
TOOLS={'PaperIVAuditTools','PaperIVEndpointAuditTools','PaperIVExportTools','PaperIVPublicClient','PaperIVExportAudit'}
GENERATED={'PaperIV','PaperIVExportImports'}
mods={str(p.relative_to(LEAN))[:-5].replace('/','.') for p in LEAN.rglob('*.lean') if '.lake' not in p.parts}
base=mods-DIAGNOSTICS-TOOLS-GENERATED
math=sorted(m for m in base if not m.endswith('Audit') or re.search(r'^\s*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|instance|class)\s',(LEAN/(m.replace('.','/')+'.lean')).read_text(),re.M))
imported={d for m in math for d in deps(m)}
roots=sorted(set(math)-imported)
(LEAN/'PaperIV.lean').write_text(''.join('import '+m+'\n' for m in roots)+'\n/-! Public mathematical API for Paper IV and its local support libraries. -/\n')
audits=sorted(m for m in base if m.endswith('Audit'))
(LEAN/'PaperIVExportImports.lean').write_text('import PaperIV\n'+''.join('import '+m+'\n' for m in audits)+'\n/-! Complete local scope for exhaustive kernel export. -/\n')
closure=graph(['PaperIV'])
assert set(math)<=set(closure),sorted(set(math)-set(closure))
scope=sorted(base|GENERATED)
allmods=mods|GENERATED
excluded=sorted(allmods-set(scope))
record={'status':'PREPARED_REQUIRES_BUILD_AND_EXPORT','modules':scope,'roots':['PaperIVExportImports'],'public_root':'PaperIV','public_modules':sorted(closure),'public_direct_imports':roots,'sources':{m:digest(LEAN/(m.replace('.','/')+'.lean')) for m in scope},'excluded':[{ 'module':m,'source_sha256':digest(LEAN/(m.replace('.','/')+'.lean')),'reason':'diagnostic #check probe' if m in DIAGNOSTICS else 'audit/export implementation, not mathematical API'} for m in excluded]}
(OUT/'module-scope.json').write_text(json.dumps(record,indent=2)+'\n')
config=LEAN/'lakefile.toml';s=config.read_text();c=tomllib.loads(s);registered={r for lib in c.get('lean_lib',[]) for r in lib.get('roots',[lib['name']])};missing=sorted(allmods-DIAGNOSTICS-registered)
if missing:
 lib=next((x for x in c.get('lean_lib',[]) if x['name']=='PaperIVPublicExport'),None)
 if lib:
  pattern=r'(name = "PaperIVPublicExport"\n)roots = \[[^\n]*\]'
  s,n=re.subn(pattern,lambda m:m.group(1)+'roots = '+json.dumps(sorted(set(lib['roots'])|set(missing))),s)
  assert n==1
 else:s+='\n[[lean_lib]]\nname = "PaperIVPublicExport"\nroots = '+json.dumps(missing)+'\n'
 config.write_text(s)
print(json.dumps({'public_modules':len(closure),'public_direct_imports':len(roots),'scope_modules':len(scope),'excluded':excluded,'newly_registered':len(missing)}))
