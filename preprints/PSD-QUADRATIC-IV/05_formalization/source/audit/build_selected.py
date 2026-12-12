"""Strict local import DAG with source, object and dependency hash receipts."""
import argparse, concurrent.futures as cf, hashlib, json, os, re, subprocess, time
from pathlib import Path
ROOT=Path(__file__).resolve().parent.parent
PROJ=ROOT/'lean'; OUT=PROJ/'.lake/build/lib/lean'; LOG=ROOT/'logs'
LEAN=ROOT/'runtime/lean-4.35.0-rc3-linux/bin/lean'
LOG.mkdir(exist_ok=True); OUT.mkdir(parents=True,exist_ok=True)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def src(m): return PROJ/(m.replace('.','/')+'.lean')
def obj(m): return OUT/(m.replace('.','/')+'.olean')
def deps(m):
 r=[]
 for l in src(m).read_text().splitlines():
  h=re.match(r'^\s*(?:(?:public|private|meta)\s+)?import\s+(.*)',l)
  if h:
   for n in h.group(1).split('--')[0].split():
    if re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*',n) and src(n).is_file(): r.append(n)
 return list(dict.fromkeys(r))
def graph(targets):
 g={}; active=set()
 def visit(m):
  if m in active: raise RuntimeError('Import cycle: '+m)
  if m in g: return
  active.add(m); d=deps(m)
  for n in d: visit(n)
  active.remove(m); g[m]=d
 for m in targets: visit(m)
 return g
def build(m,ds):
 name=m.replace('.','-'); receipt=LOG/(name+'-strict-direct-receipt.json'); log=LOG/(name+'-strict-direct.log')
 h=sha(src(m)); dh={d:sha(obj(d)) for d in ds}
 if receipt.is_file() and obj(m).is_file():
  r=json.loads(receipt.read_text())
  if r.get('status')=='PASS' and r.get('source_sha256')==h and r.get('olean_sha256')==sha(obj(m)) and r.get('local_dependency_olean_sha256')==dh: return m,'REUSED',0
 obj(m).parent.mkdir(parents=True,exist_ok=True)
 env=os.environ.copy(); env['LEAN_PATH']=':'.join(map(str,[OUT]+sorted((PROJ/'.lake/packages').glob('*/.lake/build/lib/lean'))))
 t=time.monotonic()
 with log.open('w') as f: p=subprocess.run([str(LEAN),'-j1','-DwarningAsError=true','-o',str(obj(m)),str(src(m))],cwd=PROJ,env=env,stdout=f,stderr=subprocess.STDOUT)
 dt=round(time.monotonic()-t,3); stable=h==sha(src(m)); depsstable=dh=={d:sha(obj(d)) for d in ds}
 status='PASS' if p.returncode==0 and stable and depsstable else 'FAIL'
 r=dict(module=m,status=status,source_sha256=h,source_unchanged_during_check=stable,local_dependencies_unchanged_during_check=depsstable,local_dependency_olean_sha256=dh,exit_code=p.returncode,elapsed_seconds=dt,log=str(log.relative_to(ROOT)))
 if status=='PASS': r['olean_sha256']=sha(obj(m))
 receipt.write_text(json.dumps(r,indent=2)+'\n'); return m,status,dt
if __name__=='__main__':
 p=argparse.ArgumentParser(); p.add_argument('targets',nargs='+'); p.add_argument('--jobs',type=int,default=4); p.add_argument('--list',action='store_true'); a=p.parse_args(); g=graph(a.targets)
 if a.list: print(json.dumps(dict(count=len(g),modules=list(g)),indent=2)); raise SystemExit
 print(json.dumps(dict(targets=a.targets,closure=len(g),jobs=a.jobs)),flush=True)
 done=set(); pending=set(g); running={}; failed=[]; rank={m:i for i,m in enumerate(g)}
 with cf.ThreadPoolExecutor(max_workers=a.jobs) as pool:
  while pending or running:
   if not failed:
    for m in sorted(pending,key=rank.get):
     if len(running)>=a.jobs: break
     if all(d in done for d in g[m]): running[pool.submit(build,m,g[m])]=m; pending.remove(m)
   if not running: break
   finished,_=cf.wait(running,return_when=cf.FIRST_COMPLETED)
   for f in finished:
    running.pop(f); m,s,t=f.result(); print(json.dumps(dict(module=m,status=s,seconds=t,complete=len(done)+1,total=len(g))),flush=True)
    if s=='FAIL': failed.append(m); print((LOG/(m.replace('.','-')+'-strict-direct.log')).read_text(),flush=True)
    else: done.add(m)
 print(json.dumps(dict(passed_or_reused=len(done),total=len(g),failed=failed)),flush=True)
 raise SystemExit(bool(failed) or bool(pending))
