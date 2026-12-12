#!/usr/bin/env python3
"""Bounded synthetic transport checks; no Lean or remote operations."""
import ast, hashlib, importlib.util, io, json, os, subprocess, sys
from pathlib import Path
from unittest.mock import patch
from zipfile import ZipFile, ZIP_DEFLATED
sys.dont_write_bytecode = True
STAGE=Path(__file__).resolve().parents[1]
SCRIPTS=STAGE/'.github/scripts'
CASES=STAGE/'validation/cases'
PAPER='preprints/PSD-QUADRATIC-IV'
FULL='distributions/PSD-QUADRATIC-IV/psd-quadratic-paper-iv-v1.0.1.zip'
FORMAL=PAPER+'/05_formalization/psd-iv-formal-preprint-1.0.1.zip'
PARTS='distributions/PSD-QUADRATIC-IV/archive-parts'
STEM='psd-quadratic-paper-iv-v1.0.1'
checks=[]
def load(name):
    spec=importlib.util.spec_from_file_location(name.replace('-','_'),SCRIPTS/name)
    module=importlib.util.module_from_spec(spec); spec.loader.exec_module(module); return module
transport=load('materialize-paper-iv-archives.py')
assets=load('prepare-paper-iv-assets.py')
publisher=load('publish-paper-iv-release.py')
def sha(data): return hashlib.sha256(data).hexdigest()
def record(data):
    return {'bytes':len(data),'sha256':sha(data),'git_blob_sha':hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()}
def save(root,manifest): (root/PARTS/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
def fixture(name):
    root=CASES/name; root.mkdir(parents=True); paper=root/PAPER
    for i,relative in enumerate(assets.DOCUMENTS):
        p=paper/relative; p.parent.mkdir(parents=True,exist_ok=True); p.write_bytes(f'%PDF synthetic fixture {i}\n'.encode())
    (paper/'README.md').write_text('Synthetic fixture, not scientific content.\n')
    buffer=io.BytesIO()
    with ZipFile(buffer,'w',ZIP_DEFLATED) as z: z.writestr('formal/example.txt','Synthetic source.\n')
    formal=buffer.getvalue(); (root/FORMAL).write_bytes(formal); buffer=io.BytesIO()
    with ZipFile(buffer,'w',ZIP_DEFLATED) as z:
        for p in sorted(paper.rglob('*')):
            if p.is_file(): z.writestr(STEM+'/'+p.relative_to(paper).as_posix(),p.read_bytes())
    payloads={FULL:buffer.getvalue(),FORMAL:formal}; (root/PARTS).mkdir(parents=True)
    manifest={'schema':transport.SCHEMA,'artifacts':[]}
    for destination,data in payloads.items():
        parts=[]; middle=len(data)//2
        for i,block in enumerate([data[:middle],data[middle:]],1):
            name=PARTS+'/'+Path(destination).name+f'.part{i:03d}'; (root/name).write_bytes(block)
            parts.append({'path':name,**record(block)})
        manifest['artifacts'].append({'destination':destination,**record(data),'parts':parts})
    save(root,manifest)
    (root/FULL).with_suffix('.zip.sha256').write_text(sha(payloads[FULL])+'  '+Path(FULL).name+'\n')
    (root/FORMAL).unlink(); return root,manifest,payloads
def no_temp(root): assert not list(root.rglob('*.tmp'))
def passed(name): checks.append({'check':name,'status':'PASS'})
def corrupt(root,manifest):
    p=root/manifest['artifacts'][-1]['parts'][-1]['path']; b=p.read_bytes(); p.write_bytes(bytes([b[0]^1])+b[1:])
def rejected(name,mutate,existing=False):
    root,m,data=fixture(name)
    if existing: transport.materialize(root)
    mutate(root,m)
    try: transport.materialize(root)
    except (ValueError,OSError,RuntimeError): pass
    else: raise AssertionError('Accepted invalid fixture '+name)
    no_temp(root)
    if existing: assert all((root/d).read_bytes()==v for d,v in data.items())
    else: assert not(root/FULL).exists() and not(root/FORMAL).exists()
    passed(name)
def manifest_change(root,m,kind):
    if kind=='final-hash': m['artifacts'][-1]['sha256']='0'*64
    elif kind=='boolean-size': m['artifacts'][0]['parts'][0]['bytes']=True
    else: m['artifacts'][0]['parts'][0]['path']=kind
    save(root,m)
def linked(root,m,kind):
    p=root/PARTS/'manifest.json' if kind=='manifest' else root/m['artifacts'][0]['parts'][0]['path']
    if kind in ['manifest','part']:
        target=root/(kind+'-real'); p.rename(target); p.symlink_to(target)
    else:
        p=root/PARTS; target=root.parent/(root.name+'-external') if kind=='external' else root/'actual-parts'
        p.rename(target); p.symlink_to(target,target_is_directory=True)
def main():
    assert not CASES.exists(),'Use a new validation/cases directory'
    for p in SCRIPTS.glob('*.py'): ast.parse(p.read_text(),filename=str(p))
    passed('Python syntax')
    root,m,data=fixture('reconstruction'); first=transport.materialize(root)
    before={d:((root/d).stat().st_ino,(root/d).stat().st_mtime_ns) for d in data}
    second=transport.materialize(root)
    assert all(r['status']=='MATERIALIZED' for r in first['artifacts'])
    assert all(r['status']=='ALREADY_VERIFIED' for r in second['artifacts'])
    assert all((root/d).read_bytes()==v for d,v in data.items())
    assert before=={d:((root/d).stat().st_ino,(root/d).stat().st_mtime_ns) for d in data}; no_temp(root)
    passed('Byte-exact reconstruction and idempotence without changing existing files')
    rejected('corrupt-second-part',corrupt)
    rejected('existing-ZIPs-do-not-mask-corrupt-parts',corrupt,existing=True)
    rejected('missing-second-part',lambda r,m:(r/m['artifacts'][-1]['parts'][-1]['path']).unlink())
    for label,value in [('final-hash','final-hash'),('boolean-size','boolean-size'),('traversal','../escape'),('absolute','/tmp/escape'),('noncanonical',PARTS+'/./part')]:
        rejected(label,lambda r,m,v=value:manifest_change(r,m,v))
    for kind in ['manifest','part','internal','external']:
        rejected('symlink-'+kind,lambda r,m,k=kind:linked(r,m,k))
    root,_,_=fixture('existing-conflict'); conflict=b'Existing bytes must survive.'; (root/FULL).write_bytes(conflict)
    try: transport.materialize(root)
    except ValueError: pass
    else: raise AssertionError('Accepted conflicting existing ZIP')
    assert(root/FULL).read_bytes()==conflict and not(root/FORMAL).exists(); no_temp(root)
    passed('Conflicting existing ZIP is never replaced')
    root,_,_=fixture('concurrent-conflict'); real_link=os.link; injected=False
    def racing_link(src,dst,**kwargs):
        nonlocal injected
        if not injected:
            injected=True; fd=os.open(dst,os.O_CREAT|os.O_EXCL|os.O_WRONLY,0o600,dir_fd=kwargs['dst_dir_fd'])
            with os.fdopen(fd,'wb') as stream: stream.write(conflict)
        return real_link(src,dst,**kwargs)
    with patch.object(transport.os,'link',racing_link):
        try: transport.materialize(root)
        except ValueError: pass
        else: raise AssertionError('Accepted concurrent conflicting ZIP')
    assert(root/FULL).read_bytes()==conflict and not(root/FORMAL).exists(); no_temp(root)
    passed('Atomic no-replace installation handles concurrent conflict and cleans temporaries')
    root,_,data=fixture('assets'); output=root/'staged-assets'; assets.prepare(output,root)
    observed=publisher.local_assets(output)
    assert set(observed)==publisher.EXPECTED and len(observed)==8
    assert(output/Path(FORMAL).name).read_bytes()==data[FORMAL]
    assert len((output/'SHA256SUMS').read_text().splitlines())==7
    passed('Automatic materialization; eight assets; SHA256SUMS covers the other seven')
    p=output/Path(FORMAL).name; b=p.read_bytes(); p.write_bytes(bytes([b[0]^1])+b[1:])
    try: publisher.local_assets(output)
    except ValueError: pass
    else: raise AssertionError('Accepted changed formal ZIP asset')
    passed('Changed formal ZIP asset rejected')
    for event,ref in [('pull_request','refs/heads/main'),('workflow_dispatch','refs/heads/main'),('push','refs/heads/review')]:
        with patch.dict(os.environ,{'GITHUB_EVENT_NAME':event,'GITHUB_REF':ref}),patch.object(sys,'argv',['publisher','--assets',str(output),'--notes',str(root/PAPER/'README.md')]),patch.object(publisher,'run',side_effect=AssertionError('External command attempted')):
            try: publisher.main()
            except RuntimeError as error: assert 'only for a verified push to main' in str(error)
            else: raise AssertionError('Publication guard accepted event')
    passed('PR, dispatch and non-main publication rejected before external commands')
    import yaml
    workflow_path=STAGE/'.github/workflows/paper-iv-release.yml'
    workflow=yaml.load(workflow_path.read_text(),Loader=yaml.BaseLoader)
    runs=[s.get('run','') for s in workflow['jobs']['verify']['steps']]
    assert next(i for i,s in enumerate(runs) if 'materialize-paper-iv-archives.py' in s)<next(i for i,s in enumerate(runs) if 'verify_package.py' in s)
    assert workflow['jobs']['publish']['if']=="github.event_name == 'push' && github.ref == 'refs/heads/main' && needs.verify.result == 'success'"
    assert workflow['permissions']=={'contents':'read'} and workflow['jobs']['publish']['permissions']=={'contents':'write'}
    for event in ['push','pull_request']:
        for script in ['materialize-paper-iv-archives.py','prepare-paper-iv-archive-parts.py']:
            assert '.github/scripts/'+script in workflow['on'][event]['paths']
    for job in workflow['jobs'].values():
        for step in job['steps']:
            if 'run' in step: subprocess.run(['bash','-n'],input=step['run'],text=True,check=True)
    passed('Workflow syntax, early materialization, transport triggers and publication guards')
    for flag in ['--repo-root','--repository-root']:
        subprocess.run([sys.executable,'-B',str(SCRIPTS/'materialize-paper-iv-archives.py'),flag,str(CASES/'reconstruction')],check=True,stdout=subprocess.DEVNULL)
    passed('Both repository-root command aliases')
    paths=[*sorted(SCRIPTS.glob('*.py')),workflow_path,Path(__file__)]
    result={'status':'PASS_BOUNDED_TRANSPORT_VALIDATION','checks':checks,'production_archive_hashes_in_this_receipt':False,'fixture_content':'Synthetic ZIP and PDF bytes only','lean_build_performed':False,'publication_performed':False,'network_or_github_calls':0,'file_sha256':{p.relative_to(STAGE).as_posix():sha(p.read_bytes()) for p in paths}}
    (STAGE/'validation/TRANSPORT-CI-VALIDATION.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'passed_checks':len(checks)},indent=2))
if __name__=='__main__': main()
