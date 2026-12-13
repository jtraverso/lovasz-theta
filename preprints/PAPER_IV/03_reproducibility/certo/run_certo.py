#!/usr/bin/env python3
"""Generate and independently replay exact Certo certificates.

Requires the real certo-math CLI; symbolic preparatory checks are not
counted as Certo certificates. The script does not install dependencies.
"""
from pathlib import Path
import argparse, hashlib, json, shutil, subprocess, sys, time

ROOT=Path(__file__).resolve().parent
CASES=[
    ('house_weighted_sos_identity','ideal'),
    ('weighted_sos_core','sos'),
    ('c5_four_edge_corner_margin','nonneg'),
    ('c5_four_edge_identity','ideal'),
    ('c5_four_edge_numerator','nonneg'),
    ('c5_full_support_identity','ideal'),
    ('c5_full_support_half_box','nonneg'),
    ('c5_full_support_sos_core','sos'),
    ('k2m_three_column_corner','nonneg'),
]
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--certo',default=shutil.which('certo'))
    ap.add_argument('--only',nargs='*')
    args=ap.parse_args()
    if not args.certo: raise SystemExit('Set --certo to an installed Certo CLI.')
    version=subprocess.run([args.certo,'--version'],capture_output=True,text=True,check=True).stdout.strip()
    (ROOT/'certo-version.txt').write_text(version+'\n')
    rows=[]
    for name,command in CASES:
        if args.only and name not in args.only: continue
        spec=ROOT/'specs'/f'{name}.py';cert=ROOT/'proofs'/f'{name}.json'
        cmd=[args.certo,command,str(spec),'--oneline','--self-check','--deadline','50','--cert',str(cert)]
        started=time.time()
        p=subprocess.run(cmd,capture_output=True,text=True,timeout=60)
        (ROOT/'proofs'/f'{name}.generation.log').write_text(p.stdout+p.stderr)
        row={'name':name,'command':cmd,'exit_code':p.returncode,'generation':p.stdout.strip(),'seconds':round(time.time()-started,3),'spec_sha256':sha(spec)}
        if p.returncode==0 and cert.exists():
            replay=[args.certo,'verify','--oneline','--spec',str(spec),str(cert)]
            v=subprocess.run(replay,capture_output=True,text=True,timeout=60)
            (ROOT/'proofs'/f'{name}.verify.log').write_text(v.stdout+v.stderr)
            row.update(verify_command=replay,verify_exit_code=v.returncode,verify=v.stdout.strip(),certificate_sha256=sha(cert))
            row['status']='PASS' if p.stdout.startswith('proved\t') and v.stdout.startswith('valid\tcomplete') and v.returncode==0 else 'FAIL'
        else: row['status']='FAIL'
        rows.append(row)
        print(json.dumps({k:row[k] for k in ['name','status','seconds','generation']}),flush=True)
        receipt={'certo':version,'status':'PASS' if all(x['status']=='PASS' for x in rows) else 'FAIL','certificates':rows,
          'scope':'Exact algebra, nonnegative polynomials and SOS cores; graph reductions, dual LP arguments and global theorems are separate prose/Lean obligations.'}
        (ROOT/'CERTO-RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n')
    return 0 if all(x['status']=='PASS' for x in rows) else 1
if __name__=='__main__': sys.exit(main())
