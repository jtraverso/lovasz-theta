"""Bind the private bilingual review to fresh Lean, export, and PDF gates."""
from pathlib import Path
import argparse,hashlib,json,re,sys
from final_gate_state import require_fresh_final_gate
from verify_export_closure import require_fresh_export_gate
from verify_optimization_compatibility import verify as compatibility
ROOT=Path(__file__).resolve().parent.parent
OUT=ROOT/'review/preprint-1.0.1'
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def require(x,message):
    if not x:raise ValueError(message)
def verify(write=True):
    selected=require_fresh_final_gate();export=require_fresh_export_gate();compatibility(write=False)
    sys.path.insert(0,str(ROOT));from prepare_private_review import math_nodes
    pp=OUT/'REVIEW-PROVENANCE.json';prov=json.loads(pp.read_text())
    require(prov['edition']=='1.0.1' and prov['publication_status']=='PRIVATE_REVIEW','private edition identity')
    require(prov['formal_gate_status']=='PASS','companions not finalized')
    for path,expected in prov['formal_receipts'].items():require(digest(ROOT/path)==expected,'stale formal receipt '+path)
    generator_fields={'generator_sha256':'prepare_private_review.py','optimization_editor_sha256':'integrate_optimization_review.py','companion_generator_sha256':'prepare_companions_review.py'}
    for field,name in generator_fields.items():require(prov[field]==digest(ROOT/name),'stale editorial generator '+name)
    math={};source_rows={}
    pattern=r'^\*\*(?:(?:Theorem|Lemma|Proposition|Corollary|Conjecture)|(?:Teorema|Lema|Proposición|Corolario|Conjetura))[^\n]*'
    for row in prov['sources']:
        language=row['language'];base=ROOT/row['source'];p=ROOT/row['review']
        require(digest(base)==row['source_sha256'],'changed manuscript baseline')
        require(digest(p)==row['review_sha256'],'changed review manuscript')
        before=base.read_text();after=p.read_text()
        tags=re.findall(r'\\tag\{([^}]+)\}',after)
        require(tags==re.findall(r'\\tag\{([^}]+)\}',before) and len(tags)==84,'equation tag preservation')
        require(re.findall(pattern,before,re.M)==re.findall(pattern,after,re.M),'numbered statements changed')
        ack='## Acknowledgments' if language=='en' else '## Agradecimientos'
        require(before[before.index(ack):]==after[after.index(ack):],'author sections changed')
        require('1.0.1' in after[:1000],'edition label missing')
        math[language]=math_nodes(after);source_rows[language]=row
    require(set(math)=={'en','es'} and math['en']==math['es'],'bilingual mathematics mismatch')
    require(len(math['en'])==prov['bilingual_math_expressions'],'stale bilingual count')
    for name,expected in prov['companions'].items():
        p=OUT/name;require(digest(p)==expected,'stale companion '+name)
        require(not re.search(r'\{\{[A-Z_]+\}\}',p.read_text()),'unfilled companion field')
    rp=OUT/'PDF-RENDER-RECEIPT.json';qp=OUT/'PDF-VISUAL-QA.json';render=json.loads(rp.read_text());qa=json.loads(qp.read_text())
    require(render['status']=='PASS' and render['publication_status']=='PRIVATE_REVIEW','PDF render did not pass privately')
    require(qa['status']=='PASS' and qa.get('observed') is True,'PDF visual review not observed')
    require(qa.get('render_receipt_sha256')==digest(rp),'visual review bound to another render')
    for path,expected in render['layout_sources'].items():require(digest(ROOT/path)==expected,'stale PDF layout '+path)
    rows={r['language']:r for r in render['outputs']};visual={r['language']:r for r in qa['outputs']}
    require(set(rows)==set(visual)=={'en','es'},'missing PDF language')
    for language,row in rows.items():
        p=ROOT/row['pdf'];v=visual[language]
        require(row['status']=='PASS' and not row['missing_glyphs'] and not row['tex_issues'],'PDF layout issue')
        require(digest(ROOT/row['source'])==row['source_sha256']==source_rows[language]['review_sha256'],'stale PDF source')
        require(digest(p)==row['pdf_sha256']==v['pdf_sha256'],'stale PDF bytes')
        require(v['source_sha256']==row['source_sha256'],'visual review source mismatch')
        require(p.stat().st_size==row['pdf_bytes'] and p.read_bytes()[:5]==b'%PDF-','PDF file identity')
        require(v['pages']==row['pages'] and v['all_pages_reviewed'] is True and bool(v['full_size_pages']) and not v['findings'],'incomplete visual QA')
        require(all(isinstance(n,int) and 1<=n<=row['pages'] for n in v['full_size_pages']),'invalid reviewed page')
    anchors={p:digest(ROOT/p) for p in ['audit/FINAL-FREEZE-RECEIPT.json','audit/EXPORT-CLOSURE-RECEIPT.json','audit/OPTIMIZATION-COMPATIBILITY.json']}
    if write:
        prov.update(status='PASS_PRIVATE_AUTHOR_REVIEW',formal_gate_status='PASS',verified_selected_endpoints=selected['unique_endpoints'],verified_new_endpoints=selected['unique_endpoints']-606,final_gate_receipts=anchors)
        prov.pop('candidate_selected_endpoints',None);prov.pop('candidate_new_endpoints',None)
        pp.write_text(json.dumps(prov,indent=2)+'\n')
    require(prov['status']=='PASS_PRIVATE_AUTHOR_REVIEW' and prov['final_gate_receipts']==anchors,'review provenance not finalized')
    result={'status':'PASS','edition':'1.0.1','publication_status':'PRIVATE_REVIEW','selected_endpoints':selected['unique_endpoints'],'catalog_declarations':export['declarations'],'public_proofs':export['public_proofs'],'equation_tags':84,'bilingual_math_expressions':len(math['en']),'pages':{language:row['pages']for language,row in rows.items()},'sources':{str(p.relative_to(ROOT)):digest(p)for p in OUT.rglob('*') if p.is_file()},'anchors':anchors,'verifier_sha256':digest(Path(__file__))}
    target=ROOT/'audit/PREPRINT-101-REVIEW-RECEIPT.json'
    if write:target.write_text(json.dumps(result,indent=2)+'\n')
    else:require(json.loads(target.read_text())==result,'saved private review receipt is stale')
    return result
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');a=p.parse_args()
    try:
        r=verify(write=not a.check);print(json.dumps({k:r[k]for k in ['status','edition','publication_status','selected_endpoints','pages']}))
    except (Exception,SystemExit) as e:
        if not a.check:(ROOT/'audit/PREPRINT-101-REVIEW-RECEIPT.json').write_text(json.dumps({'status':'PENDING','error':str(e)[:3000]},indent=2)+'\n')
        raise
