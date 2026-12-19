#!/usr/bin/env python3
"""Render publication pages and contact sheets for human visual review."""
from pathlib import Path
import hashlib
import json
import re
import fitz
from PIL import Image, ImageDraw

ROOT = Path(__file__).resolve().parent.parent
TMP = ROOT / '02_validation/visual/pages'
CONTACT = ROOT / '02_validation/visual'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    TMP.mkdir(parents=True, exist_ok=True)
    CONTACT.mkdir(parents=True, exist_ok=True)
    receipt = json.loads((ROOT / '02_validation/PDF-RENDER-RECEIPT.json').read_text())
    rows = []
    for output in receipt['outputs']:
        pdf = ROOT / output['pdf']
        assert sha(pdf) == output['pdf_sha256']
        doc = fitz.open(str(pdf))
        sheets = []
        critical = {0, len(doc) - 1}
        needles = ['Bit complexity.', 'Complejidad de bits.', '6. Formal companion', '6. Companion formal', '(C.4)', '(C.8)', 'D.1.', 'C(A,B)', 'C(𝐴, 𝐵)']
        link_issues = []
        for i, page in enumerate(doc):
            text = page.get_text()
            if any(needle in text for needle in needles):
                critical.add(i)
                if i + 1 < len(doc):
                    critical.add(i + 1)
            if pdf.name.startswith('companion-'):
                critical.add(i)
            for link in page.get_links():
                if link.get('kind') == fitz.LINK_URI:
                    if not re.match(r'^(https?://|mailto:)', link.get('uri', '')):
                        link_issues.append({'page':i+1,'link':link})
                elif link.get('kind') in {fitz.LINK_LAUNCH, fitz.LINK_GOTOR}:
                    link_issues.append({'page':i+1,'link':link})
        for start in range(0, len(doc), 16):
            canvas = Image.new('RGB', (4*310, 4*455), 'white')
            draw = ImageDraw.Draw(canvas)
            for offset, i in enumerate(range(start, min(start+16,len(doc)))):
                pix = doc[i].get_pixmap(matrix=fitz.Matrix(0.48,0.48))
                image = Image.frombytes('RGB', (pix.width,pix.height), pix.samples)
                image.thumbnail((300,425))
                x,y = (offset%4)*310, (offset//4)*455
                draw.text((x+7,y+5), f'{pdf.stem} / {i+1}', fill='black')
                canvas.paste(image,(x+(310-image.width)//2,y+25))
            p = CONTACT/f'{pdf.stem}-pages-{start+1}-{min(start+16,len(doc))}.png'
            canvas.save(p)
            sheets.append({'path':p.relative_to(ROOT).as_posix(),'sha256':sha(p)})
        images=[]
        for i in sorted(critical):
            p=TMP/f'{pdf.stem}-page-{i+1}.png'
            doc[i].get_pixmap(matrix=fitz.Matrix(1.4,1.4)).save(p)
            images.append({'page':i+1,'path':p.relative_to(ROOT).as_posix(),'sha256':sha(p)})
        assert not link_issues,link_issues
        rows.append({'pdf':pdf.relative_to(ROOT).as_posix(),'pdf_sha256':sha(pdf),'source':output['source'],'source_sha256':output['source_sha256'],'pages':len(doc),'contact_sheets':sheets,'critical_pages':images,'external_link_check':'PASS','visual_review':'PENDING'})
    data={'status':'PENDING_VISUAL_REVIEW','edition':'1.0.2','render_receipt_sha256':sha(ROOT/'02_validation/PDF-RENDER-RECEIPT.json'),'outputs':rows,'render_script_sha256':sha(Path(__file__))}
    (ROOT/'02_validation/PDF-VISUAL-QA.json').write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps({'status':data['status'],'documents':[{'pdf':x['pdf'],'pages':x['pages'],'critical_pages':[p['page'] for p in x['critical_pages']],'contact_sheets':len(x['contact_sheets'])} for x in rows]}))

if __name__ == '__main__':
    main()
