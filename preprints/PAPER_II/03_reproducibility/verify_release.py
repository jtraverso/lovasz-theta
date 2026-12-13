"""Verify the complete Paper II edition offline, using only the standard library."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "04_integrity/manifest_sha256.txt"
SCRIPTS = ROOT / "03_reproducibility"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def math_stream(s):
    fields = re.findall(r"\$\$(.*?)\$\$|(?<!\$)\$(?!\$)([^\n$]*?)\$(?!\$)",s,re.S)
    return [re.sub(r"\\text\{[^}]*\}",r"\\text{}",display or inline) for display,inline in fields]


def check_local_links(p):
    for target in re.findall(r"\]\(([^\s)]+)\)",p.read_text()):
        u=urlsplit(target)
        if not u.scheme and u.path:
            resolved=(p.parent/unquote(u.path)).resolve()
            require(resolved.is_relative_to(ROOT) and resolved.exists(), f"{p.name}: {target}")


def check_documents():
    cff = (ROOT/'CITATION.cff').read_text()
    m = re.search(r'^  doi: "(10\.5281/zenodo\.\d+)"$',cff,re.M)
    require(m is not None and m[1]=="10.5281/zenodo.24988172",
            "The citation must use the author-supplied DOI for Paper II")
    doi = m[1]
    transcript=(ROOT/'04_integrity/axiom-audit-72.txt').read_text()
    names=re.findall(r"^'PSDEdmonds\.(\w+)' (?:depends on axioms|does not depend)",transcript,re.M)
    require(len(set(names))==len(names)==72,"Audit transcript queries")
    rendering=json.loads((ROOT/'02_validation/document-checks.json').read_text())
    require(len(rendering)==4,"Four independent PDF checks required")
    art={x['path']:x for x in rendering}
    expected_tags=None
    for folder,name in [('01_manuscript','paper-ii'),('05_formalization','companion')]:
        pair = []
        for lang in ('en','es'):
            mdfile = ROOT/folder/f'{name}-{lang}.md'
            md=mdfile.read_text()
            tex=mdfile.with_suffix('.tex').read_text()
            pdf=mdfile.with_suffix('.pdf')
            require('Preprint 1.0' in md[:1200] and doi in md[:1200] and doi in tex,"Edition metadata")
            require('https://github.com/jtraverso/lovasz-theta' in md[:1500],"Official series repository")
            require(all(k not in md for k in ('DOI_PENDING','Reserved DOI','Private review draft','Borrador privado','AUDITPLACEHOLDER')),mdfile.name)
            require(pdf.read_bytes().startswith(b'%PDF-') and b'%%EOF' in pdf.read_bytes()[-64:],"Malformed PDF")
            metrics=art[pdf.relative_to(ROOT).as_posix()]
            require(metrics['edition_doi']==doi,'DOI mismatch between title pages and citation')
            require(metrics['sha256']==digest(pdf) and metrics['pages']>1,"PDF differs from print audit")
            if name=='paper-ii':
                tags=re.findall(r"\\tag\{(\d+\.\d+)\}",md)
                require(tags==metrics['equation_labels'] and len(tags)==len(set(tags))==18 and metrics['figure_pages'],"Manuscript tags or figure")
                if expected_tags is None:
                    expected_tags=tags
                require(tags==expected_tags,"Bilingual equation numbering")
                body,refs=re.split(r'\n## (?:References|Referencias)\s*\n',md)
                require([int(i) for i in re.findall(r'^(\d+)\. ',refs,re.M)]==list(range(1,11)),"Bibliography")
                require(all(re.search(r'\['+str(i)+r'(?:\]|, )',body) for i in range(1,11)),"Uncited reference")
                for token in [r'(\lambda_i)_{i=1}^n',r'n_+',r'\{-1,0,1\}',r'\begin{pmatrix}1&1\\1&1\end{pmatrix}',
                              r'\begin{pmatrix}1&u^T\\u&I_d\end{pmatrix}',r'|(Y^2)_{v_4v_2}|',
                              r'\begin{cases}',r'r\ge2,\\',r'\{-1,1\}^{p\times q}',r'\mathcal C(G)=\{',r'\mathcal Q_r(G)=\{']:
                    require(token in md and token in tex, f"{mdfile.name}: {token}")
                rank_formula=r'h^2=(\operatorname{tr}X)^2\le\operatorname{rank}(X)\operatorname{tr}(X^2)\le(2h-1)\operatorname{rank}(X).'
                require('\n$$\n'+rank_formula+'\n$$\n' in md and rank_formula in tex,"Self-contained odd-block rank proof")
                require('../04_integrity/axiom-audit-72.txt' in md and '77e713e' not in md,"Axiom audit provenance")
                require('Claude (Anthropic)' in md and 'Benjamín' in md and '15A42' in md,"Author metadata")
            else:
                require(all('`'+n+'`' in md for n in names),"Companion omits an audited declaration")
            pair.append(math_stream(md))
        require(pair[0]==pair[1],name+": bilingual math streams differ")
        print(f"PASS {name}: six files, {len(pair[0])} bilingual mathematical expressions")
    for p in ROOT.rglob('*.md'):
        check_local_links(p)


def check_manifest():
    rows = [l.split('  ',1) for l in MANIFEST.read_text().splitlines()]
    listing = {name for _,name in rows}
    actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*')
              if p.is_file() and p!=MANIFEST}
    require(len(listing)==len(rows) and listing==actual,"Manifest inventory differs: "+str(actual^listing))
    for h,name in rows:
        require(digest(ROOT/name)==h,"SHA-256 mismatch: "+name)
    print(f"PASS all {len(rows)} SHA-256 entries and exact inventory")


if __name__ == "__main__":
    check_documents()
    subprocess.run([sys.executable,str(SCRIPTS/'verify_frozen_lean.py')],check=True)
    examples=subprocess.check_output([sys.executable,str(SCRIPTS/'check_examples.py')])
    require(examples==(ROOT/'02_validation/examples.txt').read_bytes(),"Finite example results differ")
    print('PASS exact mathematical examples')
    check_manifest()
