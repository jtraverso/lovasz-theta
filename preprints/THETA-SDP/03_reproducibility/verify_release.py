"""Check the complete bilingual edition and its frozen mathematical content."""
from pathlib import Path
from collections import Counter
import hashlib
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / '04_integrity' / 'manifest_sha256.txt'
DOI = '10.5281/zenodo.24973117'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def mathematical_content(text):
    tokens = re.findall(r'\$\$(.*?)\$\$|(?<!\$)\$(?!\$)([^\n$]*?)\$(?!\$)', text, re.S)
    return [re.sub(r'\\text\{[^}]*\}', r'\\text{}', display or inline) for display, inline in tokens]


def cited_numbers(body):
    found = set()
    for ref in re.findall(r'\[([1-9][^\n\]]*)\](?!\()', body):
        for entry in ref.split(';'):
            match = re.match(r'\s*(\d+(?:,\s*\d+(?=,|$))*)', entry)
            if match:
                found.update(map(int, re.findall(r'\d+', match[1])))
    return found


def verify_sources():
    mans, comps = [], []
    transcript = (ROOT / '04_integrity' / 'axiom-audit-153.txt').read_text()
    decls = re.findall(r"'ThetaSDP\.(\w+)' depends on axioms:", transcript)
    for lang in ('en','es'):
        paths = (ROOT / '01_manuscript' / ('paper-i-'+lang), ROOT / '05_formalization' / ('companion-'+lang))
        for path in paths:
            for ext in ('.md','.tex','.pdf'):
                require(path.with_suffix(ext).stat().st_size > 5000, f'Missing edition: {path}{ext}')
            pdf = path.with_suffix('.pdf').read_bytes()
            require(pdf.startswith(b'%PDF-') and b'%%EOF' in pdf[-128:], str(path))
        md, co = [p.with_suffix('.md').read_text() for p in paths]
        for s in (md, co):
            require(DOI in s and '1.0.1' in s and 'Reserved DOI' not in s, 'EDITION or DOI')
        require('15A83, 90C22' in md and 'Claude Opus 5.5' in md and 'Benjamín' in md, 'Editorial metadata')
        require('figures/star-box.png' in md and 'figures/star-box.pdf' in paths[0].with_suffix('.tex').read_text(), 'Star figure')
        body, refs = re.split(r'\n## (?:References|Referencias)\s*\n',md)
        refset={int(i) for i in re.findall(r'^(\d+)\. ',refs,re.M)}
        require(refset == set(range(1,19)) and refset <= cited_numbers(body),'Incomplete bibliography')
        require('Table A.1' not in body and 'Tabla A.1' not in body and '#print axioms' not in body, 'Formal details in main')
        require(all(re.search(r'(?<!\w)'+re.escape(d)+r'(?!\w)',co) for d in decls), 'Companion coverage')
        tags = re.findall(r'\\tag\{([^}]+)\}',md)
        require(len(tags)==len(set(tags))==77, 'Equation labels')
        require(len(re.findall(r'^\*\*(?:Theorem|Lemma|Corollary|Proposition|Teorema|Lema|Corolario|Proposición) \d+\.\d+',md,re.M))==31, 'Numbered results')
        mans.append(md); comps.append(co)
    require(mathematical_content(mans[0]) == mathematical_content(mans[1]), 'Bilingual mathematical expressions differ')
    require(re.findall(r'\\tag\{([^}]+)\}',mans[0])==re.findall(r'\\tag\{([^}]+)\}',mans[1]), 'Bilingual numbering')
    require((ROOT/'01_manuscript/figures/star-box.png').exists() and (ROOT/'01_manuscript/figures/star-box.pdf').exists(), 'Figures')
    require(len(list((ROOT/'04_integrity/history').glob('axiom-audit*.txt')))==9,'Historical transcripts')
    require([p.name for p in (ROOT/'04_integrity').glob('axiom-audit*.txt')]==['axiom-audit-153.txt'], 'Current transcript')


def verify_manifest():
    rows = [s.split('  ',1) for s in MANIFEST.read_text().splitlines()]
    listed = {path for _,path in rows}
    actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*') if p.is_file() and p != MANIFEST}
    require(len(rows) == len(listed) and listed == actual, 'Distribution contents differ from manifest')
    for digest,name in rows:
        require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == digest,'SHA-256 mismatch: '+name)
    return len(rows)


if __name__ == '__main__':
    verify_sources()
    subprocess.run([sys.executable,str(ROOT/'03_reproducibility/verify_frozen_lean.py')],check=True)
    n=verify_manifest()
    print(f'PASS: bilingual manuscripts and companions, 31 results, 77 equation tags, 153 declarations, {n} SHA-256 entries.')
