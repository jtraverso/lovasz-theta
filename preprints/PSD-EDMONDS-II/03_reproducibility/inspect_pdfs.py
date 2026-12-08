"""Produce the print audit as JSON on stdout. Requires PyMuPDF."""
import hashlib
import json
from pathlib import Path
import re

import fitz

ROOT = Path(__file__).resolve().parents[1]


def inspect(stem):
    source = (ROOT / stem).with_suffix(".md")
    pdf = source.with_suffix(".pdf")
    md = source.read_text()
    doc = fitz.open(pdf)
    pages = [page.get_text() for page in doc]
    text = "\n".join(pages)
    if any(not p.strip() for p in pages) or "??" in text or "\ufffd" in text:
        raise ValueError(f"Blank page or unresolved output in {pdf.name}")
    record = re.search(r'^\**DOI.*?https://doi\.org/(10\.5281/zenodo\.\d+)', md[:1200], re.M)
    doi = record[1] if record else None
    uris = [link for p in doc for link in p.get_links()]
    urls = [x.get("uri","") for x in uris]
    if (doi and "https://doi.org/"+doi not in urls) or not any("github.com/jtraverso/lovasz-theta" in u for u in urls):
        raise ValueError(f"Title page links in {pdf.name}")
    if "Preprint 1.0" not in pages[0] or (doi and doi not in pages[0]) or "Juan Pablo" not in pages[0]:
        raise ValueError(f"Edition on title page of {pdf.name}")
    tags = re.findall(r"\\tag\{(\d+\.\d+)\}", md)
    if len(set(tags))!=len(tags):
        raise ValueError('Duplicate equation labels')
    standalone = {line.strip() for pg in pages for line in pg.splitlines()}
    if not all(f"({tag})" in standalone for tag in tags):
        raise ValueError(f"Equation labels in {pdf.name}")
    figures = []
    for p in doc:
        if re.search(r"(?:Figure|Figura)\s+1\.",p.get_text()) and (p.get_xobjects() or p.get_images()):
            figures.append(p.number+1)
    if stem.startswith("01_") and not figures:
        raise ValueError(f"No captioned figure in {pdf.name}")
    if "AUDITPLACEHOLDER" in text or "DOI_PENDING" in text:
        raise ValueError("Unresolved placeholder")
    return dict(path=pdf.relative_to(ROOT).as_posix(), sha256=hashlib.sha256(pdf.read_bytes()).hexdigest(),
                pages=len(doc), edition_doi=doi, links=len(uris), equation_labels=tags, figure_pages=figures)


if __name__ == "__main__":
    docs = [inspect(f"{directory}/{name}-{lang}") for directory, name in
            [("01_manuscript","paper-ii"),("05_formalization","companion")] for lang in ("en","es")]
    print(json.dumps(docs,indent=2,ensure_ascii=False))
