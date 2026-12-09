#!/usr/bin/env python3
"""Check the four PDFs against their Markdown, TeX, links, and page geometry.

Optionally render every page to a contact sheet per work for independent visual review.
Requires PyMuPDF. Rendering also requires Pillow. Run after build_documents.py.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import unicodedata
from urllib.parse import urlsplit
import fitz

ROOT = Path(__file__).resolve().parents[1]
WORKS = ["01_manuscript/paper-iii-en", "01_manuscript/paper-iii-es",
         "05_formalization/companion-en", "05_formalization/companion-es"]


def normalized(s):
    return " ".join(unicodedata.normalize("NFKC", s).split())


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def contact_sheet(doc, stem, directory):
    from PIL import Image, ImageDraw
    directory.mkdir(exist_ok=True, parents=True)
    cols = min(len(doc), 4)
    sheet = Image.new("RGB", (cols * 330, ((len(doc) + cols - 1) // cols) * 485), "white")
    for i, page in enumerate(doc):
        pix = page.get_pixmap(matrix=fitz.Matrix(.56, .56), alpha=False)
        im = Image.frombytes("RGB", (pix.width, pix.height), pix.samples)
        im.thumbnail((324, 455))
        x, y = (i % cols) * 330, (i // cols) * 485
        sheet.paste(im, (x, y + 16))
        ImageDraw.Draw(sheet).text((x + 8, y), f"{stem}  {i + 1}", fill="black")
    sheet.save(directory / (stem + ".jpg"), quality=88)


def inspect(work, render_dir):
    base = ROOT / work
    md, tex, pdf = (base.with_suffix(suffix) for suffix in (".md", ".tex", ".pdf"))
    manuscript = base.name.startswith("paper-")
    lang = base.name[-2:]
    doc = fitz.open(pdf)
    source = md.read_text()
    tex_source = tex.read_text()
    tree = json.loads(subprocess.check_output(["pandoc", "-f", "markdown+tex_math_dollars+autolink_bare_uris", "-t", "json", str(md)]))
    def walk(node):
        if isinstance(node, dict):
            yield node
            for value in node.values():
                yield from walk(value)
        elif isinstance(node, list):
            for value in node:
                yield from walk(value)
    parsed = [item for item in walk(tree["blocks"]) if item.get("t") == "Math" and item["c"][0]["t"] == "DisplayMath"]
    displays = source.splitlines().count("$$")
    assert displays % 2 == 0 and len(parsed) == displays // 2, (base.name, "unparsed display math", displays, len(parsed))
    assert all(item["c"][1].strip() for item in parsed)
    assert not any(item.get("t") == "Str" and "$$" in item["c"] for item in walk(tree["blocks"]))
    assert r"\$\$" not in tex_source
    page_text = [normalized(page.get_text()) for page in doc]
    text = " ".join(page_text)
    assert "24989840" in text and "Preprint 1.0" in text, (base.name, "metadata")
    assert all(len(s) > 80 for s in page_text), (base.name, "empty page")
    assert not re.search(r"\?\?|\\(?:lambda|begin\{|tag\{|mathcal|operatorname|sqrt)|\ufffd", text), (base.name, "rendered source")
    source_links = [node["c"][-1][0] for node in walk(tree["blocks"])
                    if node.get("t") == "Link" and not node["c"][-1][0].startswith("#")]
    seen_links = set()
    for page in doc:
        assert abs(page.rect.width - 595.28) < 0.5 and abs(page.rect.height - 841.89) < 0.5
        for x0, y0, x1, y1, *_ in page.get_text("words"):
            assert x0 >= 57 and x1 <= page.rect.width - 51, (base.name, page.number + 1, "horizontal overflow")
            assert y0 >= 29 and y1 <= page.rect.height - 28, (base.name, page.number + 1, "vertical overflow")
        for note in page.get_links():
            assert note["kind"] not in (fitz.LINK_LAUNCH, fitz.LINK_GOTOR) and not note.get("file"), (
                base.name, "viewer-dependent file annotation", page.number + 1, note)
            if uri := note.get("uri"):
                parsed_uri = urlsplit(uri)
                assert ((parsed_uri.scheme == "https" and parsed_uri.hostname) or
                        (parsed_uri.scheme == "mailto" and parsed_uri.path)), (base.name, "external URI", uri)
                assert "combinatorics-graph-theory-papers" not in uri.lower(), (base.name, "private URL", uri)
                seen_links.add(uri)
    assert seen_links == set(source_links), (base.name, "Markdown/PDF destination mismatch",
                                             set(source_links) - seen_links, seen_links - set(source_links))
    assert "https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iii-v1.0" in seen_links, (base.name, "official release hyperlink")
    tags = re.findall(r"\\tag\{([^}]+)\}", source)
    assert len(tags) == len(set(tags)) and all(f"({tag})" in text for tag in tags)
    assert all(f"\\tag{{{tag}}}" in tex_source for tag in tags)
    checked = {"pages": len(doc), "parsed_math_displays": len(parsed), "format": "A4", "equation_labels": tags,
               "distinct_link_destinations": len(seen_links), "reader_urls": sorted(seen_links),
               "file_sha256": {p.suffix[1:]: sha(p) for p in (md, tex, pdf)}}
    if manuscript:
        # A long link can create multiple rectangles in a PDF. Count Markdown
        # links for the single semantic occurrence and compare the embedded URI.
        companion_file = re.compile(r"(?:^|/)companion-(?:en|es)\.(?:pdf|md|tex)(?:[?#].*)?$")
        companion_targets = [url for url in source_links if companion_file.search(url)]
        assert len(companion_targets) == 1, (base.name, "expected one companion link", companion_targets)
        absolute = companion_targets[0]
        expected = (r"https://github\.com/jtraverso/lovasz-theta/blob/[0-9a-f]{40}/"
                    rf"preprints/PSD-QUADRATIC-III/05_formalization/companion-{lang}\.pdf")
        assert re.fullmatch(expected, absolute), (base.name, "wrong companion repository, path, or revision", absolute)
        intro = re.search(r"^## 1\. [^\n]*\n(.*?)(?=^## )", source, re.M | re.S)
        assert intro and intro[1].count(absolute) == 1 and absolute in tex_source and absolute in seen_links, (
            base.name, "missing frozen PDF link in the introduction, TeX, or PDF", absolute)
        checked["companion_links"] = {"absolute": absolute}
        caption_names = ("Table", "Figure") if lang == "en" else ("Tabla", "Figura")
        table_caption = (caption_names[0] + " 1. Exact graph classes" if lang == "en"
                         else caption_names[0] + " 1. Clases de grafos")
        checked["table_page"] = next(i+1 for i,s in enumerate(page_text) if table_caption in s)
        graphics = re.findall(r"^!\[[^\]]*\]\((figures/[^)]+\.png)\)", source, re.MULTILINE)
        assert graphics == [f"figures/path-power-{lang}.png", f"figures/two-prisms-{lang}.png"], (base.name, graphics)
        figure_data = {}
        for index, asset in enumerate(graphics, start=1):
            caption = re.search(rf"^\*{caption_names[1]} {index}\. ([^*$]+)", source, re.MULTILINE)
            assert caption, (base.name, "missing caption", index)
            # Match several initial words to avoid a running-text reference.
            start = " ".join(caption[0].strip("*").strip().split()[:5])
            pnum = next(i+1 for i,s in enumerate(page_text) if start in s)
            assert doc[pnum-1].get_xobjects(), (base.name, "graphics object", pnum)
            vector = Path(asset).with_suffix(".pdf")
            assert vector.as_posix() in tex_source
            assert (pdf.parent / vector).is_file() and (pdf.parent / asset).is_file()
            figure_data[f"Figure {index}"] = {"page": pnum, "print_asset": vector.as_posix()}
        checked["figures"] = figure_data
    else:
        tag_prefix = "https://github.com/jtraverso/lovasz-theta/blob/paper-iii-v1.0/preprints/PSD-QUADRATIC-III/"
        package_files = {f"01_manuscript/paper-iii-{lang}.pdf", "04_integrity/axiom-audit-9.txt",
                         "04_integrity/axiom-audit-2.txt", "04_integrity/FROZEN-LEAN-SHA256.txt",
                         "04_integrity/formal-freeze.json", "05_formalization/lean/PaperIII/TriangleScalar.lean",
                         "05_formalization/lean/PaperIII/PrismThreshold.lean", "03_reproducibility/certo/README.md",
                         "03_reproducibility/certo-prisms/README.md"}
        manuscript_and_evidence = {url[len(tag_prefix):] for url in seen_links if url.startswith(tag_prefix)}
        assert package_files <= manuscript_and_evidence, (base.name, "missing tagged links", package_files - manuscript_and_evidence)
        for filename in manuscript_and_evidence:
            target = ROOT / filename
            assert target.resolve().is_relative_to(ROOT) and target.is_file(), (base.name, "missing tagged file", filename)
        checked["tagged_edition_files"] = sorted(manuscript_and_evidence)
    if render_dir:
        contact_sheet(doc, base.name, render_dir)
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O; assertions are part of this validation.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--render-dir", type=Path)
    args = parser.parse_args()
    report = {work: inspect(work, args.render_dir) for work in WORKS}
    target = ROOT / "02_validation" / "document-checks.json"
    target.write_text(json.dumps({"status": "PASS", "documents": report},
                                 indent=2, ensure_ascii=False) + "\n")
    print(target)
