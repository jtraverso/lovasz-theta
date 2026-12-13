#!/usr/bin/env python3
"""Build the bilingual formal companion with the Paper II series templates."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from build_manuscripts import AUTHOR, HERE, ROOT, pandoc, prepare_inlines, stable_pdf_id


def prepare_pdf_links(node):
    if isinstance(node, list):
        return [prepare_pdf_links(child) for child in node]
    if isinstance(node, dict):
        if node.get("t") == "Link":
            url = node["c"][-1][0]
            if url.startswith("../01_manuscript/") and url.endswith(".md"):
                node["c"][-1][0] = url.removesuffix(".md") + ".pdf"
        return {key: prepare_pdf_links(value) for key, value in node.items()}
    return node


def build(lang):
    folder = ROOT / "05_formalization"
    md = folder / f"companion-{lang}.md"
    raw = pandoc(["-f", "markdown+tex_math_dollars", "-t", "json"], md.read_bytes())
    doc = prepare_pdf_links(prepare_inlines(json.loads(raw)))
    blocks = doc["blocks"]

    def to_tex(parts):
        data = json.dumps({**doc, "blocks": parts}).encode()
        return pandoc(["-f", "json", "-t", "latex", "--no-highlight", "--wrap=none"], data).decode()

    title = to_tex([{"t": "Plain", "c": blocks[0]["c"][2]}]).strip()
    front_end = next(index for index, b in enumerate(blocks[1:], start=1) if b["t"] == "Header")
    front = to_tex(blocks[1:front_end]).strip()
    body = blocks[front_end:]
    for block in body:
        if block["t"] == "Header":
            block["c"][0] -= 1

    tex = (HERE / "layout" / f"series_{lang}.tex").read_text()
    tex += r"""
\usepackage{unicode-math}
\setmathfont{Latin Modern Math}
\raggedbottom
\widowpenalty=7000 \clubpenalty=7000
"""
    pdf_title = "Paper II - Formal companion" if lang == "en" else "Paper II - Companion de formalización"
    tex += (r"\hypersetup{colorlinks=true,allcolors=blue!32!black,pdfauthor={" + AUTHOR
            + r"},pdftitle={" + pdf_title + "}}\n")
    tex += (r"\begin{document}\begin{center}{\LARGE\bfseries " + title
            + r"\par}\medskip " + front + r"\end{center}" + "\n")
    tex += to_tex(body) + r"\end{document}" + "\n"
    md.with_suffix(".tex").write_text(stable_pdf_id(tex))

    env = dict(os.environ, SOURCE_DATE_EPOCH="1796688000", FORCE_SOURCE_DATE="1", TZ="UTC")
    with tempfile.TemporaryDirectory() as out:
        cmd = ["xelatex", "-halt-on-error", "-interaction=nonstopmode", f"-output-directory={out}",
               md.with_suffix(".tex").name]
        for _ in range(2):
            p = subprocess.run(cmd, cwd=folder, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if p.returncode:
                raise RuntimeError(p.stdout.decode(errors="replace")[-6000:])
        log = (Path(out) / md.with_suffix(".log").name).read_text()
        warnings = [s for s in log.splitlines() if "Overfull" in s or "Missing character:" in s]
        if warnings:
            raise RuntimeError(md.name + "\n" + "\n".join(warnings))
        shutil.copyfile(Path(out) / md.with_suffix(".pdf").name, md.with_suffix(".pdf"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--one", choices=("en", "es"), help="build just one language")
    args = parser.parse_args()
    for language in ([args.one] if args.one else ("en", "es")):
        build(language)
