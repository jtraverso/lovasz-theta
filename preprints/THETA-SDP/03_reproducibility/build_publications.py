#!/usr/bin/env python3
"""Rebuild the four publication documents from Markdown with Pandoc and XeLaTeX.

Run this script from any directory. Use --one paper-i-en, paper-i-es,
companion-en, or companion-es to build a single work. The standalone TeX files
contain their language-specific series preamble and can also be compiled twice
by XeLaTeX in their own directory. The manuscripts need figures/star-box.pdf.
"""
import argparse
import os
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
AUTHOR = "Juan Pablo Traverso Gianini"
REMOTE = "https://github.com/jtraverso/lovasz-theta/blob/preprint/paper-i-1.0.1/preprints/THETA-SDP/"
WORKS = [f"{name}-{lang}" for name in ("paper-i", "companion") for lang in ("en", "es")]


def pandoc(args, content):
    return subprocess.check_output(["pandoc", *args], input=content)


def raw_block(value):
    return {"t": "RawBlock", "c": ["latex", value]}


def text_code(value):
    escapes = {
        "_": r"\_", "#": r"\#", "%": r"\%", "&": r"\&", "{": r"\{",
        "}": r"\}", "^": r"\textasciicircum{}", "~": r"\textasciitilde{}",
        "\\": r"\textbackslash{}", "$": r"\$", "⊕": r"\ensuremath{\oplus}",
    }
    if re.fullmatch(r"[0-9a-f]{35,}", value):
        return r"\allowbreak{}".join(re.findall(".{1,8}", value))
    pieces = []
    for index, character in enumerate(value):
        if index and character.isupper() and value[index-1].islower():
            pieces.append(r"\allowbreak{}")
        pieces.append(escapes.get(character, character))
        if character in "_./":
            pieces.append(r"\allowbreak{}")
    return "".join(pieces)


def prepare_inlines(node):
    if isinstance(node, list):
        return [prepare_inlines(v) for v in node]
    if not isinstance(node, dict):
        return node
    kind = node.get("t")
    if kind == "Code":
        value = text_code(node["c"][1])
        return {"t": "RawInline", "c": ["latex", r"\texttt{" + value + "}"]}
    if kind == "Str" and re.fullmatch("[0-9a-f]{35,}", node["c"]):
        return {"t": "RawInline", "c": ["latex", r"\texttt{" + text_code(node["c"]) + "}"]}
    if kind == "Link":
        url = node["c"][-1][0]
        if url.startswith("../05_formalization/companion-") and url.endswith(".md"):
            node["c"][-1][0] = REMOTE + url.removeprefix("../").removesuffix(".md") + ".pdf"
    return {k: prepare_inlines(v) for k, v in node.items()}


def write_tex(md, stem):
    lang = stem[-2:]
    companion = stem.startswith("companion-")
    source = md.read_text()
    title = source.splitlines()[0].removeprefix("# ").replace("*", "")
    data = json.loads(pandoc(["-f", "markdown+tex_math_dollars+autolink_bare_uris", "-t", "json"], source.encode()))
    data = prepare_inlines(data)

    def latex(blocks):
        payload = json.dumps({**data, "blocks": blocks}).encode()
        return pandoc(["-f","json","-t","latex","--no-highlight","--wrap=none","--top-level-division=section"], payload).decode()

    parts = []
    tables = 0
    skip_caption = False
    front = True
    for index, block in enumerate(data["blocks"]):
        kind = block["t"]
        if index == 0:
            heading = latex([{"t": "Plain", "c": block["c"][-1]}]).strip()
            parts.append(raw_block(r"\begin{center}{\LARGE\bfseries " + heading + r"\par}\vspace{2mm}"))
            continue
        if kind == "Header":
            if front:
                parts.append(raw_block(r"\end{center}"))
                front = False
            if (block["c"][0] == 2 and index + 1 < len(data["blocks"])
                    and data["blocks"][index + 1]["t"] == "Header"):
                parts.append(raw_block(r"\Needspace{13\baselineskip}"))
            block["c"][0] -= 1
        if skip_caption:
            skip_caption = False
            continue
        if kind == "Figure" or (kind == "Para" and block["c"] and block["c"][0]["t"] == "Image"):
            caption = latex([data["blocks"][index + 1]]).strip()
            parts.append(raw_block(r"\begin{figure}[htbp]\centering" + "\n" +
                        r"\includegraphics[width=0.85\linewidth]{figures/star-box.pdf}\par\medskip" + "\n" +
                        r"\begin{minipage}{0.92\linewidth}\small " + caption + r"\end{minipage}\end{figure}"))
            skip_caption = True
            continue
        if kind == "Table":
            widths = [.33, .57, .10] if companion else [
                [.25, .20, .31, .24], [.16, .16, .24, .25, .19], [.14, .20, .33, .33]
            ][tables]
            for col, width in zip(block["c"][2], widths, strict=True):
                col[1] = {"t":"ColWidth","c":width}
            tables += 1
            if not companion:
                caption = latex([data["blocks"][index+1]]).strip()
                parts.extend([raw_block(r"\par\noindent\begin{minipage}{\linewidth}"),
                              block,
                              raw_block(r"\small " + caption + r"\par\end{minipage}\par")])
                skip_caption = True
                continue
        if kind == "OrderedList" and index == len(data["blocks"])-1:
            parts.extend([raw_block(r"\begingroup\small"), block, raw_block(r"\endgroup")])
            continue
        parts.append(block)
    if tables != (1 if companion else 3):
        raise ValueError(f"Unexpected table count in {stem}: {tables}")
    preamble = (HERE / "layout" / f"series_{lang}.tex").read_text()
    extra = r"""
\usepackage{unicode-math}
\setmathfont{Latin Modern Math}
\usepackage{enumitem}
\setlist[enumerate]{leftmargin=1.8em,itemsep=0.23em,parsep=0pt}
\newcommand{\passthrough}[1]{#1}
\setlength{\tabcolsep}{4pt}
\setlength{\LTpost}{0.3\baselineskip}
\renewcommand{\arraystretch}{1.08}
\raggedbottom
\widowpenalty=7000 \clubpenalty=7000
"""
    meta = r"\hypersetup{unicode=true,colorlinks=true,allcolors=blue!32!black,pdfauthor={" + AUTHOR + "},pdftitle={" + title + "}}"
    out = preamble + extra + meta + "\n" + r"\begin{document}" + "\n" + latex(parts) + "\n" + r"\end{document}" + "\n"
    md.with_suffix(".tex").write_text(out)


def build(stem):
    folder = ROOT / ("05_formalization" if stem.startswith("companion-") else "01_manuscript")
    md = folder / (stem + ".md")
    write_tex(md, stem)
    # Freeze the edition date in PDF metadata and in XeTeX's date primitives.
    env = os.environ.copy()
    env.update({"SOURCE_DATE_EPOCH": "1796688000", "FORCE_SOURCE_DATE": "1", "TZ": "UTC"})
    with tempfile.TemporaryDirectory() as tmp:
        args = ["xelatex","-halt-on-error","-interaction=nonstopmode",f"-output-directory={tmp}",stem+".tex"]
        for _ in range(2):
            result = subprocess.run(args, cwd=folder, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            log = result.stdout.decode(errors="replace")
            if result.returncode:
                raise RuntimeError(log[-8000:])
        warnings = [line for line in log.splitlines() if "Overfull" in line or "Missing character" in line]
        for line in warnings:
            print(stem, line)
        shutil.copyfile(Path(tmp)/(stem+".pdf"), md.with_suffix(".pdf"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--one", choices=WORKS)
    args = parser.parse_args()
    for item in ([args.one] if args.one else WORKS):
        build(item)
