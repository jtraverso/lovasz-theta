#!/usr/bin/env python3
"""Convert both Paper III manuscripts and formal companions to TeX and PDF.

Run plot_path.py and plot_prisms.py before compiling the manuscripts. Use --one to select a document.
The release uses Pandoc and XeLaTeX with the series layout.
"""
import argparse
import hashlib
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
WORKS = ["paper-iii-en", "paper-iii-es", "companion-en", "companion-es"]


def pandoc(args, content):
    return subprocess.check_output(["pandoc", *args], input=content)


def raw_block(value):
    return {"t": "RawBlock", "c": ["latex", value]}


def stable_pdf_id(tex):
    # xdvipdfmx otherwise uses the temporary output path when it creates the ID.
    identifier = hashlib.sha256(tex.encode("utf-8")).hexdigest()[:32]
    trailer = r"\AddToHook{shipout/firstpage}{\special{pdf:trailerid [ <" + identifier + "> <" + identifier + "> ]}}"
    return tex.replace(r"\begin{document}", trailer + "\n" + r"\begin{document}", 1)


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
    if kind == "Math" and node["c"][0]["t"] == "InlineMath":
        node["c"][1] = node["c"][1].replace(r"\displaystyle ", "")
    if kind == "Str" and re.fullmatch("[0-9a-f]{35,}", node["c"]):
        return {"t": "RawInline", "c": ["latex", r"\texttt{" + text_code(node["c"]) + "}"]}
    if kind == "Link":
        url = node["c"][-1][0]
        if url.startswith(("../05_formalization/companion-", "../01_manuscript/paper-iii-")) and url.endswith(".md"):
            node["c"][-1][0] = url.removesuffix(".md") + ".pdf"
    return {k: prepare_inlines(v) for k, v in node.items()}


def write_tex(md, stem):
    lang = stem[-2:]
    source = md.read_text()
    inside_display = False
    for line_number, line in enumerate(source.splitlines(), start=1):
        if line.strip() == "$$":
            inside_display = not inside_display
        elif inside_display and not line.strip():
            raise ValueError(f"{md}:{line_number}: blank line inside display math")
    if inside_display:
        raise ValueError(f"{md}: unclosed display math")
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
            def image_path(node):
                if isinstance(node, dict):
                    if node.get("t") == "Image":
                        return node["c"][-1][0]
                    node = list(node.values())
                if isinstance(node, list):
                    return next((found for value in node if (found := image_path(value))), None)
                return None
            graphic = Path(image_path(block)).with_suffix(".pdf")
            if graphic.parent.as_posix() != "figures" or not (md.parent / graphic).is_file():
                raise ValueError(f"Missing figure: {graphic}")
            caption = latex([data["blocks"][index + 1]]).strip()
            parts.append(raw_block(r"\begin{figure}[H]\centering" + "\n" +
                        r"\includegraphics[width=0.76\linewidth]{" + graphic.as_posix() + r"}\par\medskip" + "\n" +
                        r"\begin{minipage}{0.92\linewidth}\small " + caption + r"\end{minipage}\end{figure}"))
            skip_caption = True
            continue
        if kind == "Table":
            widths = [.17, .395, .435] if stem.startswith("paper-iii-") else [.36, .64]
            for col, width in zip(block["c"][2], widths, strict=True):
                col[1] = {"t": "ColWidth", "c": width}
            tables += 1
            table_size = r"\small\renewcommand{\arraystretch}{1.0}" if stem.startswith("companion-") else ""
            parts.extend([raw_block(r"\par\noindent\begin{minipage}{\linewidth}" + table_size), block,
                          raw_block(r"\end{minipage}\par")])
            continue
        if kind == "OrderedList" and index == len(data["blocks"])-1:
            parts.extend([raw_block(r"\begingroup\small"), block, raw_block(r"\endgroup")])
            continue
        parts.append(block)
    if stem.startswith("paper-iii-") and tables != 1:
        raise ValueError(f"Unexpected table count in {stem}: {tables}")
    preamble = (HERE / "layout" / f"series_{lang}.tex").read_text()
    extra = r"""
\usepackage{unicode-math}
\setmathfont{Latin Modern Math}
\usepackage{enumitem}
\setlist[enumerate]{leftmargin=1.8em,itemsep=0.23em,parsep=0pt}
\newcommand{\passthrough}[1]{#1}
\makeatletter
\def\maxwidth{\ifdim\Gin@nat@width>\linewidth\linewidth\else\Gin@nat@width\fi}
\makeatother
\setlength{\tabcolsep}{4pt}
\setlength{\LTpost}{0.3\baselineskip}
\renewcommand{\arraystretch}{1.08}
\raggedbottom
\widowpenalty=7000 \clubpenalty=7000
"""
    meta = r"\hypersetup{unicode=true,colorlinks=true,allcolors=blue!32!black,pdfauthor={" + AUTHOR + "},pdftitle={" + title + "}}"
    out = preamble + extra + meta + "\n" + r"\begin{document}" + "\n" + latex(parts) + "\n" + r"\end{document}" + "\n"
    md.with_suffix(".tex").write_text(stable_pdf_id(out))


def build(stem):
    folder = ROOT / ("01_manuscript" if stem.startswith("paper-iii-") else "05_formalization")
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
        final_log = (Path(tmp) / (stem + ".log")).read_text(errors="replace")
        warnings = [line for line in final_log.splitlines()
                    if re.search(r"Overfull|Missing character:|(?:LaTeX|Package [^ ]+) Warning:", line)]
        if warnings:
            raise RuntimeError(stem + "\n" + "\n".join(warnings))
        shutil.copyfile(Path(tmp)/(stem+".pdf"), md.with_suffix(".pdf"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--one", choices=WORKS)
    args = parser.parse_args()
    for item in ([args.one] if args.one else WORKS):
        build(item)
