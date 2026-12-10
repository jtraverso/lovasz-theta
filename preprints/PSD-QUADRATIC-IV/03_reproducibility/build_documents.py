#!/usr/bin/env python3
"""Build Paper IV manuscripts and formal companions with Pandoc and XeLaTeX.

Run from any directory. Requires Pandoc, Latin Modern fonts, Poppler, and
a complete XeLaTeX installation or Tectonic. No software is installed by
this script; Tectonic may retrieve files from its standard TeX bundle.
Use --one paper-iv-preprint-1.0-en to build one document.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LAYOUT = ROOT / "03_reproducibility/layout"
RECORDS = ROOT / "02_validation/layout"

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def pandoc(text, target="latex"):
    return subprocess.run([
        "pandoc", "--from=markdown+tex_math_dollars+raw_tex+autolink_bare_uris-smart",
        "--to=" + target, "--no-highlight", "--wrap=none"],
        input=text, text=True, capture_output=True, check=True).stdout

def collect_math(node):
    if isinstance(node, dict):
        if node.get("t") == "Math":
            yield node["c"][1]
        for value in node.values():
            yield from collect_math(value)
    elif isinstance(node, list):
        for value in node:
            yield from collect_math(value)

def break_code(match):
    value = match.group(1)
    if re.fullmatch(r"[0-9a-f]{35,}", value):
        value = r"\allowbreak{}".join(re.findall(".{1,8}", value))
    value = re.sub(r"(?<=[a-z])(?=[A-Z])", r"\\allowbreak{}", value)
    value = value.replace(r"\_", r"\_\allowbreak{}").replace(".", r".\allowbreak{}").replace("/", r"/\allowbreak{}")
    return r"\texttt{" + value + "}"

def build(md):
    original = md.read_text()
    title, body = original.split("\n", 1)
    assert title.startswith("# ")
    language = "es" if md.stem.endswith("-es") else "en"
    metadata = ""
    if md.parent.name == "01_manuscript":
        abstract = "## Resumen" if language == "es" else "## Abstract"
        metadata, rest = body.split(abstract, 1)
        body = abstract + rest
    latex_md = re.sub(r"(figures/[^)\s]+)\.svg", r"\1.pdf", body)
    # Preserve relative prefixes, including ../05_formalization/.
    latex_md = re.sub(r"(companion-(?:en|es))\.md", r"\1.pdf", latex_md)
    content = pandoc(latex_md)
    if md.parent.name == "05_formalization":
        # Keep brief introductory sentences with their following display.
        content = re.sub(r"(?m)^([A-Za-zÁÉÍÓÚÜÑáéíóúüñ][^\n]{0,219}\n\n)(?=\\\[)",
                         lambda m: "\\Needspace{6\\baselineskip}\n" + m.group(1), content)
    content = re.sub(r"\\texttt\{([^{}]*)\}", break_code, content)
    content = re.sub(r"\\textbf\{([0-9a-f]{35,})\}", lambda m: r"\texttt{" + r"\allowbreak{}".join(re.findall(".{1,8}", m.group(1))) + "}", content)
    content = re.sub(r"\\begin\{figure\}(?:\[[^]]*\])?\s*\\centering\s*(.*?)\\caption\{[^\n]*\}\s*\\end\{figure\}", lambda m: "\\begin{center}\n" + m.group(1).strip() + "\n\\end{center}", content, flags=re.S)
    content = re.sub(r"\\includegraphics(?:\[[^]]*\])?", r"\\includegraphics[width=0.96\\linewidth,keepaspectratio]", content)
    content = re.sub(
        r"(\\begin\{center\}\s*\\includegraphics[^\n]*\n\\end\{center\}\s*\n\\textbf\{(?:Figure|Figura) \d+\.\}[^\n]*)",
        lambda m: "\\noindent\\begin{minipage}{\\linewidth}\n" + m.group(1) + "\n\\end{minipage}\n\\par", content)
    content = re.sub(r"(?m)^(\\textbf\{(?:Table|Tabla) [12]\.)", r"\\Needspace{10\\baselineskip}\n\1", content)
    preamble = (LAYOUT / ("series_" + language + ".tex")).read_text()
    if language == "es":
        preamble = preamble.replace(r"\usepackage[spanish,es-noshorthands,es-tabla]{babel}", r"\usepackage[spanish,provide=*]{babel}")
    preamble += r"""
\usepackage{unicode-math}
\setmathfont{latinmodern-math.otf}
\AtBeginDocument{\let\setminus\smallsetminus}
\usepackage{enumitem}
\usepackage{needspace}
\setlist[enumerate]{leftmargin=1.8em,itemsep=0.23em,parsep=0pt}
\newcommand{\passthrough}[1]{#1}
\setlength{\tabcolsep}{4pt}
\setlength{\LTpost}{0.3\baselineskip}
\renewcommand{\arraystretch}{1.08}
\raggedbottom
\widowpenalty=7000 \clubpenalty=7000
\hypersetup{unicode=true,colorlinks=true,allcolors=blue!32!black,pdfauthor={Juan Pablo Traverso Gianini}}
"""
    if md.parent.name == "05_formalization":
        preamble += "\n\\setlength{\\parskip}{4pt plus 1pt}\n"
    tex = preamble + "\n\\begin{document}\n\\begin{center}\n{\\LARGE\\bfseries " + pandoc(title[2:]).strip() + "\\par}\n\\vspace{2mm}\n" + pandoc(metadata.strip()).strip() + "\n\\end{center}\n\n" + content + "\n\\end{document}\n"
    identifier = hashlib.sha256(tex.encode()).hexdigest()[:32]
    tex = tex.replace(r"\begin{document}", r"\AddToHook{shipout/firstpage}{\special{pdf:trailerid [ <" + identifier + "> <" + identifier + "> ]}}\n" + r"\begin{document}", 1)
    path = md.with_suffix(".tex")
    path.write_text(tex)
    env = dict(os.environ)
    env["SOURCE_DATE_EPOCH"] = "1796871600"
    env["FORCE_SOURCE_DATE"] = "1"
    has_xelatex = shutil.which("xelatex") and shutil.which("kpsewhich") and subprocess.run(["kpsewhich", "xelatex.fmt"], capture_output=True).returncode == 0
    if has_xelatex:
        command = ["xelatex", "-interaction=nonstopmode", "-halt-on-error", "-file-line-error", path.name]
        passes = 2
    elif shutil.which("tectonic"):
        command = ["tectonic", "--keep-logs", "--keep-intermediates", path.name]
        passes = 1
    else:
        raise SystemExit("A complete XeLaTeX installation or Tectonic is required.")
    output = []
    for run in range(passes):
        process = subprocess.run(command, cwd=md.parent, env=env, capture_output=True, text=True, timeout=1800)
        output.append("Invocation " + str(run + 1) + "; exit " + str(process.returncode) + "\n" + process.stdout + process.stderr)
        if process.returncode:
            RECORDS.mkdir(parents=True, exist_ok=True)
            (RECORDS / (md.stem + "-build.log")).write_text("\n".join(output))
            print(process.stdout[-7000:])
            raise SystemExit(process.returncode)
    RECORDS.mkdir(parents=True, exist_ok=True)
    (RECORDS / (md.stem + "-build.log")).write_text("\n".join(output))
    log = md.with_suffix(".log").read_text()
    (RECORDS / (md.stem + ".log")).write_text(log)
    issues = [line for line in log.splitlines() if re.search(r"Overfull|Undefined control|undefined references|Missing character", line)]
    tags = re.findall(r"\\tag\{([^}]+)\}", original)
    assert len(tags) == len(set(tags)), "Duplicate equation tags"
    assert tags == re.findall(r"\\tag\{([^}]+)\}", tex), "Equation tags changed"
    expressions = list(collect_math(json.loads(pandoc(original, "json"))))
    normalize = lambda s: re.sub(r"\s+", "", s)
    normalized_tex = normalize(tex)
    missing_math = [m for m in expressions if normalize(m) not in normalized_tex]
    assert not missing_math, "A mathematical expression was not preserved: " + repr(missing_math[:2])
    pdf = md.with_suffix(".pdf")
    info = subprocess.run(["pdfinfo", str(pdf)], capture_output=True, text=True, check=True).stdout
    (RECORDS / (md.stem + "-pdfinfo.txt")).write_text(info)
    result = {
        "status": "PASS" if not issues else "LAYOUT_REVIEW_REQUIRED",
        "document": str(md.relative_to(ROOT)), "language": language,
        "source_sha256": sha(md), "tex_sha256": sha(path), "pdf_sha256": sha(pdf),
        "equation_tags": tags, "math_expressions_preserved": len(expressions),
        "pdf_pages": int(re.search(r"Pages:\s+(\d+)", info).group(1)),
        "engine": subprocess.run([command[0], "--version"], capture_output=True, text=True, check=True).stdout.splitlines()[0],
        "pandoc": subprocess.run(["pandoc", "--version"], capture_output=True, text=True, check=True).stdout.splitlines()[0],
        "tex_issues": issues, "visual_review": "PENDING",
        "companion_pdf_links": re.findall(r"\\href\{([^{}]*companion-(?:en|es)\.pdf)\}", tex)
    }
    (RECORDS / (md.stem + "-receipt.json")).write_text(json.dumps(result, indent=2) + "\n")
    for extension in (".aux", ".out", ".log"):
        md.with_suffix(extension).unlink(missing_ok=True)
    print(json.dumps({k: result[k] for k in ("document", "status", "pdf_pages", "math_expressions_preserved", "tex_issues")}))

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--one")
    args = parser.parse_args()
    candidates = list((ROOT / "01_manuscript").glob("paper-iv-preprint-1.0-*.md")) + list((ROOT / "05_formalization").glob("companion-*.md"))
    for md in sorted(candidates):
        if not args.one or md.stem == args.one:
            build(md)

if __name__ == "__main__":
    main()
