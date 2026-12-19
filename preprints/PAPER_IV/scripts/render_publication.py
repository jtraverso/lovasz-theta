#!/usr/bin/env python3
"""Build Paper IV manuscripts and formal companions with Pandoc and XeLaTeX.

Run from any directory. Requires Pandoc, Latin Modern fonts, Poppler, and
a complete XeLaTeX installation or Tectonic. No software is installed by
this script; Tectonic may retrieve files from its standard TeX bundle.
Use --language en or --kind manuscript to select a subset.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from urllib.parse import urljoin

ROOT = Path(__file__).resolve().parent.parent
MANUSCRIPTS = ROOT / "01_manuscript"
FORMAL = ROOT / "05_formalization"
TMP = ROOT / "tmp/pdfs"
LAYOUT = ROOT / "02_validation/layout"
RECORDS = LAYOUT / "receipts"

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
    # A trailing discretionary break can strand following sentence punctuation
    # on a line of its own (for example, after the namespace `UnifiedPSD.`).
    value = value.removesuffix(r"\allowbreak{}")
    return r"\texttt{" + value + "}"

def build(md):
    original = md.read_text()
    if "{{" in original or "Private author review" in original or "Revisión privada del autor" in original:
        raise SystemExit("Unresolved review metadata in " + str(md))
    if md.name.startswith("paper-iv-") and "](companion-" in original:
        raise SystemExit("An absolute frozen companion URL is required.")
    title, body = original.split("\n", 1)
    assert title.startswith("# ")
    language = "es" if md.stem.endswith("-es") else "en"
    metadata = ""
    if md.name.startswith("paper-iv-"):
        abstract = "## Resumen" if language == "es" else "## Abstract"
        metadata, rest = body.split(abstract, 1)
        body = abstract + rest
    latex_md = re.sub(r"(figures/[^)\s]+)\.svg", r"\1.pdf", body)
    if md.parent == FORMAL:
        cfg = json.loads((ROOT / 'release-links.json').read_text())
        commit = cfg.get('freeze_commit') or ''
        if not re.fullmatch(r'[0-9a-f]{40}', commit):
            raise SystemExit('A public immutable source commit is required for companion PDF links.')
        base_url = f'https://github.com/{cfg["github_repository"]}/blob/{commit}/{cfg["repo_preprint_path"]}/05_formalization/'
        latex_md = re.sub(r'\]\((?![a-zA-Z][a-zA-Z0-9+.-]*:|#)([^)]+)\)', lambda m: '](' + urljoin(base_url, m[1]) + ')', latex_md)
    content = pandoc(latex_md)
    # Keep short introductions with the displayed expression that follows.
    # Only spacing commands are inserted; mathematical tokens are untouched.
    content = re.sub(
        r'(?m)^([^\\\n][^\n]{0,179})\n\n(?=\\\[)',
        lambda m: r'\Needspace{5\baselineskip}' + '\n' + m.group(1) + '\n\n',
        content)
    content = re.sub(r"\\texttt\{([^{}]*)\}", break_code, content)
    content = re.sub(r"\\textbf\{([0-9a-f]{35,})\}", lambda m: r"\texttt{" + r"\allowbreak{}".join(re.findall(".{1,8}", m.group(1))) + "}", content)
    content = re.sub(r"\\begin\{figure\}(?:\[[^]]*\])?\s*\\centering\s*(.*?)\\caption\{[^\n]*\}\s*\\end\{figure\}", lambda m: "\\begin{center}\n" + m.group(1).strip() + "\n\\end{center}", content, flags=re.S)
    content = re.sub(r"\\includegraphics(?:\[[^]]*\])?", r"\\includegraphics[width=0.96\\linewidth,keepaspectratio]", content)
    content = re.sub(
        r"(\\begin\{center\}\s*\\includegraphics[^\n]*\n\\end\{center\}\s*\n\\textbf\{(?:Figure|Figura) \d+\.\}[^\n]*)",
        lambda m: "\\noindent\\begin{minipage}{\\linewidth}\n" + m.group(1) + "\n\\end{minipage}\n\\par", content)
    content = re.sub(r"(?m)^(\\textbf\{(?:Table|Tabla) [12]\.)", r"\\Needspace{18\\baselineskip}\n\1", content)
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
        preamble += "\n\\setlength{\\parskip}{4pt plus 1pt}\n\\widowpenalty=10000 \\clubpenalty=10000\n"
    tex = preamble + "\n\\begin{document}\n\\begin{center}\n{\\LARGE\\bfseries " + pandoc(title[2:]).strip() + "\\par}\n\\vspace{2mm}\n" + pandoc(metadata.strip()).strip() + "\n\\end{center}\n\n" + content + "\n\\end{document}\n"
    identifier = hashlib.sha256(tex.encode()).hexdigest()[:32]
    tex = tex.replace(r"\begin{document}", r"\AddToHook{shipout/firstpage}{\special{pdf:trailerid [ <" + identifier + "> <" + identifier + "> ]}}\n" + r"\begin{document}", 1)
    work = TMP / md.stem
    work.mkdir(parents=True, exist_ok=True)
    figures = work / "figures"
    if not figures.exists():
        figures.symlink_to(MANUSCRIPTS / "figures", target_is_directory=True)
    path = work / (md.stem + ".tex")
    path.write_text(tex)
    env = dict(os.environ)
    env["SOURCE_DATE_EPOCH"] = "1797033600"
    texmf = TMP / "texmf-var"
    env.update(TEXMF="{"+str(texmf)+",/usr/share/texlive/texmf-dist,/usr/share/texmf}", TEXMFVAR=str(texmf), TEXMFCONFIG=str(TMP/"texmf-config"), TEXMFCACHE=str(texmf), TEXFORMATS=str(texmf)+"//:")
    env["FORCE_SOURCE_DATE"] = "1"
    has_xelatex = shutil.which("xelatex") and shutil.which("kpsewhich") and subprocess.run(["kpsewhich", "xelatex.fmt"], capture_output=True, env=env).returncode == 0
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
        process = subprocess.run(command, cwd=work, env=env, capture_output=True, text=True, timeout=1800)
        output.append("Invocation " + str(run + 1) + "; exit " + str(process.returncode) + "\n" + process.stdout + process.stderr)
        if process.returncode:
            RECORDS.mkdir(parents=True, exist_ok=True)
            (RECORDS / (md.stem + "-build.log")).write_text("\n".join(output))
            print(process.stdout[-7000:])
            raise SystemExit(process.returncode)
    RECORDS.mkdir(parents=True, exist_ok=True)
    (RECORDS / (md.stem + "-build.log")).write_text("\n".join(output))
    log = path.with_suffix(".log").read_text()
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
    pdf = work / (md.stem + ".pdf")
    info = subprocess.run(["pdfinfo", str(pdf)], capture_output=True, text=True, check=True).stdout
    (RECORDS / (md.stem + "-pdfinfo.txt")).write_text(info)
    result = {
        "status": "PASS" if not issues else "LAYOUT_REVIEW_REQUIRED",
        "document": md.relative_to(ROOT).as_posix(), "language": language,
        "source": md.relative_to(ROOT).as_posix(),
        "pdf": (md.parent / pdf.name).relative_to(ROOT).as_posix(),
        "source_sha256": sha(md), "tex_sha256": sha(path), "pdf_sha256": sha(pdf),
        "pdf_bytes": pdf.stat().st_size,
        "equation_tags": tags, "math_expressions_preserved": len(expressions),
        "pdf_pages": int(re.search(r"Pages:\s+(\d+)", info).group(1)),
        "pages": int(re.search(r"Pages:\s+(\d+)", info).group(1)),
        "engine": subprocess.run([command[0], "--version"], capture_output=True, text=True, check=True).stdout.splitlines()[0],
        "pandoc": subprocess.run(["pandoc", "--version"], capture_output=True, text=True, check=True).stdout.splitlines()[0],
        "tex_issues": issues,
        "missing_glyphs": [line for line in issues if "Missing character" in line],
        "visual_review": "PENDING"
    }
    (RECORDS / (md.stem + "-receipt.json")).write_text(json.dumps(result, indent=2) + "\n")
    for extension in (".aux", ".out", ".log"):
        path.with_suffix(extension).unlink(missing_ok=True)
    print(json.dumps({k: result[k] for k in ("document", "status", "pdf_pages", "math_expressions_preserved", "tex_issues")}))

    shutil.copy2(pdf, md.parent / pdf.name)
    shutil.copy2(path, md.parent / path.name)
    return result

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--language',choices=['en','es'])
    parser.add_argument('--kind',choices=['manuscript','companion','all'],default='all')
    args=parser.parse_args()
    results=[]
    documents=[]
    for lang in ([args.language] if args.language else ['en','es']):
        if args.kind in ['manuscript','all']:
            documents.append(MANUSCRIPTS / f'paper-iv-preprint-1.0.2-{lang}.md')
        if args.kind in ['companion','all']:
            documents.append(FORMAL / f'companion-{lang}.md')
    for md in documents:
        results.append(build(md))
    # A partial run keeps the previous receipt rows of documents it did not rebuild,
    # provided their Markdown and PDF bytes are unchanged (1.0.2 keeps the 1.0.1 companions).
    built = {row['document'] for row in results}
    previous_path = ROOT/'02_validation/PDF-RENDER-RECEIPT.json'
    if previous_path.is_file():
        for row in json.loads(previous_path.read_text())['outputs']:
            if row['document'] not in built and (ROOT/row['document']).is_file() and (ROOT/row['pdf']).is_file() \
                    and sha(ROOT/row['document']) == row['source_sha256'] and sha(ROOT/row['pdf']) == row['pdf_sha256']:
                results.append(row)
    order = [p.relative_to(ROOT).as_posix() for lang in ['en', 'es'] for p in [MANUSCRIPTS / f'paper-iv-preprint-1.0.2-{lang}.md', FORMAL / f'companion-{lang}.md']]
    results.sort(key=lambda row: order.index(row['document']) if row['document'] in order else len(order))
    inputs = [Path(__file__)] + sorted(LAYOUT.glob('*.tex')) + sorted((MANUSCRIPTS/'figures').glob('*'))
    receipt={'status':'PASS' if all(x['status']=='PASS' for x in results) else 'LAYOUT_REVIEW_REQUIRED', 'edition':'1.0.2','publication_status':'PREPARED_UNPUBLISHED_AWAITING_AUTHOR_MERGE','outputs':results,
        'layout_sources':{p.relative_to(ROOT).as_posix():sha(p) for p in inputs if p.is_file()}}
    (ROOT/'02_validation/PDF-RENDER-RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n')

if __name__=='__main__':main()
