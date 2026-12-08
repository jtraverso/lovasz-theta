#!/usr/bin/env python3
"""Build the author-review note using the published bilingual series preambles."""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "01_manuscript"
REPRO = ROOT / "03_reproducibility"
for lang in ("en", "es"):
    stem = f"theta-sdp-note-{lang}"
    md = (SRC / f"{stem}.md").read_text(encoding="utf-8")
    title = md.splitlines()[0].removeprefix("# ")
    # The body starts at the abstract, as in the published preprint render.
    start = md.index("\n## ")
    body = md[start:].lstrip()
    # Render declaration names as verbatim text; no Markdown math changes.
    body = re.sub(r"(?<![A-Za-z0-9_])([A-Za-z][A-Za-z0-9]*(?:_[A-Za-z0-9]+)+)(?![A-Za-z0-9_])",
                  lambda m: "\x60" + m.group(0) + "\x60" if m.group(0) in {
                      "entry_mem_Icc","feasible_isCompact","exists_matrixOpt_maximizer",
                      "psd_diagonal_add_of_entry_bound","support_positive_objective",
                      "exists_weighted_edge_support","matrixOpt_le_of_dual_certificate",
                      "exists_matrix_dual_certificate","matrixOpt_isLeast_dual",
                      "matrixOpt_allOnes","exists_dual_certificate",
                      "robust_diagonal_psd_iff","edge_box_psd_iff"
                  } else m.group(0), body)
    latex = subprocess.run(
        ["pandoc", "-f", "markdown+tex_math_dollars+raw_tex+pipe_tables", "-t", "latex",
         "--wrap=none"], input=body, text=True, capture_output=True, check=True).stdout
    preamble = (REPRO / f"series_{lang}.tex").read_text(encoding="utf-8")
    affiliation = "Independent researcher, Santiago, Chile" if lang == "en" else "Investigador independiente, Santiago, Chile"
    edition = ("Research note --- Author-review draft 0.1 --- December 8, 2026" if lang == "en"
               else "Nota de investigación --- Borrador 0.1 para revisión del autor --- 8 de diciembre de 2026")
    repository = "Repository" if lang == "en" else "Repositorio"
    header = (
        "\\hypersetup{pdfauthor={Juan Pablo Traverso Gianini},pdftitle={" + title +
        "},pdflang={" + ("en-US" if lang == "en" else "es-CL") +
        "},colorlinks=true,linkcolor=blue,urlcolor=blue,citecolor=blue}\n"
        "\\title{" + title + "}\\author{Juan Pablo Traverso Gianini\\\\\\small " + affiliation +
        "\\\\\\small \\href{mailto:jtraverso@gmail.com}{jtraverso@gmail.com}"
        "\\\\\\small \\href{https://orcid.org/0009-0003-6068-4096}{ORCID: 0009-0003-6068-4096}}"
        "\\date{}\\begin{document}\\raggedbottom\\maketitle\n"
        "\\begin{center}\\textbf{" + edition + "}\\\\"
        + repository + ": \\url{https://github.com/jtraverso/lovasz-theta}\\end{center}\n"
    )
    out = SRC / f"{stem}.tex"
    out.write_text(preamble + "\n" + header + latex + "\n\\end{document}\n", encoding="utf-8")
    for _ in range(2):
        subprocess.run(["xelatex", "-halt-on-error", "-interaction=nonstopmode", out.name],
                       cwd=SRC, check=True)
    # Keep the authored source and PDF, not transient compilation state.
    for ext in (".aux", ".log", ".out", ".toc"):
        (SRC / (stem + ext)).unlink(missing_ok=True)
