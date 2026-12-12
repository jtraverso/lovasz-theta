"""Update the bilingual private edition after the complete strict gate passes."""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from final_gate_state import require_fresh_final_gate

ROOT = Path(__file__).resolve().parent.parent
AUDIT = ROOT / "audit"
receipt = require_fresh_final_gate()
assert receipt["status"] == "PASS"
assert receipt["final_audit_source_sha256"] == hashlib.sha256(
    (ROOT / "lean/PaperIVFinalAudit.lean").read_bytes()).hexdigest()
assert receipt["final_audit_log_sha256"] == hashlib.sha256(
    (ROOT / "logs/PaperIVFinalAudit-strict-direct.log").read_bytes()).hexdigest()
subprocess.run([sys.executable, str(AUDIT / "prepare_regularized_manuscripts.py")], check=True)
correction_path = ROOT / "regularization/MANUSCRIPT-CORRECTIONS.json"
corrections = json.loads(correction_path.read_text())
companion_dir = ROOT / "regularization/05_formalization"
(companion_dir / "source").mkdir(parents=True, exist_ok=True)

for language in ["en", "es"]:
    path = ROOT / f"regularization/01_manuscript/paper-iv-formal-closure-{language}.md"
    text = path.read_text()
    section = (AUDIT / f"regularization-section6-{language}.md").read_text().strip()
    text, replacements = re.subn(r"(?ms)^## 6\. .*?\n(?=## 7\.)", lambda _: section + "\n\n", text)
    assert replacements == 1
    if language == "en":
        old_abstract = "A Lean companion certifies finite composition constructions and selected scalar and coordinate calculations."
        new_abstract = "A Lean companion verifies the proved results, including the graph locality theorems and the exact optimizer with a polynomial bound on binary running time."
        text = text.replace("an inequality is a guaranteed lower bound.",
            "lower and upper bounds are labeled explicitly.")
        text = text.replace("Private formalization closure candidate · December 11, 2026",
            "Formalization closure edition · December 11, 2026")
        heading = "# Paper IV — verified formal companion"
        introduction = (
            "The final strict gate is **PASS**. It covers the proved statements of the bilingual "
            "closure edition, including the auxiliary structural assertions in Section 7. "
            "The conjecture and explicitly open research questions retain their stated status. "
            "This edition corrects the nonnegative-orthant wording in Lemma 2.5 and aligns "
            "Appendix D.1 with the verified flow-and-cut proof. The immutable public baseline "
            "remains archived in the audit directory."
        )
        evidence = f"""## Exact evidence

The final audit checks **{receipt['unique_endpoints']} distinct named endpoints** in a dependency closure of **{receipt['local_modules']} local Lean modules**. The original **200** retain their historical identity; **{receipt['additional_unique_endpoints']}** further endpoints are recorded separately. These are named interfaces, not a count of independent mathematical theorems. The endpoint inventory identifies each declaration's kernel kind and exact type.

Every local module has a successful strict compiler receipt, an unchanged source hash, an unchanged compiled-object hash, and matching hashes of its direct local dependencies. The final audit permits only `propext`, `Classical.choice`, and `Quot.sound`. The comment-aware source scan rejects `sorry`, `admit`, and added `axiom` declarations.

- [Final receipt](../../audit/FINAL-FREEZE-RECEIPT.json)
- [Exact kernel types and transitive axioms](../../audit/FINAL-ENDPOINTS.json)
- [Complete source and dependency provenance](../../audit/FINAL-SOURCE-PROVENANCE.json)
- [Detailed manuscript-to-statement map](../../audit/FINAL-MANUSCRIPT-COVERAGE-20261211.md)
- [Reproduction guide](source/README.md)

## Computational interpretation

`BinaryGraphOptimizer.run` acts on a finite binary word encoding the graph adjacency matrix and its signed rational edge weights. When every block is a book or triangle-free, `run_correct` identifies the returned optimum, rational squares, and feasible block assignment. The `checked` front end recognizes that class before returning a success tag. The real supported correlation matrix is an existential witness in the conclusion. The program does not construct that real realizing matrix.

`run_computes` supplies a concrete polynomial binary-machine implementation, and `run_tm2` transports that implementation to Mathlib's `Turing.TM2ComputableInPolyTime` class. The preprocessing, book routine, exact weighted matching, allocation, and reconstruction are all instantiated. The theorem has no local optimizer, separation oracle, schedule, numerical height bound, or real matrix as input.

For the block class of Corollary 5.3, at $r=2$ and for a rational supported correlation matrix, the effective compact-law construction computes rational coefficient tables. Its input consists of rational matrix entries, not an arbitrary vector of squared entries. Its computability is formalized; no polynomial extraction bound is asserted for that separate construction.
"""
    else:
        old_abstract = "Un companion en Lean certifica construcciones finitas de composición y determinados cálculos escalares y de coordenadas."
        new_abstract = "Un companion en Lean verifica los resultados demostrados, incluidos los teoremas de localidad sobre grafos y el optimizador exacto con una cota polinomial de tiempo binario."
        text = text.replace("una desigualdad representa una cota inferior garantizada.",
            "las cotas inferiores y superiores se indican expresamente.")
        text = text.replace("Candidato privado de cierre formal · 11 de diciembre de 2026",
            "Edición de cierre formal · 11 de diciembre de 2026")
        heading = "# Paper IV — companion formal verificado"
        introduction = (
            "El gate estricto final está **PASS**. Cubre los enunciados demostrados de la edición "
            "bilingüe de cierre, incluidas las afirmaciones estructurales auxiliares de la Sección 7. "
            "La conjetura y las preguntas de investigación expresamente abiertas conservan ese estado. "
            "Esta edición precisa el ortante no negativo en el Lema 2.5 y alinea el Apéndice D.1 "
            "con la demostración verificada mediante flujo y corte. La versión pública de referencia "
            "permanece archivada sin modificaciones en el directorio de auditoría."
        )
        evidence = f"""## Evidencia exacta

La auditoría final comprueba **{receipt['unique_endpoints']} endpoints distintos con nombre** en una clausura de dependencias de **{receipt['local_modules']} módulos Lean locales**. Los **200** originales conservan su identidad histórica; los **{receipt['additional_unique_endpoints']}** adicionales se registran por separado. Son interfaces con nombre, no un recuento de teoremas matemáticos independientes. El inventario identifica el tipo de declaración del kernel y su enunciado exacto.

Cada módulo local tiene un recibo de compilación estricta satisfactorio, hashes estables de la fuente y del objeto compilado, y hashes coincidentes de sus dependencias locales directas. La auditoría final admite únicamente `propext`, `Classical.choice` y `Quot.sound`. El análisis léxico que distingue comentarios rechaza `sorry`, `admit` y declaraciones `axiom` añadidas.

- [Recibo final](../../audit/FINAL-FREEZE-RECEIPT.json)
- [Tipos exactos del kernel y axiomas transitivos](../../audit/FINAL-ENDPOINTS.json)
- [Procedencia completa de fuentes y dependencias](../../audit/FINAL-SOURCE-PROVENANCE.json)
- [Mapa detallado entre manuscrito y enunciados](../../audit/FINAL-MANUSCRIPT-COVERAGE-20261211.md)
- [Guía de reproducción](source/README.md)

## Interpretación computacional

`BinaryGraphOptimizer.run` opera sobre una palabra binaria finita que codifica la matriz de adyacencia del grafo y sus pesos racionales con signo. Cuando cada bloque es un libro o es libre de triángulos, `run_correct` identifica el óptimo devuelto, los cuadrados racionales y la asignación factible por bloques. La interfaz `checked` reconoce esa clase antes de devolver una etiqueta de éxito. La matriz de correlación real soportada es un testigo existencial de la conclusión. El programa no reconstruye esa matriz real que realiza las coordenadas.

`run_computes` proporciona una implementación concreta en una máquina binaria con cota polinomial, y `run_tm2` la transporta a la clase `Turing.TM2ComputableInPolyTime` de Mathlib. El preprocesamiento, la rutina de libros, el matching ponderado exacto, la asignación y la reconstrucción están todos instanciados. El teorema no recibe un optimizador local, un oráculo de separación, un schedule, una cota numérica de altura ni una matriz real.

Para la clase de bloques del Corolario 5.3, con $r=2$ y una matriz de correlación racional soportada, la construcción efectiva de ley compacta calcula tablas de coeficientes racionales. Recibe entradas matriciales racionales, no un vector arbitrario de entradas al cuadrado. Su computabilidad está formalizada; no se afirma una cota polinomial de extracción para esa construcción separada.
"""
    assert text.count(old_abstract) == 1
    text = text.replace(old_abstract, new_abstract)
    path.write_text(text)
    companion = heading + "\n\n" + introduction + "\n\n" + evidence.strip() + "\n\n"
    companion += section.replace("## 6. Formal companion", "## Statement map").replace(
        "## 6. Companion formal", "## Mapa de enunciados")
    # The manuscript's relative links become unnecessary self-links here.
    companion = companion.replace("../05_formalization/companion-" + language + ".md", "companion-" + language + ".md")
    companion = companion.replace("../05_formalization/source/README.md", "source/README.md")
    (companion_dir / f"companion-{language}.md").write_text(companion + "\n")
    row = corrections["changes"][language]
    row["sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    companion_path = companion_dir / f"companion-{language}.md"
    row["companion"] = str(companion_path.relative_to(ROOT))
    row["companion_sha256"] = hashlib.sha256(companion_path.read_bytes()).hexdigest()
    row["changes"] += ["Table 1 caption: distinguish lower and upper bounds",
        "Abstract: complete proved scope", "Section 6: final checked theorem map and binary optimizer"]
    row["formal_section"] = "Complete proved scope; final aggregate gate PASS"

guide = """# Reproducing the Paper IV closure

Lean: `leanprover/lean4:v4.35.0-rc3`.
Mathlib: `c55e6e786f49471c72fbddbec5415808896aec1e`.
All transitive packages are pinned in [lake-manifest.json](../../../lean/lake-manifest.json).

The source project is [lean/](../../../lean/). From the closure directory:

```bash
cd lean
lake exe cache get
lake build +PaperIVFinalAudit
```

`lakefile.toml` registers every local module needed by the final audit and enables
`-DwarningAsError=true`. The final audit lists its endpoints explicitly and rejects
any transitive axiom outside `propext`, `Classical.choice`, and `Quot.sound`.

The archived strict receipts were produced with one Lean process at a time.
To reproduce that receipt format, place the pinned toolchain under
`runtime/lean-4.35.0-rc3-linux/` and, from the closure directory, run:

```bash
python3 audit/build_selected.py --jobs 1 PaperIVFinalAudit
python3 audit/verify_final_freeze.py
```

The verifier checks every local source, object, direct dependency, compiler receipt,
and named endpoint. Generated objects are rebuilt from source; the repository stores
the immutable source inventory and the observed artifact hashes. The original 200
endpoint inventory is preserved separately from the added closure endpoints.
"""
(companion_dir / "source/README.md").write_text(guide)
corrections["source_guide"] = str((companion_dir / "source/README.md").relative_to(ROOT))
corrections["source_guide_sha256"] = hashlib.sha256((companion_dir / "source/README.md").read_bytes()).hexdigest()
corrections["status"] = "FORMAL CLOSURE PASS; PRIVATE REGULARIZATION EDITION"
corrections["gate_receipt_sha256"] = hashlib.sha256((AUDIT / "FINAL-FREEZE-RECEIPT.json").read_bytes()).hexdigest()
correction_path.write_text(json.dumps(corrections, indent=2) + "\n")
print(json.dumps({"status": "PASS", "languages": ["en", "es"],
    "outputs": "regularization/01_manuscript and regularization/05_formalization"}))
