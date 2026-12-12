"""Prepare private manuscript corrections from the immutable public edition.

This script does not set a formalization PASS, publish, or change a tag.
The final formal-companion section is updated only after the aggregate gate.
"""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent.parent
AUDIT = ROOT / "audit"
SOURCE = json.loads((AUDIT / "AUTHORITATIVE-MANUSCRIPT-SOURCE.json").read_text())
ALIGNMENT = (AUDIT / "MANUSCRIPT-PROOF-ALIGNMENT.md").read_text()
OUT = ROOT / "regularization" / "01_manuscript"
OUT.mkdir(parents=True, exist_ok=True)


def quote_groups(part):
    groups = re.findall(r"(?m)(?:^>.*\n)+", part)
    result = []
    for group in groups:
        text = "\n".join(re.sub(r"^> ?", "", line) for line in group.splitlines())
        text = text.replace(r"\[", "$$").replace(r"\]", "$$")
        text = text.replace(r"\(", "$").replace(r"\)", "$")
        result.append(text.strip())
    assert len(result) == 2
    return result


changes = {}
for language in ["en", "es"]:
    source_path = ROOT / SOURCE["files"][language]["path"]
    original_bytes = source_path.read_bytes()
    assert hashlib.sha256(original_bytes).hexdigest() == SOURCE["files"][language]["sha256"]
    text = original_bytes.decode()
    if language == "en":
        part = ALIGNMENT.split("## English replacement\n", 1)[1].split("## Reemplazo en español\n", 1)[0]
        old = "is compact and downward closed in the coordinatewise order."
        new = "is compact and downward closed within the nonnegative orthant in the coordinatewise order."
        start = "The function in (D.1) is affine"
        next_heading = "### D.2. Full retention on the pentagon"
        version = "Preprint 1.0 · December 10, 2026"
        candidate = "Private formalization closure candidate · December 11, 2026"
    else:
        part = ALIGNMENT.split("## Reemplazo en español\n", 1)[1].split("## Formal endpoints\n", 1)[0]
        old = "es compacto y cerrado hacia abajo en el orden coordenada a coordenada."
        new = "es compacto y cerrado hacia abajo dentro del ortante no negativo en el orden coordenada a coordenada."
        start = "La función en (D.1) es afín"
        next_heading = "### D.2. Retención completa en el pentágono"
        version = "Preprint 1.0 · 10 de diciembre de 2026"
        candidate = "Candidato privado de cierre formal · 11 de diciembre de 2026"
    assert text.count(old) == 1
    text = text.replace(old, new)
    groups = quote_groups(part)
    first = text.index(start)
    formula = text.index("$$\nF_z(S)", first)
    text = text[:first] + groups[0] + "\n\n" + text[formula:]
    boundary = text.index(next_heading)
    text = text[:boundary].rstrip() + "\n\n" + "\n\n".join(groups[1:]) + "\n\n" + text[boundary:]
    assert text.count(version) == 1, (language, "version heading differs")
    text = text.replace(version, candidate)
    path = OUT / f"paper-iv-formal-closure-{language}.md"
    path.write_text(text)
    changes[language] = {
        "source_sha256": SOURCE["files"][language]["sha256"],
        "candidate": str(path.relative_to(ROOT)),
        "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "changes": ["Candidate version heading", "Lemma 2.5: nonnegative orthant", "Appendix D.1: checked finite flow/cut proof"],
        "formal_section": "Historical section 6 retained pending aggregate gate",
    }

(ROOT / "regularization" / "MANUSCRIPT-CORRECTIONS.json").write_text(
    json.dumps({"status": "PRIVATE CANDIDATE; NOT A FREEZE", "changes": changes}, indent=2) + "\n")
print(json.dumps({language: item["candidate"] for language, item in changes.items()}))
