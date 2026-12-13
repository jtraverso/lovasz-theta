"""Compare the ordered mathematical content of the regularized editions."""
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
formula = re.compile(r"\$\$(.*?)\$\$|(?<!\$)\$(?!\$)(.*?)(?<!\$)\$(?!\$)", re.S)


def segments(text):
    return [re.sub(r"\s+", "", a or b) for a, b in formula.findall(text)]


rows, mathematical = {}, {}
for language in ["en", "es"]:
    path = ROOT / f"regularization/01_manuscript/paper-iv-formal-closure-{language}.md"
    text = path.read_text()
    mathematical[language] = segments(text)
    rows[language] = {"path": str(path.relative_to(ROOT)),
        "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "mathematical_segments": len(mathematical[language])}
assert mathematical["en"] == mathematical["es"], "Bilingual mathematical content differs"
result = {"status": "PASS", "files": rows,
    "comparison": "Ordered display and inline formulas agree after whitespace normalization",
    "scope": "Checks mathematical text identity; the separate statement map reviews the prose hypotheses"}
(ROOT / "regularization/BILINGUAL-COMPARISON.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"status": "PASS", "mathematical_segments": len(mathematical["en"])}))
