#!/usr/bin/env python3
"""Record text geometry for the four PDFs; visual review remains separate.

Requires PyMuPDF. Run after document compilation. This geometric check does
not decide whether mathematical statements or illustrations are correct.
"""
import hashlib
import json
from pathlib import Path
import fitz

ROOT = Path(__file__).resolve().parents[1]

def main():
    results = []
    files = sorted((ROOT / "01_manuscript").glob("paper-iv-preprint-1.0-*.pdf"))
    files += sorted((ROOT / "05_formalization").glob("companion-*.pdf"))
    assert len(files) == 4
    for path in files:
        doc = fitz.open(path)
        issues, pages = [], []
        for index, page in enumerate(doc):
            boxes = []
            for block in page.get_text("dict")["blocks"]:
                for line in block.get("lines", []):
                    for span in line["spans"]:
                        if not span["text"].strip():
                            continue
                        x0, y0, x1, y1 = span["bbox"]
                        boxes.append((x0, y0, x1, y1))
                        if x0 < 40 or x1 > page.rect.width - 40 or y0 < 25 or y1 > page.rect.height - 25:
                            issues.append({"page": index + 1, "bbox": span["bbox"], "text": span["text"]})
                        if "\ufffd" in span["text"]:
                            issues.append({"page": index + 1, "replacement_character": span["text"]})
            pages.append({"page": index + 1, "text_bounds": [round(f(v[k] for v in boxes), 3) for k, f in enumerate([min, min, max, max])] if boxes else None})
        results.append({"document": path.relative_to(ROOT).as_posix(), "sha256": hashlib.sha256(path.read_bytes()).hexdigest(), "pages": len(doc), "issues": issues, "geometry": pages})
    result = {"status": "PASS" if all(not d["issues"] for d in results) else "REVIEW", "scope": "Text geometry and replacement-character scan; enlarged visual review is documented separately", "horizontal_clearance_pt": 40, "vertical_clearance_pt": 25, "documents": results}
    (ROOT / "02_validation/PDF-BOUNDARIES.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "documents": [{k: d[k] for k in ("document", "pages", "issues")} for d in results]}, indent=2))

if __name__ == "__main__":
    main()
