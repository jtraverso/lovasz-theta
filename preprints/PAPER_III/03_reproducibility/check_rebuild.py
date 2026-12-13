#!/usr/bin/env python3
"""Rebuild the plots and the four TeX/PDF pairs in an empty temporary tree."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
WORKS = ("01_manuscript/paper-iii-en","01_manuscript/paper-iii-es",
         "05_formalization/companion-en","05_formalization/companion-es")

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run():
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        scripts = base / "03_reproducibility"
        scripts.mkdir()
        for script in ("plot_path.py", "plot_prisms.py", "build_documents.py"):
            shutil.copyfile(ROOT / scripts.name / script, scripts / script)
        shutil.copytree(ROOT / scripts.name / "layout", scripts / "layout")
        for work in WORKS:
            source = Path(work).with_suffix(".md")
            (base / source.parent).mkdir(exist_ok=True)
            shutil.copyfile(ROOT / source, base / source)
        for plotter in ("plot_path.py", "plot_prisms.py"):
            subprocess.run([sys.executable, str(scripts / plotter)], check=True)
        def build_one(work):
            subprocess.run([sys.executable, str(scripts / "build_documents.py"),
                            "--one", Path(work).name], check=True)
        with ThreadPoolExecutor(max_workers=4) as pool:
            list(pool.map(build_one, WORKS))
        targets = [Path(work).with_suffix(ext) for work in WORKS for ext in (".pdf", ".tex")]
        targets += [f.relative_to(base) for f in sorted((base / "01_manuscript" / "figures").iterdir())]
        report = {}
        for path in targets:
            rebuilt = digest(base / path)
            assert rebuilt == digest(ROOT / path), f"Rebuild differs: {path}"
            report[str(path)] = rebuilt
        return report

if __name__ == "__main__":
    items = run()
    target = ROOT / "02_validation" / "rebuild-checks.json"
    target.write_text(json.dumps({"status":"PASS", "method":"fresh directory; byte-for-byte SHA-256 comparison",
                                  "identical_outputs": items}, indent=2) + "\n")
    print(target)
