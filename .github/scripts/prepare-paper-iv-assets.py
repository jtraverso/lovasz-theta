"""Check the distribution ZIP against the checked-out edition and stage its release assets."""
import hashlib
from pathlib import Path
import shutil
import sys
from zipfile import ZipFile

PAPER = Path("preprints/PSD-QUADRATIC-IV")
DIST = Path("distributions/PSD-QUADRATIC-IV")
STEM = "psd-quadratic-paper-iv-v1.0"
ZIP = DIST / (STEM + ".zip")
DOCUMENTS = (
    "01_manuscript/paper-iv-preprint-1.0-en.pdf", "01_manuscript/paper-iv-preprint-1.0-es.pdf",
    "05_formalization/companion-en.pdf", "05_formalization/companion-es.pdf",
)


def checksum(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() + "  " + path.name + "\n"


def prepare(output):
    output.mkdir(parents=True, exist_ok=True)
    if any(output.iterdir()):
        raise ValueError(f"Asset directory must be empty: {output}")
    sidecar = ZIP.with_suffix(".zip.sha256")
    if sidecar.read_text() != checksum(ZIP):
        raise ValueError("Distribution ZIP checksum mismatch")
    sources = {f"{STEM}/{p.relative_to(PAPER).as_posix()}": p
               for p in PAPER.rglob("*") if p.is_file()}
    with ZipFile(ZIP) as archive:
        entries = archive.namelist()
        if len(entries) != len(sources) or set(entries) != sources.keys():
            raise ValueError("Distribution ZIP inventory differs from the checked-out edition")
        for name, path in sources.items():
            if archive.read(name) != path.read_bytes():
                raise ValueError(f"Distribution ZIP member differs: {name}")
    assets = [ZIP, *(PAPER / name for name in DOCUMENTS)]
    for path in [*assets, sidecar]:
        shutil.copyfile(path, output / path.name)
    (output / "SHA256SUMS").write_text("".join(checksum(p) for p in assets))
    print(f"Verified all {len(sources)} ZIP members and staged {len(assets)} release artifacts.")


if __name__ == "__main__":
    prepare(Path(sys.argv[1]))
