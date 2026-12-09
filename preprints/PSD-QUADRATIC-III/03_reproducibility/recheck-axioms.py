"""Verify a frozen module's theorem names and the compiler's literal axiom output."""
from pathlib import Path
import re
import sys

ROSTERS = {
    "TriangleScalar.lean": (
        "bestS_mem", "score_mono_nonneg", "score_center_diff", "clamp_sq_dist",
        "bestS_max", "stationary_value", "affine_triangle_det",
        "reconstructed_objective", "reconstructed_det_zero",
    ),
    "PrismThreshold.lean": ("prism_weighted_bound", "prism_threshold"),
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def verify(source_path, log_path):
    if source_path.name not in ROSTERS:
        raise SystemExit(f"Unrecognized module: {source_path.name}")
    expected = ["PSDPowered." + name for name in ROSTERS[source_path.name]]
    source = source_path.read_text()
    declared = re.findall(r"^#print axioms (PSDPowered\.\w+)$", source, re.M)
    if expected != declared or re.search(r"\b(?:sorry|sorryAx|admit|axiom)\b", source):
        raise SystemExit(f"Unexpected source roster or placeholder in {source_path.name}")
    lines = log_path.read_text().splitlines()
    if len(lines) != len(expected):
        raise SystemExit(f"Unexpected compiler line count for {source_path.name}")
    for name, line in zip(expected, lines):
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
        if not match or match[1] != name:
            raise SystemExit(f"Missing literal axiom audit for {name}")
        axioms = match[2].split(", ")
        if len(axioms) != len(AXIOMS) or set(axioms) != AXIOMS:
            raise SystemExit(f"Unexpected axioms for {name}: {axioms}")
    print(f"PASS: {source_path.name}, {len(expected)} distinct declarations, "
          "each using exactly propext, Classical.choice, Quot.sound.")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("Usage: python3 recheck-axioms.py SOURCE.lean COMPILER-OUTPUT.txt")
    verify(Path(sys.argv[1]), Path(sys.argv[2]))
