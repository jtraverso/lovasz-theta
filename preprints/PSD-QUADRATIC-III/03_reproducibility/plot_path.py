#!/usr/bin/env python3
"""Plot the symmetric P4 section t <= (1-s^(2/r))^r in the two editions."""
from datetime import datetime, timezone
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

FOLDER = Path(__file__).resolve().parents[1] / "01_manuscript" / "figures"
EPOCH = datetime(2026, 12, 8, tzinfo=timezone.utc)
matplotlib.rcParams.update({
    "font.family": "serif", "font.size": 10, "mathtext.fontset": "cm",
    "pdf.fonttype": 42, "axes.spines.top": False, "axes.spines.right": False,
    "axes.edgecolor": "#374047", "axes.labelcolor": "#20282e",
})
s = np.linspace(0, 1, 1201)
curves = [
    (0.75, "0.75", "#494f53", (0, (4, 2, 1, 2))),
    (1, "1", "#20726c", (0, (5, 2))),
    (1.5, "1.5", "#9b481b", (0, (1, 1.5))),
    (2, "2", "#263d65", "-"),
]

def plot(lang):
    labels = {
        "en": ("Outer edges", "Middle edge"),
        "es": ("Aristas exteriores", "Arista central"),
    }[lang]
    fig, ax = plt.subplots(figsize=(5.9, 3.45))
    for r, legend, color, style in curves:
        if lang == "es":
            legend = legend.replace(".", "{,}")
        ax.plot(s, (1 - s ** (2 / r)) ** r, linestyle=style, lw=1.9,
                color=color, label=f"$r={legend}$")
    ax.set(xlim=(0, 1), ylim=(0, 1.015),
           xlabel=labels[0] + "  $s$", ylabel=labels[1] + "  $t$")
    ticks = np.linspace(0, 1, 5)
    ticklabels = ["0", "0.25", "0.5", "0.75", "1"]
    if lang == "es":
        ticklabels = [label.replace(".", ",") for label in ticklabels]
    ax.set_xticks(ticks, ticklabels)
    ax.set_yticks(ticks, ticklabels)
    ax.grid(color="#d9dfe1", linewidth=0.6)
    ax.set_axisbelow(True)
    ax.legend(loc="upper right", frameon=True, edgecolor="none", framealpha=0.98)
    fig.subplots_adjust(left=0.17, bottom=0.19, right=0.96, top=0.97)
    target = FOLDER / f"path-power-{lang}"
    fig.savefig(target.with_suffix(".pdf"), metadata={"CreationDate": EPOCH, "ModDate": EPOCH})
    fig.savefig(target.with_suffix(".png"), dpi=220)
    plt.close(fig)

if __name__ == "__main__":
    FOLDER.mkdir(parents=True, exist_ok=True)
    for language in ("en", "es"):
        plot(language)
