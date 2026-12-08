"""Draw the slice x12 = x34 = s, x23 = t of the squared image of P4."""

from datetime import datetime, timezone
from pathlib import Path

import matplotlib

matplotlib.use("Agg")

import matplotlib.pyplot as plt
import numpy as np


def main():
    directory = Path(__file__).resolve().parent.parent / "01_manuscript" / "figures"
    directory.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "mathtext.fontset": "stix",
        "pdf.fonttype": 42,
    })
    figure, axes = plt.subplots(figsize=(5.2, 3.0))
    s = np.linspace(0, 1, 400)
    squared_boundary = (1 - s) ** 2
    matching_boundary = 1 - s

    axes.fill_between(s, squared_boundary, matching_boundary, color="#d4dfeb")
    axes.fill_between(s, 0, squared_boundary, color="#eaf1f1")
    axes.plot(s, squared_boundary, color="#236566", linewidth=2)
    axes.plot(s, matching_boundary, color="#30455d", linewidth=1.75)
    axes.scatter([0, 1], [1, 0], s=30, color="#30455d", zorder=5)
    axes.scatter(.5, .5, s=34, color="#963a24", zorder=5)

    for label, point, position, color in [
        (r"$(\frac{1}{2},\frac{1}{2})$", (.5, .5), (.62, .64), "#752f1e"),
        (r"$t=1-s$", (.21, .79), (.46, .91), "#30455d"),
        (r"$t=(1-s)^2$", (.38, .3844), (.072, .17), "#184f50"),
    ]:
        axes.annotate(
            label, point, position, fontsize=12, color=color,
            arrowprops={"arrowstyle": "-", "lw": .75, "color": color},
        )

    axes.set(
        xticks=[0, .5, 1], yticks=[0, .5, 1], xlim=(-.045, 1.055),
        ylim=(-.055, 1.09), aspect="equal",
    )
    tick_labels = ["0", r"$\frac{1}{2}$", "1"]
    axes.set_xticklabels(tick_labels)
    axes.set_yticklabels(tick_labels)
    axes.spines[["right", "top"]].set_visible(False)
    for spine in ("left", "bottom"):
        axes.spines[spine].set_bounds(0, 1.04)
        axes.spines[spine].set_position(("data", 0))
    axes.set_xlabel(r"$s=x_{12}=x_{34}$", fontsize=12, labelpad=1)
    axes.set_ylabel(r"$t=x_{23}$", rotation=0, va="center", fontsize=12, labelpad=25)
    figure.subplots_adjust(left=.18, right=.96, top=.96, bottom=.16)
    output_options = {"bbox_inches": "tight", "pad_inches": .05}
    figure.savefig(directory / "path-slice.png", dpi=220, **output_options)
    metadata = {
        "Creator": "Matplotlib",
        "CreationDate": datetime(2026, 12, 8, tzinfo=timezone.utc),
    }
    figure.savefig(directory / "path-slice.pdf", metadata=metadata, **output_options)
    plt.close(figure)


if __name__ == "__main__":
    main()
