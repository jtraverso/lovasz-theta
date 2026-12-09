#!/usr/bin/env python3
"""Draw the fifteen local orthogonality constraints in one gap-reduction gadget."""
from datetime import datetime, timezone
from pathlib import Path
from math import sqrt
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle
from matplotlib.lines import Line2D

FOLDER = Path(__file__).resolve().parents[1] / "01_manuscript" / "figures"
DATE = datetime(2026, 12, 8, tzinfo=timezone.utc)
matplotlib.rcParams.update({"font.family":"serif", "mathtext.fontset":"cm",
                            "pdf.fonttype":42, "font.size":9})
DIRECTIONS = [(0, 1), (-sqrt(3)/2, -.5), (sqrt(3)/2, -.5)]
FRAMES = list(zip("abx", (1.66, 1.02, .39)))
INK, TEAL, AMBER = "#303942", "#226e68", "#f7da8b"

def draw(lang):
    labels = {
        "en": ["Within each triple", "Between successive triples", "Representative"],
        "es": ["En cada terna", "Entre ternas sucesivas", "Representante"],
    }[lang]
    fig, ax = plt.subplots(figsize=(6.0, 3.12))
    pos = {(f, i): (r*dx, r*dy) for f,r in FRAMES for i,(dx,dy) in enumerate(DIRECTIONS)}
    for f,_ in FRAMES:
        xs, ys = zip(*[pos[f,i] for i in (0,1,2,0)])
        ax.plot(xs, ys, color=INK, linewidth=1.25)
    for i in range(3):
        xs,ys=zip(*(pos[f,i] for f,_ in FRAMES))
        ax.plot(xs,ys,color=TEAL,linewidth=1.72,linestyle=(0,(3,2)))
    for (f,i),(x,y) in pos.items():
        ax.add_patch(Circle((x,y), radius=.144, facecolor=AMBER if (f,i)==("x",0) else "white",
                            edgecolor=INK, linewidth=1.03, zorder=3))
        ax.text(x, y+.012, f"${f}_{{{i+1}}}$", fontsize=12, ha="center", va="center", zorder=4)
    legend = [Line2D([0],[0],color=INK,lw=1.25),Line2D([0],[0],color=TEAL,lw=1.72,
              linestyle=(0,(3,2))),Line2D([0],[0],marker="o",color="none",markeredgecolor=INK,
              markerfacecolor=AMBER,markersize=9)]
    ax.legend(legend,labels,frameon=False,loc="center left",bbox_to_anchor=(1.0,.48),
              handlelength=1.75,labelspacing=.9)
    ax.set_aspect("equal")
    ax.set(xlim=(-1.68,1.68),ylim=(-1.06,1.88))
    ax.axis("off")
    fig.subplots_adjust(left=.045,right=.69,bottom=.025,top=.975)
    target = FOLDER / f"two-prisms-{lang}"
    fig.savefig(target.with_suffix(".pdf"), metadata={"CreationDate":DATE,"ModDate":DATE})
    fig.savefig(target.with_suffix(".png"), dpi=220)
    plt.close(fig)

if __name__=="__main__":
    FOLDER.mkdir(parents=True,exist_ok=True)
    for language in ("en","es"):
        draw(language)
