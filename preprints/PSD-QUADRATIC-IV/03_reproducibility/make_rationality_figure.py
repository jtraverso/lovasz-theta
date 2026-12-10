"""Exact graph diagrams used to distinguish the two rationality conjectures."""
from pathlib import Path
import argparse
parser=argparse.ArgumentParser();parser.add_argument("--language",choices=["en","es"],default="en");args=parser.parse_args()
ES=args.language=="es"
SUFFIX="-es" if ES else ""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT = Path(__file__).resolve().parents[1] / "01_manuscript/figures"
plt.rcParams.update({"font.family":"DejaVu Sans", "font.size":10,
                     "svg.fonttype":"none", "svg.hashsalt":"psd-iv-0.4-rationality"})
graphs = [
    (r"$K_4$", {1:(-1,-.6),2:(1,-.6),3:(0,1.0),4:(0,0)},
     [(i,j) for i in range(1,5) for j in range(i+1,5)], "Irrational optimum for some integer weights"),
    ("Gem", {0:(0,1.0),1:(-1.15,-.5),2:(-.38,-.5),3:(.38,-.5),4:(1.15,-.5)},
     [(0,i) for i in range(1,5)]+[(1,2),(2,3),(3,4)], "Irrational optimum for some integer weights"),
    ("House", {1:(-.8,.25),2:(.8,.25),3:(.8,-.9),4:(-.8,-.9),5:(0,1.1)},
     [(1,2),(2,3),(3,4),(4,1),(1,5),(2,5)], r"Exact irrational value: $20-12\sqrt{2}$"),
    (r"$W_4=K_1\vee C_4$", {1:(-.85,.85),2:(.85,.85),3:(.85,-.85),4:(-.85,-.85),5:(0,0)},
     [(1,2),(2,3),(3,4),(4,1)]+[(5,i) for i in range(1,5)], "Universal rationality remains open"),
]
if ES:
    translations={"House":"Casa", "Irrational optimum for some integer weights":"Óptimo irracional para pesos enteros", r"Exact irrational value: $20-12\sqrt{2}$":r"Valor irracional exacto: $20-12\sqrt{2}$", "Universal rationality remains open":"Racionalidad universal abierta"}
    graphs=[(translations.get(title,title),pos,edges,translations.get(status,status)) for title,pos,edges,status in graphs]
fig, axes = plt.subplots(2,2,figsize=(7.2,5.1))
fig.subplots_adjust(left=.02,right=.98,bottom=.05,top=.95,wspace=.08,hspace=.43)
for ax,(title,pos,edges,status) in zip(axes.flat,graphs):
    for i,j in edges:
        ax.plot([pos[i][0],pos[j][0]],[pos[i][1],pos[j][1]],color="#313b43",lw=1.4,zorder=1)
    for v,(x,y) in pos.items():
        ax.scatter([x],[y],s=190,color="#164f82",edgecolor="white",linewidth=.7,zorder=3)
        ax.text(x,y,str(v),color="white",ha="center",va="center",fontsize=8,zorder=4)
    ax.set_title(title,pad=6,fontsize=12)
    ax.text(.5,-.06,status,transform=ax.transAxes,ha="center",va="top",fontsize=8)
    ax.set(xlim=(-1.4,1.4),ylim=(-1.05,1.2),aspect="equal")
    ax.axis("off")
fig.savefig(OUT/("rationality-obstructions"+SUFFIX+".svg"),metadata={"Date":None})
fig.savefig(OUT/("rationality-obstructions"+SUFFIX+".pdf"),metadata={"CreationDate":None,"ModDate":None})
fig.savefig(OUT/("rationality-obstructions"+SUFFIX+"-preview.png"),dpi=150)
print("Saved exact K4, gem, house, and five-vertex wheel diagrams.")

