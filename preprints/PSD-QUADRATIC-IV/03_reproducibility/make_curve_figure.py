"""Illustrate the proved curve; floating-point samples are not certificates."""
from pathlib import Path
import argparse
parser=argparse.ArgumentParser();parser.add_argument("--language",choices=["en","es"],default="en");args=parser.parse_args()
ES=args.language=="es"
SUFFIX="-es" if ES else ""
import json
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

DATA = Path(__file__).resolve().parent
OUT = DATA.parent / "01_manuscript/figures"
mp.mp.dps = 35
meta = json.loads((DATA / "c4_power_curve_numerics.json").read_text())
r0 = mp.mpf(meta["threshold_r_approx"])
rs, ks = [], []
t, x = mp.mpf(7)/8, mp.mpf(2)/7
for k in range(151):
    r = 2 + (r0 - 2) * k / 150
    p = r / 2
    t, x = mp.findroot((
        lambda t, x: 1-t*((1-x)**p+2*x**p)+2*t*t*x**(2*p),
        lambda t, x: -(1-x)**(p-1)+2*x**(p-1)*(1-2*t*x**p),
    ), (t, x))
    rs.append(float(r)); ks.append(float(t))
rs.extend([float(r0), 2.6]); ks.extend([1.0, 1.0])
plt.rcParams.update({"font.family":"DejaVu Sans", "font.size":11,
                     "svg.fonttype":"none", "svg.hashsalt":"psd-iv-0.3-c4"})
fig, ax = plt.subplots(figsize=(7.2, 3.8), constrained_layout=True)
ax.plot(rs, ks, color="#164f82", linewidth=2.5, label=r"$\kappa_r(C_4)$")
ax.axhline(7/8, color="#a74f21", linestyle="--", linewidth=1.7,
           label=(r"dominio convexificado: $7/8$" if ES else r"convexified domain: $7/8$"))
ax.axvline(float(r0), color="#78838c", linestyle=":", linewidth=1.2)
ax.scatter([2, float(r0)], [7/8, 1], color="#164f82", s=25, zorder=4)
ax.annotate(r"$r_0\approx2.457914286$", xy=(float(r0), 1),
            xytext=(2.34, .955), arrowprops={"arrowstyle":"-", "color":"#78838c"})
ax.set(xlim=(1.99,2.61), ylim=(.865,1.015), xlabel=("Exponente r" if ES else "Exponent r"), ylabel=("Retención universal" if ES else "Universal retention"))
ax.set_yticks([.875,.9,.95,1], ["7/8", ".90", ".95", "1"])
ax.spines[["top","right"]].set_visible(False)
ax.grid(axis="y", alpha=.18)
ax.legend(loc="upper left", frameon=False)
fig.savefig(OUT / ("c4-retention-curve"+SUFFIX+".svg"), metadata={"Date":None})
fig.savefig(OUT / ("c4-retention-curve"+SUFFIX+"-preview.png"), dpi=160)
print("Saved illustrative curve, 151 active-equation samples; rigorous threshold in separate certificate.")

fig.savefig(OUT / ("c4-retention-curve"+SUFFIX+".pdf"), metadata={"CreationDate":None,"ModDate":None})

