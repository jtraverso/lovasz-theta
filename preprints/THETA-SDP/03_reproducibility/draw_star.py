"""Draw the normalized feasible edge coordinates of a two-leaf star (Figure 1)."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle, Circle

def main():
    out = Path(__file__).resolve().parents[1] / '01_manuscript' / 'figures'
    out.mkdir(exist_ok=True)
    plt.rcParams.update({'font.family':'DejaVu Serif','mathtext.fontset':'stix', 'pdf.fonttype':42})
    fig, (left, right) = plt.subplots(1, 2, figsize=(5.5, 2.65), layout='constrained')
    for ax in (left,right):
        ax.set_aspect('equal')
        ax.set(xlim=(-1.18,1.18),ylim=(-1.18,1.18),xticks=[-1,0,1],yticks=[-1,0,1])
        ax.set_xlabel('$x$', labelpad=-2)
        ax.set_ylabel('$y$', rotation=0, labelpad=5)
        ax.spines[['top','right']].set_visible(False)
        ax.tick_params(labelsize=9)
        ax.axhline(0,color='.55',lw=.5,zorder=1)
        ax.axvline(0,color='.55',lw=.5,zorder=1)
    left.set_title(r'$X_{23}=0$',fontsize=13)
    left.add_patch(Circle((0,0), 1, facecolor='#d6e7eb', edgecolor='#204955', lw=1.35,zorder=0))
    half=1/np.sqrt(2)
    left.add_patch(Rectangle((-half,-half),2*half,2*half,fc='none',ec='#26302c',ls='--',lw=1.15))
    right.set_title(r'$X_{23}=2r_1r_2$',fontsize=13)
    right.add_patch(Rectangle((-1,-1),2,2,fc='#d6e7eb',ec='#204955',lw=1.35,zorder=0))
    right.plot(1,1,'o',ms=4,color='#203e48')
    left.plot(1,1,'o',mfc='white',mec='#203e48',ms=4)
    fig.savefig(out/'star-box.png',dpi=240)
    fig.savefig(out/'star-box.pdf',metadata={'CreationDate':None,'ModDate':None})
if __name__=='__main__':
    main()
