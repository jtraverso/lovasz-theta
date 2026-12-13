"""Once the first Gram vector is optimized, 4 times the loss at (1,1,-1) is (s-1)^2."""
from certo import IdealSpec
from z3 import Reals

def spec():
    s,t = Reals("s t")
    # 4 T = 2*(1 + s - t).
    return IdealSpec(variables=["s","t"], equations=[s*s-2-2*t],
                     claim=5-2*(1+s-t)-(s-1)*(s-1), cofactors=[-1],
                     title="Exact loss for the sharp triangle value 5/4")
