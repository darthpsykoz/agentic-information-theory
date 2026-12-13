"""The D1 = 0 edge (decoder 1 = BSC(p) near-lossless) for e > h(p).
Closed forms (attempt file, Claims 3-5), t = D2/e in [0,1/2]:
  HB(0,et)        = h(p) + conv g (t),  g(s) = e - h(p*s) + (1-e) h(s)
  minimax(0,et)   = max(h(p), e(1 + h(z) - h(z*t))),  z = p/e    (alpha=0 coupling)
  new (simple)    = h(p) + (e - h(p)) (1 - h(t))                  (W = BEC(h(p)))
  new (optimised) = h(p) + max over LN-feasible (e',zeta) of e'(1-h(zeta*t)) + (e-e')(1-h(t))
Part 1: floating-point table.  Part 2: decimal (50-digit) evaluation of the closed forms
at two points, showing new(simple) > minimax with margin >> rounding error."""
import numpy as np
from decimal import Decimal as Dm, getcontext
from hb_tools import h, star, lower_hull_eval
from ln_sandwich import feasible_frontier

def table(p, e):
    s = np.linspace(0, 0.5, 200001)
    g = e - h(star(p, s)) + (1 - e) * h(s)
    gc = lower_hull_eval(s, g)
    fr = feasible_frontier(p, e)
    z = p / e
    print("p=%.3f e=%.3f h(p)=%.5f" % (p, e, h(p)))
    print("   t      minimax    new-simple  new-opt    HB(0,et)")
    for t in [0.0, 1 / 30, 0.05, 0.1, 0.15, 0.2, 0.25, 0.3, 0.35, 0.4, 0.45, 0.5]:
        mm = max(h(p), e * (1 + h(z) - h(star(z, t))))
        ns = h(p) + (e - h(p)) * (1 - h(t))
        no = h(p) + max(a * (1 - h(star(b, t))) + (e - a) * (1 - h(t)) for a, b in fr)
        hb = h(p) + float(np.interp(t, s, gc))
        print("%.4f  %.6f  %.6f  %.6f  %.6f" % (t, mm, ns, no, hb))

getcontext().prec = 50
L2 = Dm(2).ln()
def hD(x):
    x = Dm(x)
    if x == 0 or x == 1: return Dm(0)
    return -(x * x.ln() + (1 - x) * (1 - x).ln()) / L2
def starD(a, b): return a + b - 2 * a * b

def certified(p, e, t):
    p, e, t = Dm(p), Dm(e), Dm(t)
    z = p / e
    mm = max(hD(p), e * (1 + hD(z) - hD(starD(z, t))))
    ns = hD(p) + (e - hD(p)) * (1 - hD(t))
    print("p=%s e=%s t=%s : new-simple = %.15f  minimax = %.15f  margin = %.3e"
          % (p, e, t, ns, mm, ns - mm))

if __name__ == "__main__":
    table(0.11, 0.60)
    certified("0.11", "0.6", Dm(1) / Dm(30))
    certified("0.11", "0.6", "0.2")
    certified("0.11", "0.75", "0.25")
