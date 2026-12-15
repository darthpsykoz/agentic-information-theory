"""Floating-point check of the rounding theorem with the simple constant (not part of the proof)."""
import numpy as np
from scipy.stats import norm
from flint import arb, fmpq
from gapconst_old import stats, dither
from gap_eps import c2, K_const, _ball

sig = 5.0
xs = np.linspace(-8*sig, 8*sig, 6001); w = norm.pdf(xs, scale=sig); w /= w.sum()
def law(f):
    uu, inv = np.unique(np.round(f, 7), return_inverse=True); return uu, np.bincount(inv, weights=w)
c, s = 9.0, 0.12; base = c*np.round(xs/c)
tests = {"slopey quantiser (step 9, slope .12)": law(base + s*(xs-base) + 0.0371),
         "pure quantiser, step 8 (off-grid)": law(8*np.round(xs/8) + 0.0437),
         "two atoms +-1.3": (np.array([-1.3071, 1.3071]), np.array([0.5, 0.5])),
         "two atoms +-0.6": (np.array([-0.6071, 0.6071]), np.array([0.5, 0.5])),
         "three atoms (0, 0.05, 5.95), w=(.322,.356,.322)": (np.array([0.0113, 0.0613, 5.9613]), np.array([0.322, 0.356, 0.322])),
         "three atoms (0, 2.3, 4.6)": (np.array([0.0113, 2.3113, 4.6113]), np.array([0.322, 0.356, 0.322])),
         "Gaussian-like (linear f, gain .8)": law(0.8*xs + 0.0113)}
worst = 0.0
for name, (u, q) in tests.items():
    m, c2true = stats(u, q)
    line = " %-48s mmse=%.4f  E[(1-v)^2]=%.3f <= c2=%.3f :" % (name, m, c2true, float(c2(arb(m))))
    for hf, hq in [(0.25, fmpq(1, 4)), (0.125, fmpq(1, 8)), (0.0625, fmpq(1, 16))]:
        uh, qh = dither(u, q, hf); mh, _ = stats(uh, qh)
        lead = hf*hf/4*c2true; bound = hf*hf/4*float(c2(arb(m))) + hf**3/24*float(K_const(arb(m), _ball(hq)))
        ratio = (mh - m)/bound; worst = max(worst, ratio)
        line += "  h=%.4f: actual %.2e, leading term %.2e, bound %.2e" % (hf, mh - m, lead, bound)
    print(line)
print("largest actual/bound ratio: %.3f (must be <= 1)" % worst)
