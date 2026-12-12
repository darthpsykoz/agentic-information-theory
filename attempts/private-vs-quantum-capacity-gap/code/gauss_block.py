"""Finite-block shared-bias encoders with a discretised Gaussian bias law.

U=+ : bias x = xbar + sigma*g (g from K-point Gauss-Hermite rule, x clipped
to [-0.999,0.999]); U=- : mirror image.  Prints the best block margin
ln A_B - ln A_E over a (xbar, sigma) grid; negative = certificate.
usage: python3 gauss_block.py p m [errors]
"""
import sys, warnings, numpy as np
from block_chernoff import affinities
warnings.filterwarnings("ignore")

def law(xbar, sigma, K=7):
    g, wts = np.polynomial.hermite_e.hermegauss(K)
    wts = wts / wts.sum()
    return np.clip(xbar + sigma * g, -0.999, 0.999), wts

def scan(p, m, errors=3, K=7):
    best = (np.inf, None)
    for xbar in np.linspace(0.05, 0.6, 12):
        for sigma in np.linspace(0.0, 0.6, 13):
            xs, ws = law(xbar, sigma, K)
            AB, AE = affinities(p, m, xs, ws, errors)
            v = np.log(AB) - np.log(AE)
            if v < best[0]:
                best = (v, (xbar, sigma))
    return best

if __name__ == "__main__":
    p, errors = float(sys.argv[1]), int(sys.argv[3]) if len(sys.argv) > 3 else 3
    for m in [int(s) for s in sys.argv[2].split(",")]:
        print(p, m, scan(p, m, errors), flush=True)
