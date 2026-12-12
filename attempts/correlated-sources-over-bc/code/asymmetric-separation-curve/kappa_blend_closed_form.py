#!/usr/bin/env python3
"""The 'blend' vertex of the kappa LP in closed form, and a regime census of kappa.

Blend vertex (h1 >= h2): Gray-Wyner mixes W_s = const (weight nu0) and W_s = V (weight nu2);
channel mixes the const phase (mu0, hashes at pentagon corner (h1, beta)), U phase (mu1), V phase (mu2):
  nu2 h2               = mu1 h1 + mu2 I        (receiver-1 common packing)
  nu2 h2               = mu1 I  + mu2 h2       (receiver-2 common packing)
  nu0 h1 + nu2 alpha   = mu0 h1 + mu2 alpha    (receiver-1 private)
  nu0 h2               = (mu0 + mu1) beta      (receiver-2 private)
  mu0 + mu1 + mu2      = 1
Solution (hand-derived, checked numerically below):
  t := mu2 = alpha h1 I / (h1 h2 (alpha+beta) - alpha^2 beta),  mu1 = t beta/alpha,
  mu0 = 1 - t (alpha+beta)/alpha,  nu0 = beta (1-t)/h2,  nu2 = t (beta I + alpha h2)/(alpha h2),
  kappa_blend = nu0 + nu2 = beta/h2 + h1 I^2 (alpha+beta) / (h2 (h1 h2 (alpha+beta) - alpha^2 beta)).
It is a feasible LP point (hence a valid universal lower bound) whenever mu0 >= 0, i.e. t(alpha+beta) <= alpha.
"""
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from kappa_lp import kappa, R_priv, R_joint  # noqa: E402


def blend(h1, h2, h12):
    I, al, be = h1 + h2 - h12, h12 - h2, h12 - h1
    den = h1 * h2 * (al + be) - al * al * be
    t = al * h1 * I / den
    mu2, mu1 = t, t * be / al
    mu0 = 1 - mu1 - mu2
    nu0, nu2 = be * (1 - t) / h2, t * (be * I + al * h2) / (al * h2)
    k = nu0 + nu2
    # residuals of the five defining equations
    res = [nu2 * h2 - (mu1 * h1 + mu2 * I), nu2 * h2 - (mu1 * I + mu2 * h2),
           nu0 * h1 + nu2 * al - (mu0 * h1 + mu2 * al), nu0 * h2 - (mu0 + mu1) * be]
    closed = be / h2 + h1 * I * I * (al + be) / (h2 * den)
    assert abs(k - closed) < 1e-12 and max(abs(r) for r in res) < 1e-12
    feasible = min(mu0, mu1, mu2, nu0, nu2) >= -1e-12
    return k, feasible


if __name__ == "__main__":
    N = 100
    stats = {"priv": 0, "joint": 0, "blend": 0, "other": 0}
    worst_other = 0.0
    for i in range(1, N + 1):
        hh2 = i / N
        for j in range(1, N):
            hh12 = 1 + hh2 * j / N
            k = kappa(1, hh2, hh12)
            cands = {"priv": R_priv(1, hh2, hh12), "joint": R_joint(1, hh2, hh12)}
            kb, feas = blend(1, hh2, hh12)
            if feas:
                cands["blend"] = kb
                assert kb <= k + 1e-7, (hh2, hh12, kb, k)
            best = min(cands, key=lambda c: abs(cands[c] - k))
            if abs(cands[best] - k) < 1e-7:
                stats[best] += 1
            else:
                stats["other"] += 1
                worst_other = max(worst_other, k - max(cands.values()))
    print("regime census on the grid h1 = 1 >= h2 = i/100, h12 = 1 + h2 j/100:", stats)
    print("worst gap of kappa over all three closed forms:", worst_other)
    print("example (1, 3/5, 13/10): blend =", blend(1, 0.6, 1.3), " kappa =", kappa(1, 0.6, 1.3),
          " closed =", max(R_priv(1, 0.6, 1.3), R_joint(1, 0.6, 1.3)))
