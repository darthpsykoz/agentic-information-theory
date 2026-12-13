#!/usr/bin/env python3
"""Linear time-invariant amplify-forward on the symmetric two-relay line network.

Companion code for
  attempts/gaussian-line-relay-network/2026-12-12-claude-opus-5-5-pooled-converses.md

Relay k forwards a strictly causal FIR filter of its observation:
  X1[t] = sum_{d=1..L} b1[d] Y1[t-d],   X2[t] = sum_{d=1..L} b2[d] Y2[t-d].
The end-to-end channel is a Gaussian ISI channel X0 -> Y3 with coloured noise; with an i.i.d.
unit-power Gaussian source (no water-filling, which can only help) the achievable rate is
  (1/2pi) int_0^{2pi} 0.5 log(1 + |H(w)|^2 / N(w)) dw   [nats/use].
Relay powers are computed exactly from the frequency responses (Parseval).
Run:  python3 af_lti.py
"""
import numpy as np
from scipy.optimize import minimize

W = np.linspace(0, 2 * np.pi, 4096, endpoint=False)


def rate(params, a, s, L):
    b1, b2 = params[:L], params[L:2 * L]
    E = np.exp(-1j * np.outer(W, np.arange(1, L + 1)))
    F1, F2 = E @ b1, E @ b2                      # strictly causal relay filters
    ra, rs = np.sqrt(a), np.sqrt(s)
    # transfer functions from X0, Z1, Z2 to the relay inputs and to Y3
    X1_x0, X1_z1 = F1 * ra, F1
    Y2_x0, Y2_z1, Y2_z2 = rs + ra * X1_x0, ra * X1_z1, np.ones_like(F1)
    X2_x0, X2_z1, X2_z2 = F2 * Y2_x0, F2 * Y2_z1, F2 * Y2_z2
    H = rs + rs * X1_x0 + ra * X2_x0
    N = np.abs(rs * X1_z1 + ra * X2_z1) ** 2 + np.abs(ra * X2_z2) ** 2 + 1.0
    p1 = np.mean(np.abs(X1_x0) ** 2 + np.abs(X1_z1) ** 2)
    p2 = np.mean(np.abs(X2_x0) ** 2 + np.abs(X2_z1) ** 2 + np.abs(X2_z2) ** 2)
    R = np.mean(0.5 * np.log1p(np.abs(H) ** 2 / N))
    return R, p1, p2


def best_af(a, s, L=2, starts=40, seed=0):
    rng = np.random.default_rng(seed)

    def obj(x):
        R, p1, p2 = rate(x, a, s, L)
        return -R + 1e3 * (max(0, p1 - 1) + max(0, p2 - 1))

    best = (0, None)
    for _ in range(starts):
        r = minimize(obj, rng.normal(size=2 * L) * 0.5, method="Nelder-Mead",
                     options=dict(maxiter=20000, xatol=1e-10, fatol=1e-13))
        R, p1, p2 = rate(r.x, a, s, L)
        if p1 <= 1 + 1e-9 and p2 <= 1 + 1e-9 and R > best[0]:
            best = (R, r.x)
    return best


if __name__ == "__main__":
    for L in (1, 2, 3):
        R, x = best_af(1, 1, L)
        print(f"a=s=1, FIR length {L}: AF rate {R / np.log(2):.6f} bits, taps {np.round(x, 4)}")
