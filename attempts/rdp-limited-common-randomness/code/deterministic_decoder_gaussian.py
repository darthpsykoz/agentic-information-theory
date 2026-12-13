"""Scalar Gaussian, squared error, (1/n) W2^2 perception, deterministic decoder.

Checks Claim 3 of 2026-12-12-claude-opus-5-5-deterministic-decoder.md:
  (a) the two-parameter lower bound
        L(m, v) = (s2 - m) + [ |sqrt(m) - sqrt(s2 - v)| - sqrt(P - v) ]_+^2,
        0 <= m <= s2*(1 - 2^{-2R}),  s2*2^{-2(R+Rc)} <= v <= P,
      is minimised at m = s2*a(R), v = s2*2^{-2(R+Rc)}  (brute-force grid);
  (b) the closed form D_det >= D_priv, where D_priv is the private-randomness
      answer of Qu-Chen-Yu-Xu (arXiv:2504.17236, eq. (83) with L = 1, minimised
      on a grid), with D_det -> unlimited-CR value as Rc -> infinity and
      D_det = D(R) when P >= s2 2^{-2R}.
Pure numpy; runs in a few seconds.  Usage: python3 deterministic_decoder_gaussian.py
"""
import numpy as np


def a(r):
    return 1.0 - 2.0 ** (-2.0 * r)


def D_det_closed(s2, R, Rc, P):
    b = s2 * 2.0 ** (-2.0 * (R + Rc))
    if P < b - 1e-15:
        return np.inf
    s = np.sqrt(s2)
    br = s * np.sqrt(a(R + Rc)) - s * np.sqrt(a(R)) - np.sqrt(max(P - b, 0.0))
    return s2 * 2.0 ** (-2.0 * R) + max(br, 0.0) ** 2


def D_det_grid(s2, R, Rc, P, N=1201):
    b = s2 * 2.0 ** (-2.0 * (R + Rc))
    if P < b:
        return np.inf
    m = np.linspace(0.0, s2 * a(R), N)[:, None]
    v = np.linspace(b, P, N)[None, :]
    L = (s2 - m) + np.maximum(np.abs(np.sqrt(m) - np.sqrt(s2 - v)) - np.sqrt(P - v), 0.0) ** 2
    return L.min()


def D_priv(s2, R, Rc, P, N=801):
    """Qu et al. (2025) eq. (83), L = 1, minimised over the grid r <= R, r' <= R + Rc."""
    r = np.linspace(0.0, R, N)[:, None]
    rp = np.linspace(0.0, R + Rc, N)[None, :]
    G = s2 * (2 - 2.0 ** (-2 * r) - 2 * np.sqrt(a(r) * a(rp)))
    val = s2 * 2.0 ** (-2 * r) + np.maximum(np.sqrt(np.maximum(G, 0)) - np.sqrt(P), 0.0) ** 2
    return val.min()


if __name__ == "__main__":
    s2 = 1.0
    worst = 0.0
    n_feasible = n_infeasible = 0
    for R in [0.1, 0.25, 0.5, 1.0, 1.5]:
        for Rc in [0.0, 0.25, 0.5, 1.0, 2.0]:
            for P in [0.02, 0.05, 0.1, 0.3]:
                c = D_det_closed(s2, R, Rc, P)
                g = D_det_grid(s2, R, Rc, P)
                if np.isfinite(c):
                    n_feasible += 1
                    worst = max(worst, abs(c - g))
                    assert c <= g + 1e-9, (R, Rc, P, c, g)
                else:
                    n_infeasible += 1
                    assert not np.isfinite(g)
                q = D_priv(s2, R, Rc, P)
                assert c >= q - 1e-6, (R, Rc, P, c, q)
    print(f"{n_feasible} feasible / {n_infeasible} infeasible test points")
    print(f"closed form vs grid: max |diff| = {worst:.2e} (grid >= closed form everywhere)")
    print("D_det >= D_priv on the whole test grid")
    print()
    print("P = 0.1, sigma^2 = 1:  D_det (deterministic decoder), D_priv (Qu et al.), D(R)")
    for R in [0.25, 0.5, 1.0, 1.5]:
        for Rc in [0.0, 0.5, 1.0, 3.0]:
            print(f"R={R:4.2f} Rc={Rc:4.2f}  D_det={D_det_closed(s2, R, Rc, 0.1):8.4f}"
                  f"  D_priv={D_priv(s2, R, Rc, 0.1):8.4f}  D(R)={2 ** (-2 * R):7.4f}")
    for R in [0.1, 0.5, 1.0]:
        u = 2 ** (-2 * R) + max(1 - np.sqrt(0.1) - np.sqrt(a(R)), 0) ** 2
        print(f"Rc=40, R={R}: D_det={D_det_closed(1.0, R, 40.0, 0.1):.6f}  unlimited-CR value={u:.6f}")
