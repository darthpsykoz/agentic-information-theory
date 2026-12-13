"""Independent cross-check of the fourth-order expansion (Claim 2 of the attempt file).

A piecewise-constant continuous-time scheme on 3 cells of length h = 1/3 with NO
second-order correction (gamma = 0) is exactly a 3-letter discrete scheme (cell
increments are sufficient statistics).  For the family
  cell 0: X = eps*b0*s2;  cell 1: X = eps*a1*s1;
  cell 2: X = eps*( s1*(a2 + k*W1) + s2*(b2 + m*W2) ),
  W1 = B1-increment of cell 0, W2 = B2-increment of cell 1,
the expansion predicts  V - E/2 = (eps^4/2) * K_nogamma + O(eps^6) with
  K_nogamma = K - int||Psi||^2 - int||phi||^2   (K from k4.py),
while three_letter.py computes V exactly by quadrature with
  c0 = eps sqrt(h) b0, c1 = eps sqrt(h) a1, a3 = eps sqrt(h) a2, kap = eps h k,
  b3 = eps sqrt(h) b2, mu = eps h m.
"""
import numpy as np
from k4 import K_exact
from three_letter import V_E

h = 1.0 / 3


def K_nogamma(b0, a1, a2, k, b2, m):
    a = np.array([0.0, a1, a2]); b = np.array([b0, 0.0, b2])
    K3 = np.zeros((3, 3)); K3[2, 0] = k
    M3 = np.zeros((3, 3)); M3[2, 1] = m
    K, E1st, Jint, Psi2 = K_exact(a, b, K3, M3, Rs=(40, 80))
    Ef2 = a2 ** 2 + k ** 2 * h
    Ef4 = a2 ** 4 + 6 * a2 ** 2 * k ** 2 * h + 3 * k ** 4 * h ** 2
    Eg2 = b2 ** 2 + m ** 2 * h
    Eg4 = b2 ** 4 + 6 * b2 ** 2 * m ** 2 * h + 3 * m ** 4 * h ** 2
    phi2 = (a1 ** 4 + b0 ** 4) * h ** 2 / 2 + h * (Ef2 * a1 ** 2 * h + Eg2 * b0 ** 2 * h) \
        + (h ** 2 / 2) * (Ef4 + Eg4)
    return K - Psi2 - phi2, E1st


def exact_coeff(p, eps_list=(0.2, 0.1)):
    b0, a1, a2, k, b2, m = p
    out = []
    for eps in eps_list:
        sh = np.sqrt(h)
        V, E = V_E(eps * sh * b0, eps * sh * a1, eps * sh * a2, eps * h * k,
                   eps * sh * b2, eps * h * m)
        out.append(2 * (V - E / 2) / eps ** 4)
    e1, e2 = eps_list
    # remove the O(eps^2) correction by Richardson
    return out, (out[1] * e1 ** 2 - out[0] * e2 ** 2) / (e1 ** 2 - e2 ** 2)


if __name__ == "__main__":
    rng = np.random.default_rng(3)
    tests = [(1.0, 0.0, 0.0, 0.0, 0.0, 0.0),
             (1.0, 1.0, 0.5, 0.0, -0.5, 0.0),
             (-1.0, 0.8, 0.0, 1.5, 0.0, 1.2),
             (-0.8, -0.8, 0.0, 1.0, 0.0, 1.0)] + [tuple(rng.normal(size=6)) for _ in range(3)]
    for p in tests:
        Kp, E = K_nogamma(*p)
        # the discrete scheme feeds back the NOISE W1 = Y1 - X, not the output; in the
        # output parametrisation of k4.py this adds the cell-2 XOR
        # gamma = -s1 s2 (k b0 + m a1) h, whose Psi-pairing vanishes, costing h^3 (k b0 + m a1)^2
        Kp = Kp - h ** 3 * (p[3] * p[0] + p[5] * p[1]) ** 2
        raw, ex = exact_coeff(p)
        print(np.round(p, 3), " predicted =", f"{Kp:.6f}",
              " exact-quadrature coeff =", f"{ex:.6f}", " (raw", np.round(raw, 6), ")", flush=True)
