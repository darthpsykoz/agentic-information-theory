"""Cross-check of the XOR (Psi) term of the fourth-order expansion against exact
quadrature for the 3-letter scheme
    X1 = c0*s2,  X2 = c1*s1 + zeta*s1*s2*Z11,  X3 = s1*kap*Z11 + s2*mu*Z22
(Z11, Z22 noises of receiver 1 at letter 1 and receiver 2 at letter 2).
Continuous-time dictionary (3 cells of length h=1/3, amplitude eps):
    c0 = eps sqrt(h) b0, c1 = eps sqrt(h) a1, kap = eps h k, mu = eps h m,
    zeta = eps^2 h z  (cell-1 XOR gamma = s1 s2 z W1, W1 = cell-0 increment of B1).
Prediction (attempt file, Claims 2-4 and Remark on noise- vs output-parametrisation):
    2(V-E/2)/eps^4 -> K_nogamma(b0,a1,0,k,0,m) - h^3 (k b0 + m a1)^2 + 2 z m k h^3 - z^2 h^2.
"""
import numpy as np
from three_letter import xq, wq, npdf, S
from crosscheck import K_nogamma, h


def g2pdf(x, y, vx, vy, cxy):
    det = vx * vy - cxy ** 2
    q = (vy * x * x - 2 * cxy * x * y + vx * y * y) / det
    return np.exp(-q / 2) / (2 * np.pi * np.sqrt(det))


def V_E(c0, c1, zeta, kap, mu):
    Z1, Z2, Z3 = np.meshgrid(xq, xq, xq, indexing='ij')
    W = wq[:, None, None] * wq[None, :, None] * wq[None, None, :]
    # receiver 1: own s1 (u), other s2 (o)
    def d1(u, y1, y2, y3):
        t = 0.0
        for o in S:
            z11 = y1 - c0 * o
            t = t + 0.5 * npdf(z11, 1) * npdf(y2 - c1 * u - zeta * u * o * z11, 1) \
                * npdf(y3 - u * kap * z11, 1 + mu ** 2)
        return t
    I1 = 0.0
    for u in S:
        for o in S:
            y1 = c0 * o + Z1
            y2 = c1 * u + zeta * u * o * Z1 + Z2
            y3 = u * kap * Z1 + np.sqrt(1 + mu ** 2) * Z3
            pu = d1(u, y1, y2, y3); pm = 0.5 * (d1(-1., y1, y2, y3) + d1(1., y1, y2, y3))
            I1 += 0.25 * np.sum(W * np.log(pu / pm))
    # receiver 2: own s2 (u), other s1 (o); unknown Z11, Z22, Z23
    def d2(u, y1, y2, y3):
        t = 0.0
        for o in S:
            vx = 1 + zeta ** 2
            vy = kap ** 2 + mu ** 2 + 1
            cxy = zeta * u * kap + u * mu
            t = t + 0.5 * npdf(y1 - c0 * u, 1) * g2pdf(y2 - c1 * o, y3, vx, vy, cxy)
        return t
    I2 = 0.0
    for u in S:
        for o in S:
            vx = 1 + zeta ** 2; vy = kap ** 2 + mu ** 2 + 1; cxy = zeta * u * kap + u * mu
            L = np.linalg.cholesky(np.array([[vx, cxy], [cxy, vy]]))
            y1 = c0 * u + Z1
            y2 = c1 * o + L[0, 0] * Z2
            y3 = L[1, 0] * Z2 + L[1, 1] * Z3
            pu = d2(u, y1, y2, y3); pm = 0.5 * (d2(-1., y1, y2, y3) + d2(1., y1, y2, y3))
            I2 += 0.25 * np.sum(W * np.log(pu / pm))
    E = c0 ** 2 + c1 ** 2 + zeta ** 2 + kap ** 2 + mu ** 2
    return I1 + I2, E


if __name__ == "__main__":
    for (b0, a1, k, m, z) in [(-0.8, -0.8, 1.0, 1.0, 0.0), (-0.8, -0.8, 1.0, 1.0, 1.0),
                              (-0.8, -0.8, 1.0, 1.0, -1.0), (0.5, 1.0, 1.5, -1.0, 2.0),
                              (0.0, 0.0, 1.0, 1.0, 1.0)]:
        Kp, _ = K_nogamma(b0, a1, 0.0, k, 0.0, m)
        pred = Kp - h ** 3 * (k * b0 + m * a1) ** 2 + 2 * z * m * k * h ** 3 - z ** 2 * h ** 2
        vals = []
        for eps in (0.2, 0.1):
            sh = np.sqrt(h)
            V, E = V_E(eps * sh * b0, eps * sh * a1, eps ** 2 * h * z, eps * h * k, eps * h * m)
            vals.append(2 * (V - E / 2) / eps ** 4)
        ex = (vals[1] * 0.04 - vals[0] * 0.01) / 0.03
        print((b0, a1, k, m, z), f"predicted {pred:.6f}  exact {ex:.6f}  raw {np.round(vals, 6)}",
              flush=True)
