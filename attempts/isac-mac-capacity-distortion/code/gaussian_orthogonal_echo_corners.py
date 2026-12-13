"""Endpoints of the exact region (Claim 1 of
attempts/isac-mac-capacity-distortion/2026-12-12-claude-opus-5-5-noncooperative-echo.md)
for the Gaussian orthogonal-echo ISAC MAC

    Y   = X1 + X2 + N,      N   ~ N(0,1)
    Z_k = h_k S X_k + N_k,  N_k ~ N(0,1),  S ~ N(0, sigma2) common, known at the receiver
    E[X_k^2] <= P_k,  squared-error distortion.

Per-input sensing cost c_k(x) = sigma2 / (1 + sigma2 h_k^2 x^2) (Gaussian MMSE).

Computes
  * D_k,min = c_k(sqrt(P_k))       (attained only by |X_k| = sqrt(P_k) a.s.)
  * D_k,G   = E c_k(X), X~N(0,P_k) (for D_k >= D_k,G the Cover-Wyner pentagon is the region)
  * the BPSK-input MAC rates at D_min (uniform BPSK, and a grid over the two biases)
Rates in bits. Differential entropies of Gaussian mixtures by Riemann sums on
[-40,40] with step 2e-4; Gaussian expectation by 200-point Gauss-Hermite.
Run: python3 gaussian_orthogonal_echo_corners.py   (about 1-2 minutes)
"""
import numpy as np

GRID = np.linspace(-40, 40, 400001)
H_NOISE = 0.5 * np.log2(2 * np.pi * np.e)


def mixture_entropy_bits(points, probs):
    dens = np.zeros_like(GRID)
    for a, p in zip(points, probs):
        dens += p * np.exp(-(GRID - a) ** 2 / 2) / np.sqrt(2 * np.pi)
    dx = GRID[1] - GRID[0]
    m = dens > 0
    return -np.sum(dens[m] * np.log2(dens[m])) * dx


def bpsk_mac(P1, P2, p1, p2):
    a, b = np.sqrt(P1), np.sqrt(P2)
    r1 = mixture_entropy_bits([a, -a], [p1, 1 - p1]) - H_NOISE  # I(X1;Y|X2)
    r2 = mixture_entropy_bits([b, -b], [p2, 1 - p2]) - H_NOISE  # I(X2;Y|X1)
    pts = [a + b, a - b, -a + b, -a - b]
    prs = [p1 * p2, p1 * (1 - p2), (1 - p1) * p2, (1 - p1) * (1 - p2)]
    rs = mixture_entropy_bits(pts, prs) - H_NOISE  # I(X1,X2;Y)
    return r1, r2, rs


def gauss_cost(P, sigma2, h2, n=200):
    x, w = np.polynomial.hermite_e.hermegauss(n)  # weight exp(-x^2/2)
    w = w / np.sqrt(2 * np.pi)
    return float(np.sum(w * sigma2 / (1 + sigma2 * h2 * P * x ** 2)))


def main():
    sigma2, h2 = 1.0, 1.0
    for PdB in [0, 10]:
        P = 10 ** (PdB / 10)
        dmin = sigma2 / (1 + sigma2 * h2 * P)
        dg = gauss_cost(P, sigma2, h2)
        r1, r2, rs = bpsk_mac(P, P, 0.5, 0.5)
        g1, gs = 0.5 * np.log2(1 + P), 0.5 * np.log2(1 + 2 * P)
        print(f"P={PdB} dB: D_min={dmin:.6f}  D_G={dg:.6f}  D_max={sigma2:.1f}")
        print(f"  uniform BPSK at D_min: R_k<={r1:.6f}, R1+R2<={rs:.6f}")
        print(f"  Gaussian pentagon (D>=D_G): R_k<={g1:.6f}, R1+R2<={gs:.6f}")
        best = (-1.0, None)
        for p1 in np.linspace(0.05, 0.95, 19):
            for p2 in np.linspace(0.05, 0.95, 19):
                s = bpsk_mac(P, P, p1, p2)[2]
                if s > best[0]:
                    best = (s, (round(p1, 2), round(p2, 2)))
        print(f"  grid max of BPSK sum rate over biases: {best[0]:.6f} at {best[1]}")


if __name__ == "__main__":
    main()
