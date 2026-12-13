"""Exact certification of the window-k dual upper bound (Claim 1 of the attempt).

Input: an .npz from smooth_dual.py (k, z = [theta, h]).  Floats are used only to PROPOSE
integers; every inequality is then checked exactly:
  * code lengths L(y^k) = ell(y^k) * D are integers; the Kraft inequality
    2^(-L0/D) + 2^(-L1/D) <= 1 for every context y^{k-1} is checked with Python's decimal
    module (exp and ln are correctly rounded per the General Decimal Arithmetic spec) at
    60 digits, requiring a margin of 1e-40;
  * 2^k * D * g_L(b,x^k) is computed exactly in int64 (dyadic channel probabilities);
  * the potential H = round(h * 2^k * D) is an integer vector;
  * the bound rho <= max_i [2R_i + 2E H(sigma'_i) - 2H(sigma_i)] / (2 * 2^k * D) is an
    exact rational; int64 overflow is excluded by explicit a-priori magnitude checks.
Usage: python3 certify_dual.py sol.npz [D]
"""
import sys
from fractions import Fraction
from decimal import Decimal, getcontext
import numpy as np
from window_dual import channel_backward, mismatch

getcontext().prec = 60


def kraft_ok(L, D):
    ln2 = Decimal(2).ln()
    Dd = Decimal(D)
    cache = {}

    def two_pow_neg(a):
        a = int(a)
        if a not in cache:
            cache[a] = (-(Decimal(a) / Dd) * ln2).exp()
        return cache[a]

    worst = Decimal(0)
    P = L.reshape(-1, 2)
    for a, b in P:
        s = two_pow_neg(a) + two_pow_neg(b)
        if s > worst:
            worst = s
    return worst <= 1 - Decimal('1e-40'), worst


def certify(path, D=10**9, slack=8):
    W = np.load(path)
    k = int(W['k'])
    z = W['z']
    n = 1 << k
    theta, h = z[:n], z[n:]
    t = theta.reshape(-1, 2)
    t = t - t.max(1, keepdims=True)
    lse = np.log(np.exp(t).sum(1, keepdims=True))
    ell = (-(t - lse) / np.log(2.0)).reshape(-1)
    ell = np.minimum(ell, 60.0)          # cap: the paired length is then ~0, Kraft still checked
    L = (np.ceil(ell * D) + slack).astype(np.int64)
    ok, worst = kraft_ok(L, D)
    assert ok, f"Kraft fails: {worst}"
    # overflow guards (all quantities as Python ints)
    maxL = int(L.max())
    assert maxL * (1 << k) * 4 < 2**62
    B0 = channel_backward(L, k)          # = 2^k * g * D, exact
    assert B0.dtype == np.int64
    scale = (1 << k) * D
    mis = mismatch(k).astype(np.int64)
    R = B0 - scale * mis
    H = np.round(h * scale).astype(np.int64)
    H -= H.min()
    assert int(H.max()) * 4 < 2**62 and int(np.abs(R).max()) * 4 < 2**62
    M = n // 2
    Hm = H.reshape(2, M)
    EH2 = np.empty((2, 2, M), dtype=np.int64)
    EH2[0, 0] = 2 * Hm[0]
    EH2[1, 1] = 2 * Hm[1]
    EH2[0, 1] = Hm[0] + Hm[1]
    EH2[1, 0] = Hm[0] + Hm[1]
    val = 2 * R + EH2.reshape(-1) - 2 * np.repeat(H, 2)
    top = int(val.max())
    bound = Fraction(top, 2 * scale)
    return k, bound, float(worst)


if __name__ == '__main__':
    D = int(sys.argv[2]) if len(sys.argv) > 2 else 10**9
    k, b, w = certify(sys.argv[1], D)
    num = b.numerator; den = b.denominator
    # decimal upper rounding to 10 digits
    up = -((-num * 10**10) // den)
    print(f"k={k}: C_TD <= {b} <= {up}e-10   (max Kraft sum {w:.15f})")
