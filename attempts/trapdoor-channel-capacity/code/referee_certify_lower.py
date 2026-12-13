"""Independent referee certification of the Markov-input lower bound on the trapdoor capacity.

Written from scratch by the referee; reads only inputs.json (dyadic transition numerators).

Bound (re-derived in the referee attempt file):  for the stationary joint chain
Z_t = (C_t, S_t) (C_t = last m inputs, S_t = ball) driven by an order-m Markov input,
    C_TD >= H(Y_n | Y^{n-1}, Z_0) - P(S_{t-1} != X_t)      for every n >= 1.

Rigour:
  * stationary law pi and mismatch rate: exact rationals (Fractions), pi P = pi verified exactly;
  * H(Y_n | Y^{n-1}, Z_0 = z) = sum_{y^{n-1}} phi(B0, B1), with B_j = P(y^{n-1} j | z) and
    phi(a, b) = a log2((a+b)/a) + b log2((a+b)/b).  phi is nondecreasing in each argument,
    so it suffices to have rigorous LOWER bounds on B0, B1;
  * forward filter in float64 with every + and * rounded outward-down (np.nextafter towards 0
    after a round-to-nearest IEEE op is a valid lower bound);
  * log2 enclosures without libm: frexp (exact) + a 2^12-entry table of log2(m_i) whose
    enclosures are computed with Python integers (atanh series with tail bound) + the
    two-sided Taylor bound  d - d^2/2 <= ln(1+d) <= d - d^2/2 + d^3/3  (0 <= d), all outward;
  * per-z sums by math.fsum (correctly rounded) then one step down; the final combination
    sum_z pi(z) H_lo(z) - mis is an exact Fraction.
Only assumption: IEEE-754 binary64 round-to-nearest for +, *, / (numpy elementwise ufuncs),
and exactness of frexp/ldexp/floor.

Usage: python3 referee_certify_lower.py inputs.json order n [--float]  (--float: plain float64,
for comparison only, not a certificate)
"""
import sys, json, math, signal, time
from fractions import Fraction as Fr
import numpy as np

signal.alarm(int(sys.argv[sys.argv.index('--alarm') + 1]) if '--alarm' in sys.argv else 7200)

INF = np.inf


def dn(x):
    return np.nextafter(x, 0.0)          # all quantities here are >= 0


def dn_signed(x):
    return np.nextafter(x, -INF)


def up(x):
    return np.nextafter(x, INF)


# ---------------- rigorous log2 ----------------
PREC = 200
ONE = 1 << PREC


def atanh_sum_bounds(a, b):
    """For 0 <= a/b <= 1/3: integer bounds [lo, hi] on 2^PREC * atanh(a/b)."""
    s = 0; J = 0
    num = a; den = b
    while True:
        t = (ONE * num) // (den * (2 * J + 1))
        if t == 0 and J > 4:
            break
        s += t; J += 1
        num *= a * a; den *= b * b
    # tail <= (a/b)^(2J+1) * 9/8 ; floors lose < J
    tail = (ONE * num * 9) // (den * 8) + 1
    return s, s + J + tail


def ln2_bounds():
    lo, hi = atanh_sum_bounds(1, 3)
    return 2 * lo, 2 * hi


LN2_LO, LN2_HI = ln2_bounds()
K = 12
NT = 1 << K
# m_i = 0.5 + i / 2^(K+1) = (2^K + i) / 2^(K+1),  i = 0..2^K-1
TAB_LO = np.empty(NT); TAB_HI = np.empty(NT)
for i in range(NT):
    j = NT + i                     # m_i = j / 2^(K+1)
    J2 = 2 * NT
    # ln m_i = -2 atanh((J2 - j)/(J2 + j))  (ratio in [0, 1/3])
    lo, hi = atanh_sum_bounds(J2 - j, J2 + j)
    lnlo, lnhi = -2 * hi, -2 * lo          # bounds on 2^PREC ln m_i  (<= 0)
    # log2 = ln / ln2 ; ln <= 0 so lower uses ln2_lo, upper uses ln2_hi
    l2lo = Fr(lnlo, LN2_LO) if lnlo < 0 else Fr(0)
    l2hi = Fr(lnhi, LN2_HI) if lnhi < 0 else Fr(0)
    TAB_LO[i] = np.nextafter(float(l2lo), -INF)
    TAB_HI[i] = np.nextafter(float(l2hi), INF)
INV_LN2_LO = np.nextafter(float(Fr(ONE, LN2_HI)), -INF)
INV_LN2_HI = np.nextafter(float(Fr(ONE, LN2_LO)), INF)
assert TAB_LO[0] <= -1 <= TAB_HI[0]


def log2_bounds(v):
    """v: float64 array, v > 0.  Returns (lo, hi) with lo <= log2(v) <= hi."""
    m, e = np.frexp(v)                                 # v = m 2^e, m in [0.5,1), exact
    i = np.floor((m - 0.5) * (2 * NT)).astype(np.int64)  # exact
    i = np.minimum(i, NT - 1)
    mi = 0.5 + i / (2.0 * NT)                          # exact (dyadic, few bits)
    num = m - mi                                       # exact (Sterbenz)
    q = num / mi
    dlo = dn(q); dhi = up(q)                           # d = num/mi in [dlo, dhi], 0 <= d < 2^-K
    dlo = np.maximum(dlo, 0.0)
    # ln(1+d) >= d - d^2/2 ;  ln(1+d) <= d - d^2/2 + d^3/3 <= dhi - dlo^2/2 + dhi^3/3
    sq_hi = up(up(dhi * dhi) * 0.5)
    ln_lo = dn_signed(dlo - sq_hi)
    sq_lo = dn(dn(dlo * dlo) * 0.5)
    cube_hi = up(up(up(dhi * dhi) * dhi) / 3.0)
    ln_hi = up(up(dhi - sq_lo) + cube_hi)
    ln_lo = np.maximum(ln_lo, 0.0)                      # ln(1+d) >= 0 for d >= 0
    l2_lo = dn_signed(ln_lo * INV_LN2_LO)
    l2_hi = up(ln_hi * INV_LN2_HI)
    ef = e.astype(np.float64)
    lo = dn_signed(dn_signed(ef + TAB_LO[i]) + l2_lo)
    hi = up(up(ef + TAB_HI[i]) + l2_hi)
    return lo, hi


def phi_lower(B0, B1):
    """Rigorous lower bound on sum of phi(B0,B1) where B0,B1 are exact float arrays (>= 0)."""
    A = dn(B0 + B1)
    pos = A > 0
    B0 = B0[pos]; B1 = B1[pos]; A = A[pos]
    lA, _ = log2_bounds(A)
    tot = []
    for B in (B0, B1):
        nz = B > 0
        Bz = B[nz]
        _, lB = log2_bounds(Bz)
        diff = np.maximum(dn_signed(lA[nz] - lB), 0.0)   # true log2(A/B) >= 0
        tot.append(dn(Bz * diff))
    s = float(np.nextafter(math.fsum(tot[0].tolist()), 0.0))
    s2 = float(np.nextafter(math.fsum(tot[1].tolist()), 0.0))
    return Fr(s) + Fr(s2)


# ---------------- model ----------------
def load(path, m):
    d = json.load(open(path))
    den = d['denominator']
    num = d[f'order{m}']
    assert den == 1 << 20 and len(num) == 1 << m
    assert all(0 <= v <= den for v in num)
    return num, den


def exact_stationary(num, den, m):
    """Exact stationary law of Z = (c, s) (index 2c+s) and exact mismatch rate."""
    nc = 1 << m; N = 2 * nc
    p1 = [Fr(v, den) for v in num]
    rows = [dict() for _ in range(N)]      # sparse transition matrix
    for c in range(nc):
        for s in range(2):
            z = 2 * c + s
            for x in range(2):
                px = p1[c] if x else 1 - p1[c]
                if px == 0:
                    continue
                c2 = ((c << 1) | x) & (nc - 1)
                if s == x:
                    targets = [(2 * c2 + x, px)]
                else:
                    targets = [(2 * c2 + x, px / 2), (2 * c2 + s, px / 2)]
                for z2, w in targets:
                    rows[z][z2] = rows[z].get(z2, 0) + w
    # solve pi (P - I) = 0 with sum pi = 1 : unknown pi, equations columns of (P - I)
    # Build A = (P - I)^T with last row replaced by ones; sparse Gauss-Jordan in Fractions.
    A = [dict() for _ in range(N)]
    for z in range(N):
        for z2, w in rows[z].items():
            A[z2][z] = A[z2].get(z, 0) + w
        A[z][z] = A[z].get(z, 0) - 1
    A[N - 1] = {j: Fr(1) for j in range(N)}
    rhs = [Fr(0)] * (N - 1) + [Fr(1)]
    for col in range(N):
        piv = None
        for r in range(col, N):
            if A[r].get(col, 0) != 0:
                piv = r; break
        if piv is None:
            raise RuntimeError('singular (reducible chain): stationary law not unique')
        A[col], A[piv] = A[piv], A[col]; rhs[col], rhs[piv] = rhs[piv], rhs[col]
        inv = Fr(1) / A[col][col]
        A[col] = {j: v * inv for j, v in A[col].items() if v != 0}
        rhs[col] *= inv
        for r in range(N):
            if r != col and A[r].get(col, 0) != 0:
                f = A[r][col]
                for j, v in A[col].items():
                    nv = A[r].get(j, 0) - f * v
                    if nv == 0:
                        A[r].pop(j, None)
                    else:
                        A[r][j] = nv
                rhs[r] -= f * rhs[col]
    pi = rhs
    assert sum(pi) == 1 and all(p >= 0 for p in pi), [float(p) for p in pi]
    for z2 in range(N):
        assert sum(pi[z] * rows[z].get(z2, 0) for z in range(N)) == pi[z2]
    mis = sum(pi[2 * c + s] * (p1[c] if s == 0 else 1 - p1[c]) for c in range(nc) for s in range(2))
    return pi, mis


class Filter:
    def __init__(self, num, den, m, rigorous=True):
        self.m = m; self.nc = 1 << m
        p1 = np.array(num, dtype=np.float64) / den        # exact (dyadic)
        self.P = np.stack([1 - p1, p1], 1)                 # exact
        self.rig = rigorous

    def step(self, A):
        """A: (M, nc, 2) lower bounds on alpha(y^t, c, s).  Returns (2, M, nc, 2) indexed by y."""
        nc = self.nc; h = nc // 2; M = A.shape[0]
        A4 = A.reshape(M, 2, h, 2)                     # (M, top, low, s)
        out = np.zeros((2, M, h, 2, 2))                # (y, M, low, x, s')
        rig = self.rig
        for x in (0, 1):
            px = self.P[:, x].reshape(2, h)            # (top, low)
            t0 = A4[:, 0] * px[0][None, :, None]
            t1 = A4[:, 1] * px[1][None, :, None]
            if rig:
                W = dn(dn(t0) + dn(t1))                # (M, low, s)
                half = dn(W[:, :, 1 - x] * 0.5)
            else:
                W = t0 + t1; half = W[:, :, 1 - x] * 0.5
            out[x][:, :, x, x] = W[:, :, x]            # s = x: y = x, s' = x
            out[1 - x][:, :, x, x] = half              # s != x: y = s, ball x stays
            out[x][:, :, x, 1 - x] = half              # s != x: y = x, ball s stays
        return out.reshape(2, M, nc, 2)

    def total(self, A):
        """Lower bound on sum over states (last two axes), pairwise with outward rounding."""
        T = A.reshape(A.shape[:-2] + (-1,))
        while T.shape[-1] > 1:
            T = T.reshape(T.shape[:-1] + (T.shape[-1] // 2, 2))
            T = dn(T[..., 0] + T[..., 1]) if self.rig else T[..., 0] + T[..., 1]
        return T[..., 0]


def cond_entropy_lower(F, z, n, d0=None, chunk_target=1 << 22):
    nc = F.nc
    A = np.zeros((1, nc, 2)); A[0, z >> 1, z & 1] = 1.0
    if d0 is None:
        d0 = max(0, n - 1 - 13)
    for t in range(min(d0, n - 1)):
        A = F.step(A).reshape(-1, nc, 2)
    d0 = min(d0, n - 1)
    tot = Fr(0)
    per = 1 << (n - 1 - d0)
    cs = max(1, chunk_target // (per * 2 * nc))
    for i in range(0, A.shape[0], cs):
        B = A[i:i + cs]
        for t in range(d0, n - 1):
            B = F.step(B).reshape(-1, nc, 2)
        last = F.step(B)                               # (2, M, nc, 2)
        B0 = F.total(last[0]); B1 = F.total(last[1])
        if F.rig:
            tot += phi_lower(B0, B1)
        else:
            Asum = B0 + B1
            with np.errstate(divide='ignore', invalid='ignore'):
                t0 = np.where(B0 > 0, B0 * np.log2(Asum / np.where(B0 > 0, B0, 1)), 0)
                t1 = np.where(B1 > 0, B1 * np.log2(Asum / np.where(B1 > 0, B1, 1)), 0)
            tot += Fr(float(t0.sum() + t1.sum()))
    return tot


def main():
    path, m, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rig = '--float' not in sys.argv
    num, den = load(path, m)
    nc = 1 << m; mask = nc - 1
    sym = all(num[c] + num[c ^ mask] == den for c in range(nc))
    t0 = time.time()
    pi, mis = exact_stationary(num, den, m)
    t1 = time.time()
    print(f"order {m}, n={n}, rigorous={rig}, complement-symmetric={sym}; exact pi in {t1-t0:.1f}s; "
          f"mismatch = {float(mis):.12f}; #z with pi>0: {sum(1 for p in pi if p > 0)}", flush=True)
    if sym:
        for c in range(nc):
            for s in range(2):
                assert pi[2 * c + s] == pi[2 * (c ^ mask) + 1 - s]
    F = Filter(num, den, m, rig)
    H = Fr(0)
    done = {}
    for z in range(2 * nc):
        if pi[z] == 0:
            continue
        c, s = z >> 1, z & 1
        zbar = 2 * (c ^ mask) + (1 - s)
        if sym and zbar in done:
            hz = done[zbar]                 # complement symmetry of channel + input law
        else:
            hz = cond_entropy_lower(F, z, n)
        done[z] = hz
        H += pi[z] * hz
    lb = H - mis
    t2 = time.time()
    lbd = lb.numerator * 10**10 // lb.denominator      # round DOWN to 10 digits
    print(f"  H(Y_n|Y^(n-1),Z_0) >= {float(H):.12f};  C_TD >= {lbd}e-10   ({t2-t1:.0f}s)", flush=True)


if __name__ == '__main__':
    main()
