"""Exact-rational certificates for hierarchical repetition/majority relaying schemes
over a tandem of BSCs (information-velocity-bsc-tandem).

Scheme (all decisions hard): base link = BSC with crossover <= e0.  Level j takes
N_j (odd) copies of a level-(j-1) symbol through K_j consecutive level-(j-1)
segments (hard re-decision at every level-(j-1) boundary) and decides by majority.
Output crossover:  e_j = Maj_{N_j}( f_{K_j}(e_{j-1}) ),  f_K(e) = (1-(1-2e)^K)/2.
Excess delay per base hop:  G = sum_j (N_j - 1) * prod_{i<j} N_i / prod_{i<=j} K_i,
and a stationary tail (N,K) after J prefix levels contributes
(prod N_i / prod K_i) * (N-1)/(K-N).

Run:  python3 certify_hierarchical.py      (pure Python, fractions only, < 1 min)
"""
from fractions import Fraction as F
from math import comb, exp, sqrt, pi, erfc

def fK(e, K):
    return (1 - (1 - 2 * e) ** K) / 2

def maj(q, N):
    m = (N + 1) // 2
    return sum(comb(N, i) * q ** i * (1 - q) ** (N - i) for i in range(m, N + 1))

def round_up(x, den=10 ** 15):
    # rational upper bound with small denominator (monotonicity lets us replace e by any upper bound)
    n = -((-x.numerator * den) // x.denominator)
    return F(n, den)

def tail_ok(eJ, N, K):
    """Exact check that phi(e)=Maj_N(f_K(e)) < e for all e in (0, eJ].  phi is increasing on [0,1/2]."""
    m = (N + 1) // 2
    # crude region: phi(e) <= C(N,m) (K e)^m  <  e  iff  C(N,m) K^m e^(m-1) < 1
    # find b_min (rational) with C(N,m) K^m b_min^(m-1) < 1
    bmin = F(1, 10 ** 6)
    while comb(N, m) * K ** m * (bmin * 2) ** (m - 1) < 1 and bmin * 2 <= eJ:
        bmin *= 2
    assert comb(N, m) * K ** m * bmin ** (m - 1) < 1
    # geometric subdivision from eJ down to bmin: need phi(b_i) < b_{i+1}
    b = eJ
    steps = 0
    while b > bmin:
        pb = round_up(maj(fK(b, K), N))
        if not pb < b:
            return False, steps
        # next point: anything in (pb, b); take the midpoint-ish but not above b
        nb = round_up((pb + b) / 2)
        if nb >= b:
            return False, steps
        b = max(nb, bmin) if nb > bmin else bmin
        steps += 1
        if b == bmin:
            break
    return True, steps

def certify(e0, prefix, tail):
    e = F(e0)
    G = F(0)
    w = F(1)  # prod N / prod K so far
    for (N, K) in prefix:
        G += (N - 1) * w / K
        w = w * F(N, K)
        e = round_up(maj(fK(e, K), N))
    N, K = tail
    assert K > N
    ok, steps = tail_ok(e, N, K)
    assert ok, "tail check failed"
    G += w * F(N - 1, K - N)
    return G, e, steps

def x_lower(r, terms=8):
    # x(r) = -1/2 ln(1-2r) = sum_{i>=1} (2r)^i/(2i)  (all terms positive) -> partial sum is a lower bound
    return sum((2 * r) ** i / (2 * i) for i in range(1, terms + 1))

if __name__ == "__main__":
    # ---- codex reference scheme (H(6/625) <= 4/7) re-check
    G, eJ, st = certify(F(6, 625), [], (5, 12))
    print("codex stationary (5,12) at 6/625: G =", G, float(G), "tail steps", st)

    # ---- Low noise: slope bound  lim (1-v)/p <= G(r)/x(r)
    r = F(14, 625)
    G, eJ, st = certify(r, [(5, 5), (5, 12)], (5, 13))
    xl = x_lower(r)
    print("LOW: r =", r, " G =", G, "=", float(G), " x(r) >=", float(xl),
          " slope <=", float(G / xl), " (tail entry e =", float(eJ), ", steps", st, ")")
    assert G / xl < F(5857, 100)

    # ---- High noise: liminf v/delta^2 >= 1/(a (1 + G(e_t)))  for any e_t > Phi(-sqrt a)
    a = F(61, 10)
    t = sqrt(float(a))
    # upper bound on Phi(-t) via Sampford's (1953) Mills-ratio bound R(t) < 4/(3t+sqrt(t^2+8)),
    # cross-checked against double-precision erfc; e_t exceeds both with a >3% margin
    phi_up = exp(-float(a) / 2) / sqrt(2 * pi) * 4 / (3 * t + sqrt(t * t + 8))
    Phi_num = 0.5 * erfc(t / sqrt(2))
    e_t = F(6984323, 10 ** 9)
    assert phi_up < float(e_t) * 0.97 and Phi_num < phi_up
    G, eJ, st = certify(e_t, [(5, 16), (5, 12)], (5, 14))
    val = 1 / (a * (1 + G))
    print("HIGH: a =", a, " Phi(-sqrt a) =", Phi_num, " Mills upper", phi_up, " e_t =", float(e_t),
          " G =", float(G), " liminf v/delta^2 >=", val, "=", float(val), "(tail steps", st, ")")
    assert val == F(432, 3721) and val > F(116, 1000)
    print("codex high-noise constant 28/275 =", 28 / 275)
