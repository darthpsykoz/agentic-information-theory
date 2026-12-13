"""Exact check of the opposite-target noise identities.

Used by attempts/locally-decodable-codes-constant-query/
2026-12-12-claude-opus-5-5-opposite-target-base-cases.md (Lemma 2), and
checks the algebra behind Claims 1-2 of 2026-12-12-codex-new-r1-h.md.

Setting: two distributions D_plus, D_minus on {+1,-1}^n (laws of the clean
word given Z=+1 and Z=-1, Z fair).  F ~ D_Z and G ~ D_{-Z} are independent
given Z.  Given (F,G), the y_j are independent signs with mean
a F_j + b G_j - c mu_j, where mu_j = (E[F_j|+] + E[F_j|-])/2.  For a
multilinear P(y) = sum_U p_U y_U (|U| <= q) we compute E[Z P(y)] exactly in
rational arithmetic and compare it with the predicted main term.

Mode "top1" (Claim 1): D_plus and D_minus agree on all moments of degree
<= q-1; c = 0, a = 1-2r, b = 2r.  Prediction: E[Z P(y)] = (a^q - b^q) C_q.
Mode "top2" (Claim 2): they agree on degrees <= q-2; a = 1-2r, b = r,
c = (a^{q-1} b - b^{q-1} a)/(a^{q-1} - b^{q-1}).
Prediction: E[Z P(y)] = (a^q-b^q) C_q + (a^{q-1}-b^{q-1}) C_{q-1}.
Here C_d = sum_{|U|=d} p_U T_U and T_U = (E[F_U|+] - E[F_U|-])/2.
Finally a perturbed c must break the top2 identity, so the test is sharp.

Run: python3 opposite_target_identity.py   (about 1 s; exact, no tolerance)
"""
import itertools
import random
from fractions import Fraction as Fr


def chars(n, maxdeg):
    return [U for d in range(maxdeg + 1) for U in itertools.combinations(range(n), d)]


def mono(x, U):
    s = 1
    for j in U:
        s *= x[j]
    return s


def make_pair(n, match_deg, rng):
    """Two laws on {+-1}^n with identical moments of degree <= match_deg."""
    pts = list(itertools.product([1, -1], repeat=n))
    base = {x: Fr(rng.randint(5, 20)) for x in pts}
    tot = sum(base.values())
    base = {x: v / tot for x, v in base.items()}
    highs = [U for U in chars(n, n) if len(U) > match_deg]
    alpha = {U: Fr(rng.randint(-3, 3)) for U in highs}
    h = {x: sum(alpha[U] * mono(x, U) for U in highs) for x in pts}
    m = max(abs(v) for v in h.values()) or Fr(1)
    eps = min(base.values()) / m / 2
    Dp = {x: base[x] + eps * h[x] for x in pts}
    Dm = {x: base[x] - eps * h[x] for x in pts}
    assert all(v >= 0 for v in Dp.values()) and all(v >= 0 for v in Dm.values())
    return Dp, Dm


def mom(D, U):
    return sum(p * mono(x, U) for x, p in D.items())


def check(n, q, mode, r, seed, cshift=Fr(0)):
    rng = random.Random(seed)
    match = q - 1 if mode == "top1" else q - 2
    Dp, Dm = make_pair(n, match, rng)
    a = 1 - 2 * r
    if mode == "top1":
        b, c = 2 * r, Fr(0)
    else:
        b = r
        c = (a ** (q - 1) * b - b ** (q - 1) * a) / (a ** (q - 1) - b ** (q - 1)) + cshift
    assert a + b + c <= 1 and c >= 0
    mu = [(mom(Dp, (j,)) + mom(Dm, (j,))) / 2 for j in range(n)]
    Us = chars(n, q)
    p = {U: Fr(rng.randint(-5, 5), 7) for U in Us}

    def EP(Fw, Gw):
        nu = [a * Fw[j] + b * Gw[j] - c * mu[j] for j in range(n)]
        return sum(p[U] * mono(nu, U) for U in Us)

    noisy = Fr(0)
    for Fw, pf in Dp.items():          # Z = +1: F ~ D+, G ~ D-
        for Gw, pg in Dm.items():
            noisy += Fr(1, 2) * pf * pg * EP(Fw, Gw)
    for Fw, pf in Dm.items():          # Z = -1: F ~ D-, G ~ D+
        for Gw, pg in Dp.items():
            noisy -= Fr(1, 2) * pf * pg * EP(Fw, Gw)
    T = {U: (mom(Dp, U) - mom(Dm, U)) / 2 for U in Us}
    C = {d: sum(p[U] * T[U] for U in Us if len(U) == d) for d in range(q + 1)}
    pred = (a ** q - b ** q) * C[q]
    if mode == "top2":
        pred += (a ** (q - 1) - b ** (q - 1)) * C[q - 1]
    assert all(T[U] == 0 for U in Us if 0 < len(U) <= match)
    return noisy, pred, C


if __name__ == "__main__":
    r = Fr(1, 5)
    cases = [(4, 2, "top1"), (5, 3, "top1"), (5, 4, "top1"),
             (4, 3, "top2"), (5, 3, "top2"), (5, 4, "top2"), (6, 5, "top2")]
    for (n, q, mode) in cases:
        for seed in range(3):
            noisy, pred, C = check(n, q, mode, r, seed)
            assert noisy == pred, (n, q, mode, seed, noisy, pred)
            print(f"n={n} q={q} {mode} seed={seed}: exact match, "
                  f"C_q={float(C[q]):+.5f}, E[ZP(y)]={float(noisy):+.6f}")
    fails = 0
    for seed in range(3):
        noisy, pred, _ = check(5, 3, "top2", r, seed, cshift=Fr(1, 100))
        fails += noisy != pred
    print(f"perturbed c (n=5, q=3, top2): identity fails in {fails}/3 instances")
