"""Gaussian source broadcast with bandwidth compression (b < 1), two receivers.

Evaluates, for given (b, P, N1, N2):
  (i)   the outer bound of attempts/gaussian-source-broadcast-bandwidth-mismatch/
        2026-12-12-codex-new-r1-g.md, Claim 1 (sup over a grid of (r, u) plus
        coordinate refinement; any (r, u) gives a valid bound, so the grid search
        can only under-report the bound's strength);
  (ii)  the point-to-point corner (d1, d2);
  (iii) two baseline inner bounds and their time-sharing hull:
        - separation: Gaussian successive refinement + superposition;
        - HDA family: n of the k source components sent uncoded (power Pa), the
          other k-n components sent by two-layer superposition digital coding
          (powers P2 weak layer, P1 strong layer), analog part treated as noise.

Pure Python (math only).
Usage: python3 gsb_compression_bounds.py [b P N1 N2]
Default instance: b=1/2, P=3, N1=1, N2=16/3 (the example of the codex attempt).
"""
import math
import sys


def make(b, P, N1, N2):
    d1 = (1 + P / N1) ** (-b)
    d2 = (1 + P / N2) ** (-b)
    w = (P + N1) / (N2 - N1)
    c = P / (P + N1)
    return dict(b=b, P=P, N1=N1, N2=N2, d1=d1, d2=d2, w=w, c=c,
                d=lambda r: (1 - c * r / (1 + r)) ** b)


def xpm(D, dd, b, sign):
    """sign=+1: max x, sign=-1: min x, over x,y>0 with
    b x + (1-b) y <= D and x^b y^(1-b) >= dd  (requires D >= dd)."""
    if D <= dd:
        return D
    f = lambda x: (b * math.log(x) + (1 - b) * math.log((D - b * x) / (1 - b))
                   - math.log(dd))
    if sign > 0:
        lo, hi = D, D / b * (1 - 1e-15)
    else:
        lo, hi = D, 1e-300
    for _ in range(200):
        mid = 0.5 * (lo + hi) if sign > 0 else math.sqrt(lo * hi)
        if f(mid) >= 0:
            lo = mid
        else:
            hi = mid
    return lo


def codex_gap(m, D1, D2, r, u):
    """RHS - LHS of Claim 1 of the codex attempt; negative => (D1, D2) excluded."""
    b, w, d1, d2 = m['b'], m['w'], m['d1'], m['d2']
    delta = math.log(D1 / d1)
    lhs = (1 + r) * (m['d'](r) / (1 + u) - D2)
    K = b * (xpm(D2, d2 / (1 + u), b, +1) - xpm(D1, d1 / (1 + u), b, -1))
    rad = 0.0 if delta <= 0 else math.sqrt((w - r) * (1 + w) / math.log1p(u / delta))
    return (w - r) * K + rad - lhs


def codex_threshold(m, D1, r, u):
    """Smallest D2 in [d2, 1] allowed by Claim 1 at fixed (r, u)."""
    lo, hi = m['d2'], 1.0
    if codex_gap(m, D1, lo, r, u) >= 0:
        return lo
    if codex_gap(m, D1, hi, r, u) < 0:
        return hi
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if codex_gap(m, D1, mid, r, u) >= 0:
            hi = mid
        else:
            lo = mid
    return hi


def codex_D2min(m, D1, nr=60, nu=60):
    w = m['w']
    best, arg = m['d2'], None
    us = [10 ** (-8 + 9 * j / (nu - 1)) for j in range(nu)]
    for i in range(nr):
        r = w * i / nr
        for u in us:
            t = codex_threshold(m, D1, r, u)
            if t > best:
                best, arg = t, (r, u)
    if arg is None:
        return best, arg
    r, u = arg
    hr, hu = w / nr, 0.3
    for _ in range(60):
        improved = False
        for rr, uu in [(r + hr, u), (r - hr, u), (r, u * math.exp(hu)), (r, u * math.exp(-hu))]:
            if 0 <= rr < w and uu > 0:
                t = codex_threshold(m, D1, rr, uu)
                if t > best:
                    best, r, u, improved = t, rr, uu, True
        if not improved:
            hr /= 2
            hu /= 2
    return best, (r, u)


def ode_slice(m, u=0.0, D1=None, N=2000, r=0.0):
    """mu_{r,u}(w) of Claim 2 of the claude-opus-5-5 attempt (RK4, N steps on [r,w]):
    mu' = -b [x_+(max(mu, d(s)/(1+u)), d(s)/(1+u)) - x_-(D1, d1/(1+u))] / (1+s),
    mu(r) = d(r)/(1+u).  With u=0, D1=d1, r=0 this is the strong-optimal slice bound."""
    b, w, d1 = m['b'], m['w'], m['d1']
    D1 = d1 if D1 is None else D1
    xi = xpm(D1, d1 / (1 + u), b, -1)

    def F(s, mu):
        dd = m['d'](s) / (1 + u)
        return -b * (xpm(max(mu, dd), dd, b, +1) - xi) / (1 + s)
    mu, h = m['d'](r) / (1 + u), (w - r) / N
    for i in range(N):
        s = r + i * h
        k1 = F(s, mu)
        k2 = F(s + h / 2, mu + h / 2 * k1)
        k3 = F(s + h / 2, mu + h / 2 * k2)
        k4 = F(s + h, mu + h * k3)
        mu += h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
    return mu


def log10_delta_max_ode(m, us=None):
    """largest log10(delta), delta = log(D1/d1), at which Claim 2's robust form still
    excludes some D2 > d2:  need sqrt((1+w)(w-r)/log(1+u/delta))/(1+r) < mu_{r,u}(w) - d2."""
    w, d2 = m['w'], m['d2']
    us = us or [10 ** (-6 + j * 0.25) for j in range(25)]
    best = -float('inf')
    for i in range(20):
        r = w * i / 20
        for u in us:
            gap = ode_slice(m, u=u, N=200, r=r) - d2
            if gap <= 0:
                continue
            L = (1 + w) * (w - r) / ((1 + r) * gap) ** 2    # need log(1+u/delta) > L
            best = max(best, math.log10(u) - L / math.log(10))   # delta < u e^{-L}, leading order
    return best


def log10_delta_max_codex(m, nr=40, nu=30):
    """same for Claim 1 of the codex attempt, at D2 = d2 (Lambda = slack at delta -> 0)."""
    b, w, d1, d2 = m['b'], m['w'], m['d1'], m['d2']
    best = -float('inf')
    for i in range(nr):
        r = w * i / nr
        for j in range(nu):
            u = 10 ** (-8 + 9 * j / (nu - 1))
            K = b * (xpm(d2, d2 / (1 + u), b, +1) - xpm(d1, d1 / (1 + u), b, -1))
            lam = (1 + r) * (m['d'](r) / (1 + u) - d2) - (w - r) * K
            if lam <= 0:
                continue
            L = (w - r) * (1 + w) / lam ** 2
            best = max(best, math.log10(u) - L / math.log(10))
    return best


def separation(m, alpha):
    b, P, N1, N2 = m['b'], m['P'], m['N1'], m['N2']
    D2 = ((alpha * P + N2) / (P + N2)) ** b
    D1 = D2 * (N1 / (alpha * P + N1)) ** b
    return D1, D2


def hda(m, Pa, P1, P2):
    b, N1, N2 = m['b'], m['N1'], m['N2']
    R2 = 0.5 * math.log(1 + P2 / (Pa + P1 + N2))   # nats / channel use, both decode
    R1 = 0.5 * math.log(1 + P1 / (Pa + N1))        # strong-only layer
    k = b / (1 - b)                                 # channel uses per S_B sample
    DB2 = math.exp(-2 * k * R2)
    DB1 = math.exp(-2 * k * (R1 + R2))
    DA2 = (P1 + N2) / (Pa + P1 + N2)                # LMMSE, X1 treated as noise
    DA1 = N1 / (Pa + N1)
    return b * DA1 + (1 - b) * DB1, b * DA2 + (1 - b) * DB2


def inner_points(m, n=200):
    P = m['P']
    pts = [separation(m, a / n) for a in range(n + 1)]
    for i in range(n + 1):
        for j in range(n + 1 - i):
            Pa, P1 = P * i / n, P * j / n
            pts.append(hda(m, Pa, P1, max(P - Pa - P1, 0.0)))
    pts += [hda_strong_opt(m), hda_weak_opt(m)]
    return pts


def hda_strong_opt(m):
    """HDA point with D1 = d1 exactly: Pa = N1((1+P/N1)^b - 1), P1 = P - Pa, P2 = 0."""
    b, P, N1 = m['b'], m['P'], m['N1']
    Pa = N1 * ((1 + P / N1) ** b - 1)
    return hda(m, Pa, P - Pa, 0.0)


def hda_weak_opt(m):
    """HDA point with D2 = d2 exactly: Pa = N2((1+P/N2)^b - 1), P2 = P - Pa, P1 = 0."""
    b, P, N2 = m['b'], m['P'], m['N2']
    Pa = N2 * ((1 + P / N2) ** b - 1)
    return hda(m, Pa, 0.0, P - Pa)


def hull_D2(pts, D1):
    """min D2 over time-sharing of two baseline points with D1-coordinate average <= D1."""
    pts = sorted(pts)
    pareto, cur = [], float('inf')
    for p in pts:
        if p[1] < cur:
            pareto.append(p)
            cur = p[1]
    L = [p for p in pareto if p[0] <= D1]
    R = [p for p in pareto if p[0] > D1]
    best = min((p[1] for p in L), default=1.0)
    for p in L:
        for q in R:
            lam = (q[0] - D1) / (q[0] - p[0])
            best = min(best, lam * p[1] + (1 - lam) * q[1])
    return best


if __name__ == '__main__':
    b, P, N1, N2 = 0.5, 3.0, 1.0, 16.0 / 3.0
    if len(sys.argv) == 5:
        b, P, N1, N2 = map(float, sys.argv[1:])
    m = make(b, P, N1, N2)
    print(f"b={b} P={P} N1={N1} N2={N2}: d1={m['d1']:.6f} d2={m['d2']:.6f} w={m['w']:.6f}")
    so, wo = hda_strong_opt(m), hda_weak_opt(m)
    print(f"strong-optimal slice D1=d1: outer D2 >= codex {codex_D2min(m, m['d1'])[0]:.6f}, "
          f"ODE {ode_slice(m):.6f} (N=2000) / {ode_slice(m, N=8000):.6f} (N=8000); "
          f"inner HDA D2 = {so[1]:.6f} (D1 = {so[0]:.6f})")
    print(f"weak-optimal slice D2=d2: inner HDA D1 = {wo[0]:.6f} (D2 = {wo[1]:.6f}); "
          f"outer: trivial D1 >= d1 up to the thin neighbourhood below")
    print(f"log10 of largest delta=log(D1/d1) with any exclusion: codex Claim 1 "
          f"{log10_delta_max_codex(m):.1f}, ODE bound {log10_delta_max_ode(m):.1f}")
    pts = inner_points(m)
    print("  D1      outer D2 (codex Claim 1)  argmax (r,u)          inner D2 (baselines)")
    for f in [1.0, 1.0001, 1.001, 1.01, 1.03, 1.06, 1.1, 1.2, 1.3, 1.4, 1.6]:
        D1 = m['d1'] * f
        if D1 > 1:
            continue
        o, arg = codex_D2min(m, D1)
        a = "-" if arg is None else f"({arg[0]:.4f}, {arg[1]:.2e})"
        print(f"  {D1:.6f}  {o:.6f}                  {a:22s} {hull_D2(pts, D1):.6f}")
