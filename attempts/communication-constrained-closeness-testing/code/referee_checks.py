"""Referee sanity checks (2026-12-12, claude-opus-5-5) for the two closeness-testing attempts.

Checks (standard library only, exact truncated sums):
 (a) codex Claim 3: sum_y (G_v-G_w)^2/H = 2 exp(16(1-u)^2) [cosh(16 u^2 a^2) - 1]
     for four independent Poisson coordinates (truncated brute force).
 (b) gemini Claim 4: chi^2(nu_1 || nu_0) <= 16 e^2 beta^2 v^4 / alpha  (brute force over a+b <= 60).
 (c) gemini Claim 1: Pr_h[ TV(P_h,Q_h) >= sqrt(L/k) TV(P,Q)/(4 sqrt 6) ] >= 1/100 (Monte Carlo on
     adversarial pairs, incl. a heavy/light near-disjoint pair).
 (d) gemini Prop 3.1 trace / operator-norm bounds on H(W) for random deterministic encoders.
These do not prove anything; they only guard against algebra slips in the written proofs.
"""
import itertools, math, random

random.seed(1)

def pois(lam, y):
    return math.exp(-lam) * lam ** y / math.factorial(y)

# (a)
def check_a(u, a, Y=22):
    v = (1, -1, 1, -1); w = (1, -1, -1, 1)
    def G(vec, y):
        p = 0.0
        for s in (1, -1):
            q = 1.0
            for c in range(4):
                q *= pois(4 * u * (1 + s * a * vec[c]), y[c])
            p += 0.5 * q
        return p
    tot = 0.0
    for y in itertools.product(range(Y), repeat=4):
        H = 1.0
        for c in range(4):
            H *= pois(4.0, y[c])
        tot += (G(v, y) - G(w, y)) ** 2 / H
    closed = 2 * math.exp(16 * (1 - u) ** 2) * (math.cosh(16 * u * u * a * a) - 1)
    return tot, closed

for u, a in [(0.1, 0.5), (0.3, 1.0), (0.05, 0.2)]:
    t, c = check_a(u, a)
    print(f"(a) u={u} a={a}: brute={t:.6e} closed={c:.6e} relerr={abs(t-c)/c:.2e}")

# (b)
def nu(a, b, alpha, beta, v, alt):
    base = (1 - alpha - beta) * (a == 0 and b == 0) + alpha * math.exp(-2) / (math.factorial(a) * math.factorial(b))
    if not alt:
        return base + beta * math.exp(-2 * v) * v ** (a + b) / (math.factorial(a) * math.factorial(b))
    s = a + b
    ind = (b == 0) + (a == 0)
    return base + beta / 2 * math.exp(-2 * v) * (2 * v) ** s / math.factorial(s) * ind

for alpha, v in [(1e-3, 0.05), (1e-2, 0.3), (0.2, 0.5), (1e-5, 1e-3)]:
    beta = 0.5
    chi = 0.0
    for a in range(40):
        for b in range(40 - a):
            n0 = nu(a, b, alpha, beta, v, False); n1 = nu(a, b, alpha, beta, v, True)
            chi += (n1 - n0) ** 2 / n0
    bound = 16 * math.e ** 2 * beta ** 2 * v ** 4 / alpha
    print(f"(b) alpha={alpha} v={v}: chi2={chi:.4e} bound={bound:.4e} ok={chi <= bound}")

# (c)
def tv(p, q):
    return 0.5 * sum(abs(x - y) for x, y in zip(p, q))

def pairs(k):
    out = {}
    e = 0.2
    out['paninski'] = ([(1 + (2 * e if i % 2 else -2 * e)) / k for i in range(k)], [1 / k] * k)
    mh = 8; rest = k - mh; half = rest // 2
    p = [0.9 / mh] * mh + [0.1 / half] * half + [0.0] * (rest - half)
    q = [0.9 / mh] * mh + [0.0] * half + [0.1 / (rest - half)] * (rest - half)
    out['heavy_light'] = (p, q)
    p = [0.0] * k; q = [0.0] * k; p[0] = 1.0; q[1] = 1.0
    out['two_atoms'] = (p, q)
    return out

for k, L in [(64, 2), (64, 8), (256, 16), (256, 128)]:
    for name, (p, q) in pairs(k).items():
        T = tv(p, q); thr = math.sqrt(L / k) * T / (4 * math.sqrt(6))
        hit = 0; R = 4000
        for _ in range(R):
            h = [random.randrange(L) for _ in range(k)]
            ph = [0.0] * L; qh = [0.0] * L
            for i in range(k):
                ph[h[i]] += p[i]; qh[h[i]] += q[i]
            hit += tv(ph, qh) >= thr
        print(f"(c) k={k} L={L} {name}: Pr={hit/R:.3f} (claim >= 0.01)")

# (d)
for m, Lm in [(10, 2), (20, 4), (30, 8)]:
    worst_tr = 0; worst_op = 0
    for _ in range(200):
        enc = [random.randrange(Lm) for _ in range(2 * m)]
        W = [[1.0 if enc[x] == y else 0.0 for y in range(Lm)] for x in range(2 * m)]
        p0 = [sum(W[x][y] for x in range(2 * m)) / (2 * m) for y in range(Lm)]
        Hm = [[0.0] * m for _ in range(m)]
        for y in range(Lm):
            if p0[y] == 0: continue
            d = [W[2 * r][y] - W[2 * r + 1][y] for r in range(m)]
            for r in range(m):
                for s in range(m):
                    Hm[r][s] += d[r] * d[s] / (4 * m * m * p0[y])
        tr = sum(Hm[r][r] for r in range(m))
        # power iteration for top eigenvalue
        x = [random.random() for _ in range(m)]
        for _ in range(200):
            yv = [sum(Hm[r][s] * x[s] for s in range(m)) for r in range(m)]
            nrm = math.sqrt(sum(t * t for t in yv)) or 1.0
            x = [t / nrm for t in yv]
        op = sum(x[r] * sum(Hm[r][s] * x[s] for s in range(m)) for r in range(m))
        worst_tr = max(worst_tr, tr * 2 * m / Lm); worst_op = max(worst_op, op * m)
    print(f"(d) m={m} L={Lm}: max tr/(L/2m)={worst_tr:.3f} (<=1), max op/(1/m)={worst_op:.3f} (<=1)")
