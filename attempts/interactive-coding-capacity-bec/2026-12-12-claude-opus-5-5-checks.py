"""Reproducible checks for
attempts/interactive-coding-capacity-bec/2026-12-12-claude-opus-5-5-literature-and-converse-check.md

Run: python3 2026-12-12-claude-opus-5-5-checks.py   (standard library only; runtime < 10 s)

(1) the constant c = int_0^1 w(z) dz of 2026-12-12-codex-new-r1-d.md, where
    w(1 - h(p)) = p/(1-p) for 0 <= p <= 1/2, against pi^2/(12 ln 2) - 1;
(2) the run-switch bound E[#switches] <= q N/(1+e) of that attempt, by exhaustive
    maximisation over all speaker schedules of length N in {6, 10, 14};
(3) the detection-time function E(pi) = 1/(2 pi (1-pi)) of Dead end 2.
"""
import itertools
import math


def simpson(f, a, b, n=200000):
    hstep = (b - a) / n
    acc = f(a) + f(b)
    for k in range(1, n):
        acc += (4 if k % 2 else 2) * f(a + k * hstep)
    return acc * hstep / 3


# (1) two independent evaluations of c:
#  (a) z-form: int_0^1 w(z) dz with z = 1 - h(p), dz = -h'(p) dp, h'(p) = log2((1-p)/p)
#  (b) x-form: x = p/(1-p): (1/ln 2) int_0^1 x(-ln x)/(1+x)^2 dx
def fa(p):
    return 0.0 if p <= 0 else p / (1 - p) * math.log2((1 - p) / p)


def fb(x):
    return 0.0 if x <= 0 else x * (-math.log(x)) / (1 + x) ** 2


c_a = simpson(fa, 0.0, 0.5)
c_b = simpson(fb, 0.0, 1.0) / math.log(2)
c_closed = math.pi ** 2 / (12 * math.log(2)) - 1
print(f"c (p-form) = {c_a:.12f}")
print(f"c (x-form) = {c_b:.12f}")
print(f"c closed   = {c_closed:.12f}")
print(f"beta = c/(2+c) = {c_closed / (2 + c_closed):.12f}")


# (2) expected number of speaker switches between consecutive surviving uses
def switches(a, e):
    q = 1 - e
    n = len(a)
    return sum(q * q * e ** (l - k - 1) * (a[k] != a[l])
               for k in range(n) for l in range(k + 1, n))


for e in (0.1, 0.5, 0.9):
    q = 1 - e
    for n in (6, 10, 14):
        best = max(switches((1,) + s, e)
                   for s in itertools.product((1, -1), repeat=n - 1))
        alt = switches(tuple((-1) ** k for k in range(n)), e)
        print(f"e={e} N={n}: max switches={best:.6f} "
              f"alternating={alt:.6f} bound qN/(1+e)={q * n / (1 + e):.6f}")

# (3) E(pi) = 1/(1-pi) + (1-2 pi)/((1-pi) 2 pi)
for p in (0.2, 0.3, 0.4, 0.45, 0.5):
    e1 = 1 / (1 - p) + (1 - 2 * p) / ((1 - p) * 2 * p)
    print(f"pi={p}: E={e1:.6f} closed={1 / (2 * p * (1 - p)):.6f}")
