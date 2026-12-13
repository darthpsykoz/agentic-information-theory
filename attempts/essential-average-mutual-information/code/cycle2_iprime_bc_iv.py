#!/usr/bin/env python3
"""Cycle 2 (i') (b)+(c): s>0.95 feasible-slope Q>=0 enclosure.

Proves (modulo mpmath-iv enclosure) L(eps,y,sigma) > 0.0005 on
eps in [0,1/20], y in [1/10,4], sigma in [0,90/43], where
  L = F(y,sigma) + H(tau_min(eps,y),sigma) + R_eps(eps,y,sigma),
  tau_min = 371/280 - (10/7)*eps*(y-1),
with F,H,R_eps as in cycle2_iprime_bc.md.  Centered form:
L(center) + grad_interval(box) . (box-center), iv.dps=30,
exact rational endpoints (Fraction -> iv via numerator/denominator).
Adaptive subdivision: split box with smallest lower bound along
dimension maximising (gradient-interval width)*(box width),
until every leaf lower bound > 0.0005.
Also numeric identity/gradient checks (seed 42).
"""
import heapq
import math
import random
import time
from fractions import Fraction as Fr

from mpmath import iv

iv.dps = 30
B_FLOAT = 5907 / 10000
DELTA = 9 / 20000


def ivfr(fr):
    return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)


def ivbox(lo, hi):
    a = ivfr(lo)
    b = ivfr(hi)
    return iv.mpf([a.a, b.b])


B = ivfr(Fr(5907, 10000))
A1 = ivfr(Fr(35023, 30000))   # (1-b)/0.3 - b/3
A2 = ivfr(Fr(46837, 30000))   # (1-b)/0.3 + b/3


def L_float(eps, y, sig):
    b = B_FLOAT
    a1 = 35023 / 30000
    a2 = 46837 / 30000
    s = 1 - eps
    r = 1 - y * eps
    a = (1 + b) / 2 - b * eps
    tau = 371 / 280 - (10 / 7) * eps * (y - 1)
    F = a1 * y - (a1 + a2) * sig + a2 * sig * sig / y + (2 * b * sig / 3) * math.log(y)
    H = (2 * b / 3) * (tau - 2 * sig * math.log(tau) - sig * sig / tau)
    R = ((r / (3 * s)) * ((1 - b) / (2 * s) - b)
         - (2 * b * sig / 3) * math.log(s / r)
         + sig * sig * a / (3 * r) - (1 - b) * sig / (3 * s))
    return F + H + R


def checks():
    rng = random.Random(42)
    max_id_err = 0.0
    for _ in range(2000):
        P = rng.uniform(0.26, 0.469)
        Qb = rng.uniform(0, 0.09 * P)
        p = rng.uniform(max(0.481, 0.951 - P), 0.7)
        q = rng.uniform(p, 1 - Qb - 1e-9)
        sig = rng.uniform(0, 90 / 43)
        b, delta = B_FLOAT, DELTA
        s, r = P + p, Qb + q
        eps, t = 1 - s, 1 - r
        if eps <= 0 or t <= 0:
            continue
        a = (1 - b) / 2 + b * s
        tau, y = q / p, t / eps
        pp = (2 / 3 - 4 * b / 3 + 2 * b * q / (3 * p) + delta * q / p**2
              + (2 * b * (2 - r / s - t / eps) + a * r / s**2
                 + (1 - a) * t / eps**2 - 2) / 3)
        qq = delta / q + (a / r + (1 - a) / t - 2 * b * p / q) / 3
        alpha = (delta / p + (1 - b) / (6 * s * eps)
                 + (b / 3) * math.log(q * q * s * eps / (p * p * r * t)))
        Q = pp - 2 * sig * alpha + sig * sig * qq
        # decomposition: Q = delta-square + eps-square-excess + F+H(tau)+R_eps
        a1, a2 = 35023 / 30000, 46837 / 30000
        F = a1 * y - (a1 + a2) * sig + a2 * sig * sig / y + (2 * b * sig / 3) * math.log(y)
        H = (2 * b / 3) * (tau - 2 * sig * math.log(tau) - sig * sig / tau)
        R = ((r / (3 * s)) * ((1 - b) / (2 * s) - b)
             - (2 * b * sig / 3) * math.log(s / r)
             + sig * sig * a / (3 * r) - (1 - b) * sig / (3 * s))
        rhs = (delta / p * (math.sqrt(tau) - sig / math.sqrt(tau)) ** 2
               + ((1 - b) / (6 * eps) - (1 - b) / 0.3)
               * (math.sqrt(y) - sig / math.sqrt(y)) ** 2
               + F + H + R)
        max_id_err = max(max_id_err, abs(Q - rhs))
    print(f"identity check: max |Q - decomposition| over 2000 pts (seed 42) = {max_id_err:.3e}")

    # gradient finite-difference check at sample points (float version of grad formulas)
    max_g_err = 0.0
    for eps, y, sig in [(0.01, 0.5, 0.3), (0.04, 1.08, 1.09), (0.05, 3.0, 2.0),
                        (0.0, 1.0, 1.0), (0.03, 0.2, 1.5)]:
        h = 1e-6
        fd = [(L_float(eps + h, y, sig) - L_float(eps - h, y, sig)) / (2 * h) if eps > h
              else (L_float(eps + h, y, sig) - L_float(eps, y, sig)) / h,
              (L_float(eps, y + h, sig) - L_float(eps, y - h, sig)) / (2 * h),
              (L_float(eps, y, sig + h) - L_float(eps, y, sig - h)) / (2 * h)]
        g = grad_float(eps, y, sig)
        max_g_err = max(max_g_err, max(abs(fd[i] - g[i]) for i in range(3)))
    print(f"gradient check: max |analytic grad - finite diff| = {max_g_err:.3e}")


def grad_float(eps, y, sig):
    b = B_FLOAT
    a1, a2 = 35023 / 30000, 46837 / 30000
    s, r = 1 - eps, 1 - y * eps
    a = (1 + b) / 2 - b * eps
    tau = 371 / 280 - (10 / 7) * eps * (y - 1)
    Fy = (1 - sig / y) * (a1 + a2 * sig / y)
    Fsig = -(a1 + a2) + 2 * a2 * sig / y + (2 * b / 3) * math.log(y)
    Htau = (2 * b / 3) * (1 - sig / tau) ** 2
    Hsig = -(4 * b / 3) * (math.log(tau) + sig / tau)
    u, v = sig - 1, y - 1
    S = ((1 - b) * u + 2 * (1 - b) * v + (1 + b) * u * v
         + eps * (-2 * (1 + b) * u * v - 2 * (1 - b) * u
                  + (3 * b - 1) * v * v - (1 - b) * v)
         + eps * eps * ((1 - b) * u + (b - 1) * v - (1 + b) * v * v + (1 + b) * u * v))
    Reps = (u + eps * (v - u)) * S / (6 * s**3 * r**2)
    Ry = (-eps * ((1 - b) / (2 * s) - b) / (3 * s)
          - (2 * b * sig / 3) * (eps / r) + sig * sig * a * eps / (3 * r * r))
    Rsig = -(2 * b / 3) * math.log(s / r) + 2 * sig * a / (3 * r) - (1 - b) / (3 * s)
    return (Htau * (-(y - 1) / 0.7) + Reps,
            Fy + Htau * (-eps / 0.7) + Ry,
            Fsig + Hsig + Rsig)


def L_center_grad(box):
    (elo, ehi), (ylo, yhi), (slo, shi) = box
    ec, yc, sc = (elo + ehi) / 2, (ylo + yhi) / 2, (slo + shi) / 2
    E, Y, Sg = ivbox(elo, ehi), ivbox(ylo, yhi), ivbox(slo, shi)
    e, y, sig = ivfr(ec), ivfr(yc), ivfr(sc)
    s, r = 1 - e, 1 - y * e
    a = (1 + B) / 2 - B * e
    tau = ivfr(Fr(371, 280)) - ivfr(Fr(10, 7)) * e * (y - 1)
    F = A1 * y - (A1 + A2) * sig + A2 * sig * sig / y + (2 * B * sig / 3) * iv.log(y)
    H = (2 * B / 3) * (tau - 2 * sig * iv.log(tau) - sig * sig / tau)
    R = ((r / (3 * s)) * ((1 - B) / (2 * s) - B)
         - (2 * B * sig / 3) * iv.log(s / r)
         + sig * sig * a / (3 * r) - (1 - B) * sig / (3 * s))
    total = F + H + R
    # gradient interval over box
    s, r = 1 - E, 1 - Y * E
    a = (1 + B) / 2 - B * E
    tau = ivfr(Fr(371, 280)) - ivfr(Fr(10, 7)) * E * (Y - 1)
    Fy = (1 - Sg / Y) * (A1 + A2 * Sg / Y)
    Fsig = -(A1 + A2) + 2 * A2 * Sg / Y + (2 * B / 3) * iv.log(Y)
    Htau = (2 * B / 3) * (1 - Sg / tau) ** 2
    Hsig = -(4 * B / 3) * (iv.log(tau) + Sg / tau)
    u, v = Sg - 1, Y - 1
    S = ((1 - B) * u + 2 * (1 - B) * v + (1 + B) * u * v
         + E * (-2 * (1 + B) * u * v - 2 * (1 - B) * u
                + (3 * B - 1) * v * v - (1 - B) * v)
         + E * E * ((1 - B) * u + (B - 1) * v - (1 + B) * v * v + (1 + B) * u * v))
    Reps = (u + E * (v - u)) * S / (6 * s**3 * r**2)
    Ry = (-E * ((1 - B) / (2 * s) - B) / (3 * s)
          - (2 * B * Sg / 3) * (E / r) + Sg * Sg * a * E / (3 * r * r))
    Rsig = -(2 * B / 3) * iv.log(s / r) + 2 * Sg * a / (3 * r) - (1 - B) / (3 * s)
    ge = Htau * (-(Y - 1) / ivfr(Fr(7, 10))) + Reps
    gy = Fy + Htau * (-E / ivfr(Fr(7, 10))) + Ry
    gs = Fsig + Hsig + Rsig
    for g, lo, hi, c in [(ge, elo, ehi, ec), (gy, ylo, yhi, yc), (gs, slo, shi, sc)]:
        dlo, dhi = ivfr(lo - c), ivfr(hi - c)
        total = total + g * iv.mpf([dlo.a, dhi.b])
    gw = [float(ge.b) - float(ge.a), float(gy.b) - float(gy.a),
          float(gs.b) - float(gs.a)]
    return float(total.a), gw


def enclosure(target=0.0005, max_boxes=200000):
    eps_edges = [Fr(i, 100) for i in range(6)]                    # 0 .. 1/20
    y_edges = [Fr(1, 10) + Fr(i, 10) for i in range(40)]          # 1/10 .. 4
    sig_edges = [Fr(90, 43) * Fr(i, 21) for i in range(22)]       # 0 .. 90/43
    heap = []
    cnt = certified = 0
    min_lb = float("inf")
    t0 = time.time()
    for i in range(len(eps_edges) - 1):
        for j in range(len(y_edges) - 1):
            for k in range(len(sig_edges) - 1):
                box = ((eps_edges[i], eps_edges[i + 1]),
                       (y_edges[j], y_edges[j + 1]),
                       (sig_edges[k], sig_edges[k + 1]))
                lb, gw = L_center_grad(box)
                cnt += 1
                if lb > target:
                    certified += 1
                    min_lb = min(min_lb, lb)
                else:
                    heapq.heappush(heap, (lb, cnt, box, gw))
    print(f"initial boxes {cnt}, certified {certified}, queued {len(heap)}, "
          f"t={time.time()-t0:.1f}s")
    while heap and cnt < max_boxes:
        lb, _, box, gw = heapq.heappop(heap)
        widths = [float(box[d][1] - box[d][0]) for d in range(3)]
        d = max(range(3), key=lambda i: gw[i] * widths[i])
        lo, hi = box[d]
        mid = (lo + hi) / 2
        for sub in [(lo, mid), (mid, hi)]:
            nb = list(box)
            nb[d] = sub
            nb = tuple(nb)
            lb2, gw2 = L_center_grad(nb)
            cnt += 1
            if lb2 > target:
                certified += 1
                min_lb = min(min_lb, lb2)
            else:
                heapq.heappush(heap, (lb2, cnt, nb, gw2))
    print(f"enclosure done: boxes evaluated {cnt}, certified leaves {certified}, "
          f"remaining {len(heap)}, min certified lower bound {min_lb:.6e}, "
          f"time {time.time()-t0:.1f}s")
    assert not heap, "enclosure incomplete"
    assert min_lb > target


if __name__ == "__main__":
    checks()
    enclosure()
