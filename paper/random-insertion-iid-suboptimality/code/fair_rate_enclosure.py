"""Certified enclosure a_m(p) <= a(p) <= b_m(p) of the fair-input mask-entropy rate.

a_m = E_U g_m,  g_m(x) = H(A_1 | Y, X = x)        (complete output of an m-bit word)
b_m = E_U f_m,  f_m(x) = H(A_1 | Y_{1:m}, X = x)  (first m output bits only)
By Lemma 2 of the paper, a_m <= a <= b_m, and I_U(p) = 1 - h(p) + a(p).

Exact integer counts (numpy int64; all counts are far below 2^53), logarithms in arb
ball arithmetic (python-flint).  Lower ends are rounded DOWN, upper ends UP.

Run:  python3 fair_rate_enclosure.py [MMAX]     (default MMAX = 10; m = 11 takes minutes)
"""
import sys
from collections import Counter
from fractions import Fraction
from itertools import product
import math

import numpy as np
from flint import arb, ctx, fmpq

ctx.prec = 160
LN2 = arb.const_log2()


def phi(w):
    w = int(w)
    return arb(0) if w == 0 else arb(w) * arb(w).log() / LN2


def hist(m):
    out = []
    for e in product((1, 2), repeat=m):
        pos, gen, ins = 0, [], []
        for t in e:
            gen.append(pos)
            if t == 2:
                ins.append(pos + 1)
            pos += t
        noise = np.zeros(1, dtype=np.int64)
        for j in ins:
            noise = np.concatenate([noise, noise | (1 << j)])
        pins = [j for j in ins if j < m]
        pnoise = np.zeros(1, dtype=np.int64)
        for j in pins:
            pnoise = np.concatenate([pnoise, pnoise | (1 << j)])
        out.append(dict(e=e, gen=np.array(gen, dtype=np.int64), L=pos, k=e.count(1),
                        a1=(e[0] == 1), noise=noise, pnoise=pnoise, r=len(pins),
                        n2=e.count(2)))
    return out


def pair_counter(keys, labels, weights, extra=None):
    """group by key; return Counter of (extra, w0, w1)."""
    u, inv = np.unique(keys, return_inverse=True)
    w1 = np.zeros(u.size, dtype=np.int64)
    wt = np.zeros(u.size, dtype=np.int64)
    np.add.at(wt, inv, weights)
    np.add.at(w1, inv, weights * labels)
    w0 = wt - w1
    if extra is None:
        ex = np.zeros(u.size, dtype=np.int64)
    else:
        ex = extra(u)
    comb_key = np.stack([ex, w0, w1], axis=1)
    rows, cnt = np.unique(comb_key, axis=0, return_counts=True)
    return Counter({tuple(int(v) for v in r): int(c) for r, c in zip(rows, cnt)})


def enclosure(m, a, b):
    H = hist(m)
    p = Fraction(a, b)
    q = 1 - p
    shift = 2 * m + 1
    Sg = Counter()   # (k, n0, n1) -> multiplicity, unit weights within a count class
    Sf = Counter()   # (0, W0, W1) -> multiplicity, integer weights
    for x in range(1 << (m - 1)):          # complement symmetry: g(x) = g(~x), f(x) = f(~x)
        bits = np.array([(x >> i) & 1 for i in range(m)], dtype=np.int64)
        keys, labs, pkeys, plabs, pw = [], [], [], [], []
        for d in H:
            fixed = int(np.sum(bits << d['gen']))
            keys.append((d['L'] << shift) | (fixed | d['noise']))
            labs.append(np.full(d['noise'].size, int(d['a1']), dtype=np.int64))
            pfix = fixed & ((1 << m) - 1)
            pkeys.append(pfix | d['pnoise'])
            plabs.append(np.full(d['pnoise'].size, int(d['a1']), dtype=np.int64))
            w = a ** d['n2'] * (b - a) ** d['k'] * 2 ** (m - d['r'])
            pw.append(np.full(d['pnoise'].size, w, dtype=np.int64))
        keys = np.concatenate(keys)
        labs = np.concatenate(labs)
        Sg.update(pair_counter(keys, labs, np.ones_like(labs),
                               extra=lambda u: 2 * m - (u >> shift)))   # k = 2m - L
        Sf.update(pair_counter(np.concatenate(pkeys), np.concatenate(plabs), np.concatenate(pw)))
    # a_m = 2^{-m} sum_x g_m(x);  g_m(x) = sum_k q^k p^{m-k} 2^{-(m-k)} sum_y [phi(n)-phi(n0)-phi(n1)]
    Sk = {}
    for (k, n0, n1), c in Sg.items():
        Sk[k] = Sk.get(k, arb(0)) + c * (phi(n0 + n1) - phi(n0) - phi(n1))
    am = arb(0)
    for k, s in Sk.items():
        wk = q ** k * p ** (m - k) / Fraction(2) ** (m - k)
        am += arb(fmpq(wk.numerator, wk.denominator)) * s
    am = 2 * am / (1 << m)
    bm = arb(0)
    for (_, W0, W1), c in Sf.items():
        bm += c * (phi(W0 + W1) - phi(W0) - phi(W1))
    bm = 2 * bm / ((1 << m) * (b ** m) * (2 ** m))
    return am, bm


def frac(x):
    mm, e = x.man_exp()
    return Fraction(int(mm)) * Fraction(2) ** int(e)


if __name__ == "__main__":
    MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    for (a, b) in ((1, 2),):
        print(f"p = {a}/{b}:   m    a_m >= (down)    b_m <= (up)     width")
        for m in range(1, MMAX + 1):
            am, bm = enclosure(m, a, b)
            lo = Fraction(math.floor(frac(am.lower()) * 10 ** 6), 10 ** 6)
            hi = Fraction(math.ceil(frac(bm.upper()) * 10 ** 6), 10 ** 6)
            print(f"            {m:2d}   {float(lo):.6f}        {float(hi):.6f}       {float(hi - lo):.6f}",
                  flush=True)
