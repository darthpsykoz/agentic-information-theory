"""Rigorous (directed-rounding Decimal) verification of the upper bound C_Ising <= rho_bar.

Certificate data: an order-m test kernel Q (the smaller of Q(0|c), Q(1|c) is a 15-digit decimal,
the other is 1 minus it, exactly)
and a potential h on {0,1}^{m+1} (decimals).  We check, for every input window
w = (w_1..w_{m+2}) (edge s=(w_1..w_{m+1}) -> s'=(w_2..w_{m+2}) of the de Bruijn graph),
    r(w) + h(s') - h(s) <= rho_bar,
where r(w) = -1[w_{m+1}!=w_{m+2}] + sum_y P(y|w) * (-log2 Q(y_{m+1} | y_1..y_m)).
All arithmetic is Decimal (prec 60) with ROUND_CEILING; logs are bracketed with explicit
slack.  Consequently for every n and every input law with x_0 = 0,
    I(X^n;Y^n) <= max_x D(P_{Y^n|x^n} || Q^n) <= m + (n-m) rho_bar + max h - min h,
so C_Ising <= rho_bar.

Usage: python3 verify_upper.py m Lq_file.npy
"""
import sys, os
import numpy as np
from decimal import Decimal, getcontext, ROUND_CEILING, ROUND_FLOOR, localcontext
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ising_core import reward, maxmeancycle_ub

PREC = 60
SLACK = Decimal(10) ** -45


def certify(m, Lq):
    # --- certificate data (floats -> exact decimals) ---
    nC = 2 ** m
    Qf = np.exp2(-Lq.reshape(nC, 2))
    Qf = Qf / Qf.sum(axis=1, keepdims=True)
    # store the SMALLER of Q(0|c), Q(1|c) as a short decimal (exact), the other one as 1 - it
    getcontext().prec = PREC
    qdec = []
    Lq_round = []
    for c in range(nC):
        a, b = float(Qf[c, 0]), float(Qf[c, 1])
        small = min(a, b)
        sd = Decimal(repr(float('%.15g' % small)))
        assert sd > 0
        q0 = sd if a <= b else Decimal(1) - sd
        qdec.append(q0)
        Ls = -np.log2(float(sd))
        Lb = -np.log1p(-float(sd)) / np.log(2)
        Lq_round += ([Ls, Lb] if a <= b else [Lb, Ls])
    Lq_round = np.array(Lq_round)
    r_f = reward(Lq_round, m)
    up_f, lo_f, h_f = maxmeancycle_ub(r_f, m, iters=20000, tol=1e-14)
    hdec = [Decimal(repr(round(float(x), 15))) for x in h_f]
    getcontext().prec = PREC
    # --- upper bounds on L(c,y) = -log2 Q(y|c) ---
    with localcontext() as ctx:
        ctx.prec = PREC
        ln2_lo = Decimal(2).ln() - SLACK
        Lup = []
        for c in range(nC):
            q = qdec[c]
            assert Decimal(0) < q < Decimal(1)
            for qq in (q, Decimal(1) - q):
                num = -(qq.ln()) + SLACK   # >= -ln qq
                ctx.rounding = ROUND_CEILING
                Lup.append(num / ln2_lo)
                ctx.rounding = 'ROUND_HALF_EVEN'
    # --- rewards with directed rounding, enumerating outputs explicitly ---
    rho_bar = None
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        nS = 2 ** (m + 1)
        for wv in range(2 ** (m + 2)):
            w = [(wv >> (m + 1 - j)) & 1 for j in range(m + 2)]
            # enumerate outputs y_1..y_{m+1} with probability
            outs = {0: Decimal(1)}
            for t in range(m + 1):
                new = {}
                for y, p in outs.items():
                    if w[t] == w[t + 1]:
                        new[(y << 1) | w[t]] = new.get((y << 1) | w[t], Decimal(0)) + p
                    else:
                        hp = p / 2
                        new[y << 1] = new.get(y << 1, Decimal(0)) + hp
                        new[(y << 1) | 1] = new.get((y << 1) | 1, Decimal(0)) + hp
                outs = new
            tot = Decimal(0)
            for y, p in outs.items():
                tot += p * Lup[y]
            if w[m] != w[m + 1]:
                tot -= 1
            s = wv >> 1
            s2 = wv & (nS - 1)
            val = tot + hdec[s2] - hdec[s]
            if rho_bar is None or val > rho_bar:
                rho_bar = val
    return rho_bar, up_f, lo_f


if __name__ == '__main__':
    m = int(sys.argv[1])
    Lq = np.load(sys.argv[2])
    rho_bar, up_f, lo_f = certify(m, Lq)
    print(f'm={m}: float value-iteration bracket [{lo_f:.12f}, {up_f:.12f}]')
    print(f'm={m}: RIGOROUS  C_Ising <= {rho_bar:.15f}')
