"""Ratio of exact delta_n - b_n (centred discrete Gaussian, weights e^{-k^2/(2v)})
to the leading-order prediction
   n=1: -4q,  n=2: 2q - 9 r_3,  n>=3: n^2 r_n - (n+1)^2 r_{n+1},
   q = e^{-2 pi^2 v},  r_k = e^{-4 pi^2 v (k-1)/k}.
Needs mpmath.  Usage: python3 dg_asymptotics_check.py dps v1 v2 ..."""
import sys
import mpmath as mp
import dg_higher_order as D

if __name__ == "__main__":
    mp.mp.dps = int(sys.argv[1])
    for v in sys.argv[2:]:
        v = mp.mpf(v)
        p = D.dg(v, 0, K=int(30 * mp.sqrt(v)) + 30)
        S = [[mp.mpf(1)], p]
        for _ in range(2, 6):
            S.append(D.conv(S[-1], p))
        Hs = [D.H(s) for s in S]
        d = [Hs[n + 1] - Hs[n] - mp.log(mp.mpf(n + 1) / n) / 2 for n in range(1, 5)]
        q = mp.e ** (-2 * mp.pi ** 2 * v)
        r = lambda k: mp.e ** (-4 * mp.pi ** 2 * v * (k - 1) / k)
        pred = [-4 * q, 2 * q - 9 * r(3), 9 * r(3) - 16 * r(4), 16 * r(4) - 25 * r(5)]
        print("dps", mp.mp.dps, "v", mp.nstr(v, 3),
              "d:", [mp.nstr(a, 6) for a in d],
              "ratio:", [mp.nstr(a / b, 8) for a, b in zip(d, pred)])
