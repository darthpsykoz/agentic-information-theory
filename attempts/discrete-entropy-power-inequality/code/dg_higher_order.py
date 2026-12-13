import mpmath as mp
mp.mp.dps = 60


def dg(v, c=0, K=None):
    if K is None:
        K = int(20 * mp.sqrt(v)) + 20
    ks = list(range(-K, K + 1))
    w = [mp.e ** (-(k - c) ** 2 / (2 * v)) for k in ks]
    Z = mp.fsum(w)
    return [x / Z for x in w]


def conv(a, b):
    out = [mp.mpf(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x < mp.mpf(10) ** -80:
            continue
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def H(p):
    return -mp.fsum(x * mp.log(x) for x in p if x > 0)


if __name__ == "__main__":
    for c in [0, mp.mpf(1) / 2, mp.mpf(1) / 3, mp.mpf(1) / 4]:
        for v in [0.25, 0.5, 1, 1.5, 2]:
            p = dg(mp.mpf(v), c)
            S = [[mp.mpf(1)], p]
            for n in range(2, 6):
                S.append(conv(S[-1], p))
            Hs = [H(s) for s in S]
            row = []
            for n in range(1, 5):
                d = Hs[n + 1] - Hs[n] - mp.log(mp.mpf(n + 1) / n) / 2
                row.append(mp.nstr(d, 6))
            print("c=%s v=%s H=%s" % (mp.nstr(c, 3), v, mp.nstr(Hs[1], 5)), row,
                  "pred_n1=", mp.nstr(-4 * mp.e ** (-2 * mp.pi ** 2 * v), 6))
