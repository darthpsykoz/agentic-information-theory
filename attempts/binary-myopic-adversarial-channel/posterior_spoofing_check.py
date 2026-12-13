#!/usr/bin/env python3
"""Exact check of the posterior-spoofing bound (Claim 1 of
2026-12-12-claude-opus-5-5-posterior-spoofing.md).

For a stochastic binary code (message m uniform on [M], key k with law nu on [K],
codeword c[m][k] in {0,1}^n), James observes z = x xor N, N ~ BSC(q)^n, samples
(m', k') from the posterior P(m', k' | z), and plays e = z xor c[m'][k'] if
d(z, c[m'][k']) <= t (else e = 0).  Bob receives y = x xor e.

The script computes, exactly (floating point, full enumeration):
  Pe_att  : error of this attack against the given decoder,
  half_E  : (1/2) Pr[M != M', d(Z,X) <= t, d(Z,X') <= t]   (Claim 1, first bound)
  rhs2    : (1/2)(1 - sum_z P(z) sum_m P(m|z)^2) - Pr[Bin(n,q) > t]
  rhs3    : (1/2) eps_J - Pr[Bin(n,q) > t], eps_J = James's MAP error
  sym_gap : |Pr[S, E] - Pr[S', E]| (exchangeability identity, should be ~0)
and asserts Pe_att >= half_E >= rhs2 >= rhs3 for every trial.

Parameters: n = 8, t = 2, q in {0.05, 0.15, 0.25}, M in {2, 4}, K in {1, 3},
key laws uniform or random Dirichlet(1), decoders: minimum distance (ties to
lowest message) and a random lookup table; 20 random codebooks per setting,
seed 20261212.
"""
import itertools
import math
import random


def run(n, t, q, M, K, nu, code, dec):
    N = 1 << n
    w = [bin(v).count("1") for v in range(N)]
    W = [q ** w[v] * (1 - q) ** (n - w[v]) for v in range(N)]  # law of the noise
    labels = [(m, k) for m in range(M) for k in range(K)]
    prior = {(m, k): nu[k] / M for (m, k) in labels}
    pe = 0.0
    hal = 0.0
    coll = 0.0
    mapsucc = 0.0
    s_e = 0.0
    sp_e = 0.0
    for z in range(N):
        joint = {a: prior[a] * W[code[a[0]][a[1]] ^ z] for a in labels}
        pz = sum(joint.values())
        post = {a: joint[a] / pz for a in labels}
        pm = [sum(post[(m, k)] for k in range(K)) for m in range(M)]
        coll += pz * sum(v * v for v in pm)
        mapsucc += pz * max(pm)
        for a in labels:
            xa = code[a[0]][a[1]]
            for b in labels:
                xb = code[b[0]][b[1]]
                jw = joint[a] * post[b]  # P(a, z) P(b | z)
                ok_b = w[z ^ xb] <= t
                e = (z ^ xb) if ok_b else 0
                y = xa ^ e
                ghat = dec(y)
                if ghat != a[0]:
                    pe += jw
                ok = ok_b and w[z ^ xa] <= t
                if ok:
                    if a[0] != b[0]:
                        hal += 0.5 * jw
                    if ghat == a[0]:
                        s_e += jw
                    if ghat == b[0]:
                        sp_e += jw
    tail = sum(math.comb(n, i) * q ** i * (1 - q) ** (n - i) for i in range(t + 1, n + 1))
    rhs2 = 0.5 * (1 - coll) - tail
    rhs3 = 0.5 * (1 - mapsucc) - tail
    return pe, hal, rhs2, rhs3, abs(s_e - sp_e)


def main():
    rng = random.Random(20261212)
    n, t = 8, 2
    N = 1 << n
    worst_sym = 0.0
    count = 0
    min_slack = float("inf")
    for q, M, K, keylaw, dname in itertools.product(
        [0.05, 0.15, 0.25], [2, 4], [1, 3], ["uniform", "dirichlet"], ["mindist", "table"]
    ):
        for _ in range(20):
            code = [[rng.randrange(N) for _ in range(K)] for _ in range(M)]
            if keylaw == "uniform":
                nu = [1.0 / K] * K
            else:
                g = [rng.expovariate(1.0) for _ in range(K)]
                nu = [x / sum(g) for x in g]
            if dname == "mindist":
                def dec(y, code=code):
                    best = min(
                        ((bin(y ^ code[m][k]).count("1"), m) for m in range(M) for k in range(K))
                    )
                    return best[1]
            else:
                table = [rng.randrange(M) for _ in range(N)]
                def dec(y, table=table):
                    return table[y]
            pe, hal, rhs2, rhs3, sym = run(n, t, q, M, K, nu, code, dec)
            assert pe >= hal - 1e-12, (pe, hal)
            assert hal >= rhs2 - 1e-12, (hal, rhs2)
            assert rhs2 >= rhs3 - 1e-12, (rhs2, rhs3)
            worst_sym = max(worst_sym, sym)
            min_slack = min(min_slack, pe - hal)
            count += 1
    print(f"trials={count} all inequalities hold; max |P(S,E)-P(S',E)| = {worst_sym:.3e}; "
          f"min (Pe_att - half_E) = {min_slack:.3e}")


if __name__ == "__main__":
    main()
