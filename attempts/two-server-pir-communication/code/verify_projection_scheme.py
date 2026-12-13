"""Exhaustive check of the 'projection-server' two-server PIR scheme (Claim 4 of
attempts/two-server-pir-communication/2026-12-13-claude-opus-5-5-ac0-server.md).

Database x in {0,1}^{m x m}, index i = (b*, k*) in [m] x Z_m.
Client: delta uniform in Z_m^m, z uniform in Z_m.
  q1 = delta;                       a1[j] = XOR_b x[b][(j + delta[b]) % m]   (j in Z_m)
  j* = k* - delta[b*];  q2 = u with u[b] = j* + delta[b] (b != b*), u[b*] = z
  a2[b] = x[b][u[b]]                (server 2 only copies m database bits)
  output a1[j*] XOR (XOR_{b != b*} a2[b]).

Checks, for each m in M_LIST:
  (1) privacy: for each server, the multiset of queries over the client's coins is
      identical for every index i (exact, by enumeration of all coins);
  (2) correctness: for every index and every coin, the output equals x[b*][k*],
      for ALL databases when m = 2 and for N_RANDOM random databases otherwise.
Prints the communication 2*m*ceil(log2 m) + 2*m.
"""
import itertools, math, random
from collections import Counter

M_LIST = [2, 3, 4]
N_RANDOM = 40
SEED = 20261213


def run(m, dbs):
    coins = [(d, z) for d in itertools.product(range(m), repeat=m) for z in range(m)]
    ref1 = ref2 = None
    for bs in range(m):
        for ks in range(m):
            c1, c2 = Counter(), Counter()
            for delta, z in coins:
                js = (ks - delta[bs]) % m
                u = tuple(z if b == bs else (js + delta[b]) % m for b in range(m))
                c1[delta] += 1
                c2[u] += 1
                for x in dbs:
                    a1 = [0] * m
                    for j in range(m):
                        v = 0
                        for b in range(m):
                            v ^= x[b][(j + delta[b]) % m]
                        a1[j] = v
                    a2 = [x[b][u[b]] for b in range(m)]
                    out = a1[js]
                    for b in range(m):
                        if b != bs:
                            out ^= a2[b]
                    assert out == x[bs][ks], (m, bs, ks, delta, z, x)
            if ref1 is None:
                ref1, ref2 = c1, c2
            assert c1 == ref1 and c2 == ref2, "privacy violated"
    # server 2's query law must be uniform on Z_m^m
    assert len(ref2) == m ** m and len(set(ref2.values())) == 1
    return True


def main():
    rng = random.Random(SEED)
    for m in M_LIST:
        if m == 2:
            dbs = [[list(bits[0:2]), list(bits[2:4])] for bits in itertools.product((0, 1), repeat=4)]
        else:
            dbs = [[[rng.randrange(2) for _ in range(m)] for _ in range(m)] for _ in range(N_RANDOM)]
        run(m, dbs)
        comm = 2 * m * math.ceil(math.log2(m)) + 2 * m
        print(f"m={m} n={m*m}: privacy exact, correctness OK on {len(dbs)} databases; communication {comm} bits")


if __name__ == "__main__":
    main()
