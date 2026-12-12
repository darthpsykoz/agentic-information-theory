"""Monte Carlo LCS constants of two independent copies of a binary run-length source.

Usage (from repo root):
    python3 attempts/edit-distance-code-capacity/code/random_source_lcs.py [n] [reps] [seed]
"""
import random
import sys


def lcs(a, b):
    """Exact LCS length of two 0/1 lists, bit-parallel (Allison-Dix / Hyyro)."""
    n = len(a)
    m0 = m1 = 0
    for i, c in enumerate(a):
        if c:
            m1 |= 1 << i
        else:
            m0 |= 1 << i
    mask = (1 << n) - 1
    v = mask
    for c in b:
        u = v & (m1 if c else m0)
        v = ((v + u) | (v - u)) & mask
    return n - bin(v).count("1")


def from_runs(n, sampler, rng):
    s = []
    c = rng.randrange(2)
    while len(s) < n:
        s.extend([c] * sampler(rng))
        c ^= 1
    return s[:n]


def geometric(ell):
    p = 1.0 / ell

    def f(rng):
        k = 1
        while rng.random() > p:
            k += 1
        return k
    return f


def two_point(a, b, pa=0.5):
    return lambda rng: a if rng.random() < pa else b


def uniform_range(a, b):
    return lambda rng: rng.randint(a, b)


SOURCES = {
    **{f"geom(mean={l})": geometric(l) for l in [1, 2, 3, 5, 10, 20, 50]},
    **{f"twopoint({a},{b})": two_point(a, b) for a, b in [(1, 2), (1, 3), (1, 5), (1, 10), (2, 5), (5, 20), (10, 40)]},
    **{f"unif[{a},{b}]": uniform_range(a, b) for a, b in [(1, 3), (5, 15), (20, 60), (10, 100)]},
}


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    reps = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    rng = random.Random(seed)
    for name, samp in SOURCES.items():
        vals = [lcs(from_runs(n, samp, rng), from_runs(n, samp, rng)) / n for _ in range(reps)]
        print(f"{name:20s} n={n} reps={reps} mean LCS/n={sum(vals)/reps:.4f} min={min(vals):.4f} max={max(vals):.4f}", flush=True)


if __name__ == "__main__":
    main()
