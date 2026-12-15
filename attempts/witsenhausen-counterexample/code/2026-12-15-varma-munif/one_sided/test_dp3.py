"""Cross-check of the compiled dynamic programme against a brute-force / numpy implementation on small random instances."""
import itertools, struct, subprocess, numpy as np
rng = np.random.default_rng(0)
def run_c(T, cells, P, D0, G):
    T.astype("<f8").tofile("t_test.bin")
    with open("c_test.bin", "wb") as f:
        f.write(struct.pack("<4i", len(cells), P, D0, G))
        for c, mu, J in cells:
            f.write(np.asarray(c, "<f8").tobytes()); f.write(np.asarray(mu, "<f8").tobytes()); f.write(np.asarray(J, "<i4").tobytes())
    subprocess.run(["./dp3", "t_test.bin", "c_test.bin", "o_test.txt"], check=True)
    return [(float(l.split()[1]), [int(v) for v in l.split()[3:]]) for l in open("o_test.txt")]
def cost(path, c, mu, T, D0, G):
    tot = sum(c[p]*path[p]**2 for p in range(len(path)))
    for n in range(len(path)-2):
        d1 = D0 + path[n+1] - path[n]; d2 = D0 + path[n+2] - path[n+1]
        if abs(d1) <= G and abs(d2) <= G: tot += mu[n]*T[d1+G, d2+G]
    return tot
def brute(c, mu, J, T, D0, G):
    best = 1e300
    for path in itertools.product(*[range(-j, j+1) for j in J]):
        best = min(best, cost(path, c, mu, T, D0, G))
    return best
ok = True
for trial in range(6):
    P = 5; D0 = 3; G = 5; T = rng.uniform(0, 1, (2*G+1, 2*G+1)); cells = []
    for _ in range(3):
        cells.append((rng.uniform(0.001, 0.05, P), rng.uniform(0, 1, P-2), rng.integers(1, 5, P)))
    res = run_c(T, cells, P, D0, G)
    for (v, path), (c, mu, J) in zip(res, cells):
        b = brute(c, mu, J, T, D0, G); pc = cost(path, c, mu, T, D0, G)
        good = abs(v - b) < 1e-12 and abs(pc - b) < 1e-12; ok &= good
        print("trial %d: C %.12f  brute force %.12f  cost of returned path %.12f  %s" % (trial, v, b, pc, "ok" if good else "MISMATCH"))
print("ALL OK" if ok else "FAILED")
