"""Independent floating-point cross-check of the per-cell minima of chain3.py (numpy, trapezoidal table; not rigorous).

For a few cells it reads the weights and masses that were given to the compiled programme, rebuilds the error table
in floating point with a different routine, and repeats the dynamic programme in numpy with offsets within +-6."""
import struct, sys, numpy as np
try:
    from lattice_bounds import mmse_batch          # the floating-point routine delivered earlier
except ImportError:
    from lb_float import mmse_batch
P, D0, G, HINV = 10, 129, 320, 32
def read_cells(fn):
    b = open(fn, "rb").read(); nc, p, d0, g = struct.unpack_from("<4i", b, 0); off = 16; cells = []
    for _ in range(nc):
        c = np.frombuffer(b, "<f8", p, off); off += 8*p; mu = np.frombuffer(b, "<f8", p-2, off); off += 8*(p-2); J = np.frombuffer(b, "<i4", p, off); off += 4*p
        cells.append((c, mu, J))
    return cells
tag = sys.argv[1]; pick = [int(v) for v in sys.argv[2:]]
cells = read_cells("cells_%s.bin" % tag); cert = [l.split() for l in open("out_%s.txt" % tag)]
Jr = 6*HINV; K = 2*Jr + 1; q = np.array([0.254, 0.492, 0.254])
g = (D0 + np.arange(-2*Jr, 2*Jr + 1))/HINV                      # all gaps D0 + (j' - j), in units of 1
G1, G2 = np.meshgrid(g, g, indexing="ij")
Mt = mmse_batch(np.stack([np.zeros(G1.size), G1.ravel(), (G1 + G2).ravel()], 1), q, dy=0.02).reshape(G1.shape)
far = np.abs(g*HINV) > G; Mt[far, :] = 0.0; Mt[:, far] = 0.0     # same convention as the certified table
j = np.arange(-Jr, Jr + 1); dif = j[None, :] - j[:, None] + 2*Jr   # index of gap between offsets (row -> col)
worst = 0.0
for cidx in pick:
    c, mu, J = cells[cidx]
    C = np.add.outer(c[P-2]*j*j, c[P-1]*j*j)
    for p in range(P-3, -1, -1):
        new = np.empty((K, K))
        for a in range(K):
            new[:, a] = (mu[p]*Mt[dif[:, a][:, None], dif[a, :][None, :]] + C[a, :][None, :]).min(1)
        C = new + (c[p]*j*j)[:, None]
    v = C.min(); vc = float(cert[cidx][1]); worst = max(worst, abs(v - vc)/vc)
    print("cell %4d: certified programme %.12f   numpy cross-check %.12f   relative difference %.1e" % (cidx, vc, v, abs(v - vc)/vc), flush=True)
print("largest relative difference: %.1e" % worst)
