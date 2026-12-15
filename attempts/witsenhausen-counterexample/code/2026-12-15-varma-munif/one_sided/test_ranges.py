"""Sanity check of the range lemma: the dynamic-programme minimum must not change when every range is enlarged."""
import struct, subprocess, numpy as np
P, D0, G = 10, 129, 320
def read_cells(fn):
    b = open(fn, "rb").read(); nc, p, d0, g = struct.unpack_from("<4i", b, 0); off = 16; cells = []
    for _ in range(nc):
        c = np.frombuffer(b, "<f8", p, off); off += 8*p; mu = np.frombuffer(b, "<f8", p-2, off); off += 8*(p-2); J = np.frombuffer(b, "<i4", p, off); off += 4*p
        cells.append((c, mu, J))
    return cells
cells = read_cells("cells_n256.bin"); pick = [0, 77, 150, 233]
with open("cells_rt.bin", "wb") as f:
    f.write(struct.pack("<4i", len(pick), P, D0, G))
    for i in pick:
        c, mu, J = cells[i]; f.write(c.tobytes()); f.write(mu.tobytes()); f.write(np.full(P, 520, "<i4").tobytes())
subprocess.run(["./dp3", "table_n256.bin", "cells_rt.bin", "out_rt.txt"], check=True)
ref = [l.split() for l in open("out_n256.txt")]
for l, i in zip(open("out_rt.txt"), pick):
    t = l.split(); print("cell %3d: certified ranges (max %d steps) -> %s ;  all ranges 520 steps (16.25) -> %s ; equal: %s" % (i, max(cells[i][2]), ref[i][1], t[1], ref[i][1] == t[1]))
