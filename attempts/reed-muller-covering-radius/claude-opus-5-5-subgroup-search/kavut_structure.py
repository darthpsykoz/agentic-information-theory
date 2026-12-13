# Structure of Kavut's 13 nonlinearity-996 functions as coset vectors b in
# {0,1}^89 (b_j = f(g^j H), |H| = 23): orbit sizes under the symmetry group
# G = {j -> c j + e : c in <2> mod 89, e in Z/89} (order 979) of the model,
# stabilisers in the full affine group AGL(1,89), and R-profiles.
# usage: python3 kavut_structure.py TTs11.txt
import sys
from gf import EXP, gauss_matrix

blocks = open(sys.argv[1]).read().split("TT #")[1:]
vecs = []
for blk in blocks:
    bits = list(map(int, blk.split("\n", 1)[1].split()))[:2048]
    vecs.append(tuple(bits[EXP[j]] for j in range(89)))
D = sorted({pow(2, k, 89) for k in range(11)})
canon = {}
def orbit_rep(v, mults):
    best = None
    for c in mults:
        for e in range(89):
            w = tuple(v[(c * j + e) % 89] for j in range(89))  # w_j = v_{cj+e}
            if best is None or w < best:
                best = w
    return best
reps = [orbit_rep(v, D) for v in vecs]
print("distinct orbits of the 13 vectors under the order-979 group:", len(set(reps)))
allmult = range(1, 89)
reps_full = [orbit_rep(v, allmult) for v in vecs]
print("distinct orbits under AGL(1,89) (not a symmetry of the model):", len(set(reps_full)))
for v in vecs:
    stab = [(c, e) for c in allmult for e in range(89)
            if (c, e) != (1, 0) and all(v[(c * j + e) % 89] == v[j] for j in range(89))]
    print("weight", sum(v), "nontrivial AGL(1,89) stabiliser:", stab[:6])
S = gauss_matrix(23)
eta = S[0]
t = [(x + 1) // 8 for x in eta]
for v in vecs[:3]:
    s = [1 - 2 * x for x in v]
    R = [sum(t[(i + j) % 89] * s[j] for j in range(89)) for i in range(89)]
    print("R histogram", {r: R.count(r) for r in sorted(set(R))})
