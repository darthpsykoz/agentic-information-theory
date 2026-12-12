"""Symmetries of the tight Ingleton chamber: the swaps i<->j and k<->l fix J and permute the
ten coordinates c_s.  (Variable labels i,j,k,l = 0,1,2,3.)"""
import json
import sys

# coordinate permutations (0-based s indices)
SIJ = [0, 1, 3, 2, 4, 5, 7, 6, 9, 8]   # c3<->c4, c7<->c8, c9<->c10
SKL = [0, 1, 2, 3, 5, 4, 8, 9, 6, 7]   # c5<->c6, c7<->c9, c8<->c10
VAR_IJ = {0: 1, 1: 0, 2: 2, 3: 3}
VAR_KL = {0: 0, 1: 1, 2: 3, 3: 2}


def act(perm, d):
    return tuple(d[perm[s]] for s in range(10))


def orbit(d):
    d = tuple(d)
    a = act(SIJ, d)
    b = act(SKL, d)
    return {d, a, b, act(SKL, a)}


def rep(d):
    return min(orbit(d))


def map_scheme(scheme, varmap):
    """Relabel a copy scheme by a permutation of the 4 base variables (new vars unchanged)."""
    f = lambda v: varmap.get(v, v)
    return [(tuple(sorted(f(a) for a in A)), tuple(sorted(f(b) for b in B))) for A, B in scheme]


if __name__ == "__main__":
    U = json.load(open(sys.argv[1]))["uncertified"]
    reps = sorted({rep(u) for u in U})
    print(len(U), "uncertified;", len(reps), "orbits")
    for r in reps:
        print(list(r))
