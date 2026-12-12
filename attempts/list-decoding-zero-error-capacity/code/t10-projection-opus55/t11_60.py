# Can a 60-word trifferent code of length 11 exist, given that every 40-word length-10
# trifferent code has coordinate counts {13,13,14} and the pair-count matrix N?
# Three coordinates i,k,m of the hypothetical code; M[j][l][p] = #words with (c_i,c_k,c_m)=(j,l,p).
# Exhaustive integer search over all M with the forced 2D marginals.
import itertools
S3 = list(itertools.permutations(range(3)))
def NC(sig):  # pair matrix of the 60-code at a coordinate pair: 7 everywhere, 6 on the graph of sig
    return [[6 if sig[a] == b else 7 for b in range(3)] for a in range(3)]
def n40(E, a, b):
    # 40-code pair matrix entry: 4 if (a is count-14) == (b is count-14), else 5
    return 4 if (a == E[0]) == (b == E[1]) else 5
found = 0
for sik in S3:
    for sim in S3:
        for skm in S3:
            Nik, Nim, Nkm = NC(sik), NC(sim), NC(skm)
            ok = True
            M = {}
            # Shortening at i, symbol j: 40-code on coords (k,m); its count-14 symbol at k is
            # the l with Nik[j][l] = 6, at m the p with Nim[j][p] = 6.
            for j in range(3):
                E = (sik[j], sim[j])
                for l in range(3):
                    for p in range(3):
                        M[j, l, p] = Nkm[l][p] - n40(E, l, p)
            # consistency: M must be a nonnegative array with marginals Nik, Nim, Nkm
            if any(v < 0 for v in M.values()): ok = False
            for j in range(3):
                for l in range(3):
                    if sum(M[j, l, p] for p in range(3)) != Nik[j][l]: ok = False
                for p in range(3):
                    if sum(M[j, l, p] for l in range(3)) != Nim[j][p]: ok = False
            for l in range(3):
                for p in range(3):
                    if sum(M[j, l, p] for j in range(3)) != Nkm[l][p]: ok = False
            # the same relation must hold for shortenings at k and at m
            for l in range(3):
                E = (sik.index(l), skm[l])   # count-14 symbols at i and m of C_{not k:l}
                for j in range(3):
                    for p in range(3):
                        if M[j, l, p] != Nim[j][p] - n40(E, j, p): ok = False
            for p in range(3):
                E = (sim.index(p), skm.index(p))
                for j in range(3):
                    for l in range(3):
                        if M[j, l, p] != Nik[j][l] - n40(E, j, l): ok = False
            if ok:
                found += 1
                print('consistent:', sik, sim, skm)
print('consistent triples of permutations:', found, 'of', 6**3)
