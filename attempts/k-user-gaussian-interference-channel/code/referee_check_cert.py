"""Referee's independent exact checker for kt_cert.json (Q7 certificate).
Written from scratch: subspace equality by rank tests (Fraction Gaussian elimination),
row validity re-derived from first principles, Z-lattice checks via Smith normal form.
Usage: python3 referee_check_cert.py path/to/kt_cert.json
"""
import json, sys
from fractions import Fraction as F
from math import gcd

N = 5  # coordinates a,b,c,d,t
NAMES = "abcdt"

def rank(vecs):
    M = [[F(x) for x in v] for v in vecs]
    r = 0
    for col in range(N):
        piv = None
        for i in range(r, len(M)):
            if M[i][col] != 0: piv = i; break
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(len(M)):
            if i != r and M[i][col] != 0:
                f = M[i][col] / M[r][col]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        r += 1
    return r

def subset(A, B):          # span(A) <= span(B)
    return rank(list(B) + list(A)) == rank(B)
def same(A, B):
    return subset(A, B) and subset(B, A)

def smith_prod(vecs):
    """product of nonzero invariant factors of integer matrix (= index of Z-lattice in its saturation)"""
    M = [list(map(int, v)) for v in vecs if any(v)]
    if not M: return 1
    M = [r[:] for r in M]; m, n = len(M), N
    prod = 1; k = 0
    while k < min(m, n):
        # find nonzero entry with smallest abs in submatrix
        ent = [(abs(M[i][j]), i, j) for i in range(k, m) for j in range(k, n) if M[i][j] != 0]
        if not ent: break
        _, i, j = min(ent)
        M[k], M[i] = M[i], M[k]
        for row in M: row[k], row[j] = row[j], row[k]
        done = False
        while not done:
            done = True
            p = M[k][k]
            for i in range(k + 1, m):
                q = M[i][k] // p
                M[i] = [x - q * y for x, y in zip(M[i], M[k])]
                if M[i][k] != 0:
                    done = False
            for j in range(k + 1, n):
                q = M[k][j] // p
                for row in M: row[j] -= q * row[k]
                if M[k][j] != 0: done = False
            if not done:
                ent = [(abs(M[i][j]), i, j) for i in range(k, m) for j in range(k, n) if M[i][j] != 0 and (i == k or j == k)]
                _, i, j = min(ent)
                M[k], M[i] = M[i], M[k]
                for row in M: row[k], row[j] = row[j], row[k]
                continue
            # divisibility of rest
            bad = [(i, j) for i in range(k + 1, m) for j in range(k + 1, n) if M[i][j] % p != 0]
            if bad:
                i, j = bad[0]
                M[k] = [x + y for x, y in zip(M[k], M[i])]
                done = False
        prod *= abs(M[k][k]); k += 1
    return prod

def zsub(A, B):            # Z-lattice(A) <= Z-lattice(B)
    if not subset(A, B): return False
    return smith_prod(list(B) + list(A)) == smith_prod(B)

def fmt(forms):
    out = []
    for f in forms:
        s = ""
        for i, c in enumerate(f):
            if c: s += ("+" if c > 0 else "-") + ("" if abs(c) == 1 else str(abs(c))) + NAMES[i]
        out.append(s.lstrip("+"))
    return "(" + ",".join(out) + ")"

E = [[int(i == j) for j in range(N)] for i in range(N)]
a, b, c, d, t = E
def lc(*pairs):
    v = [0] * N
    for co, f in pairs: v = [x + co * y for x, y in zip(v, f)]
    return v

# Construction facts (derived by the referee from the copy construction):
# step1: c copy of b over a -> I(b;c|a)=0 ; (a,b,c)~(a,c,b)
# step2: d copy of a over (b,c) -> I(a;d|b,c)=0 ; (a,b,c,d)~(d,b,c,a) ; (a,b,c,d)~(a,c,b,d)
# step3: (a',b') copy of (a,b) over (a+b,c,d), a'=a+t, b'=b-t -> I(a,b; a',b' | a+b,c,d)=0 ;
#        (a,b,c,d,t)~(a+t,b-t,c,d,-t)
CI = [([b], [c], [a]), ([a], [d], [b, c]), ([a, b], [lc((1, a), (1, t)), lc((1, b), (-1, t))], [lc((1, a), (1, b)), c, d])]
MAPS = {
    "s0": ([a, c, b, d, None]),
    "s1": ([d, b, c, a, None]),
    "s2": ([lc((1, a), (1, t)), lc((1, b), (-1, t)), c, d, lc((-1, t),)]),
}
def image(mp, f):
    v = [0] * N
    for i, co in enumerate(f):
        if co:
            if mp[i] is None: return None
            v = [x + co * y for x, y in zip(v, mp[i])]
    return v

# ---- canonical bookkeeping of entropy terms by Q-span (rank equality), track Z-lattices
classes = []   # list of representative form-lists
lattices = []  # list of lists of form-lists seen per class
def cls(forms):
    forms = [list(f) for f in forms if any(f)]
    for k, rep in enumerate(classes):
        if same(rep, forms):
            lattices[k].append(forms); return k
    classes.append(forms); lattices.append([forms]); return len(classes) - 1

cert = json.load(open(sys.argv[1]))
claim = [F(x) for x in cert["claim"]]
total = {}
counts = {}
zissues = []
for idx, row in enumerate(cert["rows"]):
    w = F(row["w"])
    terms = [(F(co), [list(f) for f in forms]) for co, forms in row["terms"]]
    # collapse
    coeff = {}
    for co, forms in terms:
        k = cls(forms) if any(any(x) for x in forms) else -1
        coeff[k] = coeff.get(k, 0) + co
    coeff = {k: v for k, v in coeff.items() if v != 0 and k != -1}
    kind = None
    if row["kind"] == "nn":
        assert w >= 0 and (not coeff or (len(coeff) == 1 and list(coeff.values())[0] > 0)); kind = "nn"
    elif row["kind"] == "ub":
        assert w >= 0, idx
        # expression E <= 0 must be a valid Shannon inequality: either mono or submod
        neg = [(co, forms) for co, forms in terms if co < 0]
        pos = [(co, forms) for co, forms in terms if co > 0]
        if len(neg) == 1 and len(pos) == 1 and neg[0][0] == -1 and pos[0][0] == 1:
            assert subset(pos[0][1], neg[0][1]), idx
            kind = "mono"
            if not zsub(pos[0][1], neg[0][1]): zissues.append((idx, "mono"))
        else:
            assert len(neg) == 2 and all(co == -1 for co, _ in neg) and 1 <= len(pos) <= 2 and all(co == 1 for co, _ in pos), idx
            A, B = neg[0][1], neg[1][1]
            ok = False
            Ps = [p[1] for p in pos] + ([[]] if len(pos) == 1 else [])
            for J, M in ((Ps[0], Ps[1]), (Ps[1], Ps[0])):
                if same(J, A + B) and (not M or (subset(M, A) and subset(M, B))):
                    ok = True
                    if not (zsub(J, A + B) and (not M or (zsub(M, A) and zsub(M, B)))): zissues.append((idx, "submod"))
                    break
            assert ok, ("bad submod", idx)
            kind = "submod"
    else:
        if row["rhs"] not in (0, 0.0):
            # normalization row h(a-b)=1, irrelevant for the homogeneous identity
            assert len(coeff) == 1 and same(classes[list(coeff)[0]], [lc((1, a), (-1, b))]); kind = "norm"
        else:
            def match(target):
                tc = {}
                for co, forms in target:
                    k = cls(forms) if forms else -1
                    tc[k] = tc.get(k, 0) + co
                tc = {k: v for k, v in tc.items() if v != 0 and k != -1}
                return tc == coeff or {k: -v for k, v in tc.items()} == coeff
            if match([(1, [lc((1, a), (-1, b))]), (-1, [a, b])]): kind = "DI"
            for (A, B, C) in CI:
                if kind is None and match([(1, A + C), (1, B + C), (-1, A + B + C), (-1, C)]): kind = "CI"
            if kind is None and len(coeff) == 2 and sorted(coeff.values()) == [-1, 1]:
                k1, k2 = list(coeff)
                for nm, mp in MAPS.items():
                    for X, Y in ((k1, k2), (k2, k1)):
                        img = [image(mp, f) for f in classes[X]]
                        if None in img: continue
                        if same(img, classes[Y]):
                            kind = "law-" + nm
                            # Z-level: lattices of the listed forms in this row
                            fx = [fr for co, fr in terms if cls(fr) == X][0]; fy = [fr for co, fr in terms if cls(fr) == Y][0]
                            imgx = [image(mp, f) for f in fx]
                            if not (zsub(imgx, fy) and zsub(fy, imgx)): zissues.append((idx, kind))
                            break
                    if kind: break
            assert kind is not None, ("unrecognized equality", idx, row)
    counts[kind.split("-")[0]] = counts.get(kind.split("-")[0], 0) + 1
    if kind == "norm": continue
    sgn = -1 if row["kind"] == "ub" else 1
    for k, v in coeff.items():
        total[k] = total.get(k, 0) + sgn * w * v

tgt = {}
for co, f in ((claim[0], [a]), (claim[1], [b]), (claim[2], [lc((1, a), (1, b))]), (-claim[3], [lc((1, a), (-1, b))])):
    k = cls(f); tgt[k] = tgt.get(k, 0) + co
res = {k: total.get(k, 0) - tgt.get(k, 0) for k in set(total) | set(tgt)}
res = {k: v for k, v in res.items() if v != 0}
print("rows:", len(cert["rows"]), "kinds:", counts)
print("distinct entropy terms (Q-spans):", len(classes))
if res:
    for k, v in res.items(): print("RESIDUAL", fmt(classes[k]), v)
    print("FAILED"); sys.exit(1)
print("identity exact: sum_rows == %s h(a)+%s h(b)+%s h(a+b) - %s h(a-b)" % tuple(claim))
# Z-lattice diagnostics
multi = []
for k, lst in enumerate(lattices):
    base = lst[0]
    idxs = set(smith_prod(x) for x in lst)
    eqall = all(zsub(x, base) and zsub(base, x) for x in lst)
    if not eqall or idxs != {1}: multi.append((fmt(base), sorted(idxs), eqall))
print("row-level Z issues:", zissues)
print("terms whose listed forms are non-saturated or differ as Z-lattices:", len(multi))
for m in multi: print("  ", m)
