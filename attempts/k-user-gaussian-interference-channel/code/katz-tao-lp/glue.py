"""Entropic LP with linear structure and gluing (copy-lemma style).
A configuration = base symbols x_1..x_N (values in a torsion-free abelian group) with a
joint law, linear identities R (forms that vanish identically), and a finite list of
forms.  Every flat of the forms (rational span modulo R) is a random variable; its
entropy depends only on the flat (torsion-free group: rational invertible maps are
bijections).  Valid for ANY joint law: h(0)=0, monotone, submodular on the flat
lattice (meet = intersection of flats, a common function of both arguments).
Law-specific constraints are added per configuration; configurations are linked by
law equalities (a coordinate map that carries the joint law of a sub-tuple in one
configuration to that of a sub-tuple in another)."""
import itertools, sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def canon(v):
    v = [int(x) for x in v]; g = 0
    for x in v: g = int(np.gcd(g, abs(x)))
    if g == 0: return None
    v = [x // g for x in v]
    for x in v:
        if x:
            if x < 0: v = [-y for y in v]
            break
    return tuple(v)

class Config:
    def __init__(self, name, N, rel, forms, sym=()):
        self.name, self.N = name, N
        self.R = np.array(rel, dtype=float).reshape(-1, N) if len(rel) else np.zeros((0, N))
        # orthonormal basis of R
        if self.R.shape[0]:
            u, s, vt = np.linalg.svd(self.R, full_matrices=False)
            self.Rb = vt[s > 1e-9]
        else:
            self.Rb = np.zeros((0, N))
        # quotient coordinates: project forms onto R^perp
        lines, keys = [], {}
        for f in forms:
            c = canon(f)
            if c is None: continue
            q = self.proj(np.array(c, float))
            if np.linalg.norm(q) < 1e-9: continue
            k = self.key(q)
            if k in keys: continue
            keys[k] = len(lines); lines.append(c)
        self.lines = lines; self.keys = keys
        self.Q = np.array([self.proj(np.array(l, float)) for l in lines])
        self.sym = list(sym)
        self._flats()
    def proj(self, v):
        return v - (v @ self.Rb.T) @ self.Rb if self.Rb.shape[0] else v
    def key(self, q):
        i = np.nonzero(np.abs(q) > 1e-9)[0][0]
        q = q / q[i]
        return tuple(np.round(q, 7))
    def lineidx(self, f):
        c = canon(f); q = self.proj(np.array(c, float))
        if np.linalg.norm(q) < 1e-9: return None
        return self.keys.get(self.key(q))
    def closure(self, S):
        S = list(S)
        if not S: return frozenset()
        B = self.Q[S]
        u, s, vt = np.linalg.svd(B, full_matrices=False)
        basis = vt[s > 1e-9]
        res = self.Q - (self.Q @ basis.T) @ basis
        return frozenset(np.nonzero(np.linalg.norm(res, axis=1) < 1e-7)[0].tolist())
    def _flats(self):
        L = len(self.lines)
        flats = {frozenset(): 0}; fl = [frozenset()]; rk = [0]; layer = [frozenset()]
        r = 0
        while layer:
            r += 1; new = []
            for F in layer:
                done = set(F)
                for e in range(L):
                    if e in done: continue
                    G = self.closure(list(F) + [e]); done |= G
                    if G not in flats:
                        flats[G] = len(fl); fl.append(G); rk.append(r); new.append(G)
            layer = new
        self.flats, self.fl, self.rk = flats, fl, rk
        print(self.name, "lines", L, "flats", len(fl), file=sys.stderr)
    def flat_of(self, forms):
        idx = [self.lineidx(f) for f in forms]
        if any(i is None for i in idx):
            raise KeyError("form not in list: %s" % (forms,))
        return self.flats[self.closure(idx)]

class LP:
    def __init__(self):
        self.cfgs = []; self.off = {}; self.nv = 0
        self.ub = []; self.eq = []
        self.parent = None
    def add(self, cfg):
        self.off[cfg.name] = self.nv; self.nv += len(cfg.fl); self.cfgs.append(cfg)
        return cfg
    def var(self, cfg, fi): return self.off[cfg.name] + fi
    def le(self, terms, rhs=0.0): self.ub.append((terms, rhs))
    def equal(self, terms, rhs=0.0): self.eq.append((terms, rhs))
    def polymatroid(self, cfg):
        fl, flats, rk = cfg.fl, cfg.flats, cfg.rk
        v = lambda i: self.var(cfg, i)
        self.equal([(1, v(0))])
        # symmetry orbits (coordinate perms preserving law and R)
        lineperms = []
        for p in cfg.sym:
            lp = []
            for l in cfg.lines:
                w = [0] * cfg.N
                for i in range(cfg.N): w[p[i]] += l[i]
                lp.append(cfg.lineidx(w))
            lineperms.append(lp)
        rep = list(range(len(fl)))
        for fi, F in enumerate(fl):
            for lp in lineperms:
                G = frozenset(lp[e] for e in F); gi = flats[G]
                if gi != fi: self.equal([(1, v(fi)), (-1, v(gi))])
                rep[gi] = min(rep[gi], fi, rep[fi])
        reps = sorted(set(rep[i] for i in range(len(fl)) if rep[i] == i))
        cnt = 0
        for ai in reps:
            A = fl[ai]
            for bi in range(len(fl)):
                B = fl[bi]
                if A <= B or B <= A:
                    if A < B and rk[bi] == rk[ai] + 1: self.le([(1, v(ai)), (-1, v(bi))])
                    continue
                J = flats[cfg.closure(list(A | B))]; I = flats[A & B]
                self.le([(-1, v(ai)), (-1, v(bi)), (1, v(J)), (1, v(I))]); cnt += 1
        print(cfg.name, "submod rows", cnt, file=sys.stderr)
    def indep_blocks(self, cfg, blocks):
        """base coordinate blocks mutually independent (and R must not mix blocks)."""
        for fi, F in enumerate(cfg.fl):
            parts = []
            for Bk in blocks:
                parts.append(frozenset(e for e in F if all(cfg.lines[e][i] == 0 for i in range(cfg.N) if i not in Bk)))
            pi = [cfg.flats[cfg.closure(list(P))] for P in parts]
            if sum(cfg.rk[p] for p in pi) == cfg.rk[fi] and sum(1 for p in pi if p) >= 2:
                self.equal([(1, self.var(cfg, fi))] + [(-1, self.var(cfg, p)) for p in pi if p])
    def cond_indep(self, cfg, A, B, C):
        a = cfg.flat_of(A + C); b = cfg.flat_of(B + C); ab = cfg.flat_of(A + B + C); c = cfg.flat_of(C)
        self.equal([(1, self.var(cfg, a)), (1, self.var(cfg, b)), (-1, self.var(cfg, ab)), (-1, self.var(cfg, c))])
    def law_equal(self, cX, cY, mapping, subcoordsY):
        """mapping: list over Y's coordinates in subcoordsY -> form (vector) in X. The joint law
        of (Y_j : j in subcoordsY) equals that of (mapping[j] evaluated in X). Every flat of Y
        contained in span(subcoordsY) is identified with its image flat in X (if available)."""
        n = 0
        for fi, F in enumerate(cY.fl):
            if not F: continue
            if any(cY.lines[e][i] != 0 for e in F for i in range(cY.N) if i not in subcoordsY):
                continue
            imgs = []
            ok = True
            for e in F:
                w = np.zeros(cX.N)
                for i in subcoordsY: w += cY.lines[e][i] * np.array(mapping[i], float)
                li = cX.lineidx(np.round(w).astype(int)) if np.any(np.abs(w) > 1e-9) else None
                if li is None: ok = False; break
                imgs.append(li)
            if not ok: continue
            G = cX.closure(imgs)
            gi = cX.flats[G]
            if cX.rk[gi] != cY.rk[fi]: continue  # not injective / not represented
            self.equal([(1, self.var(cY, fi)), (-1, self.var(cX, gi))]); n += 1
        print("law_equal", cX.name, cY.name, n, file=sys.stderr)
    def solve(self, obj, sense=1):
        def mat(lst):
            r, c, v, b = [], [], [], []
            for k, (terms, rhs) in enumerate(lst):
                d = {}
                for co, x in terms: d[x] = d.get(x, 0) + co
                for x, co in d.items():
                    if co: r.append(k); c.append(x); v.append(co)
                b.append(rhs)
            return coo_matrix((v, (r, c)), shape=(len(lst), self.nv)).tocsr(), np.array(b)
        Aub, bub = mat(self.ub); Aeq, beq = mat(self.eq)
        cvec = np.zeros(self.nv)
        for co, x in obj: cvec[x] += sense * co
        print("LP vars", self.nv, "ub", Aub.shape[0], "eq", Aeq.shape[0], file=sys.stderr)
        res = linprog(cvec, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=(0, None), method="highs")
        return res
