#!/usr/bin/env python3
"""Entropy LP (Shannon cone + torsion-free group functional dependencies + copy constraints).

Random variables are integer linear forms in 'atoms'.  Torsion-free group (Z^n):
v is a function of a set S iff v lies in the Q-span of S (k v in Z-span(S) and
multiplication by k is injective).  Only true dependencies are imposed, so the
LP is a valid relaxation: any real distribution gives a feasible point.
"""
import itertools, sys
import numpy as np
from fractions import Fraction
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csr_matrix


def rank(vecs):
    if not vecs:
        return 0
    return np.linalg.matrix_rank(np.array(vecs, dtype=float))


class EntLP:
    def __init__(self, names, forms):
        self.names = names
        self.forms = [tuple(f) for f in forms]
        self.n = len(names)
        self.N = (1 << self.n) - 1  # subsets 1..2^n-1 -> column idx-1
        self.idx = {nm: i for i, nm in enumerate(names)}
        self.eq = []   # list of (dict col->coef, rhs)
        self.ub = []   # list of (dict, rhs)  meaning sum <= rhs
        self._closure_cache = {}

    def mask(self, names):
        m = 0
        for nm in names:
            m |= 1 << self.idx[nm]
        return m

    def closure(self, m):
        if m in self._closure_cache:
            return self._closure_cache[m]
        S = [self.forms[i] for i in range(self.n) if m >> i & 1]
        r = rank(S)
        c = m
        for i in range(self.n):
            if not (m >> i & 1):
                if rank(S + [self.forms[i]]) == r:
                    c |= 1 << i
        self._closure_cache[m] = c
        return c

    def shannon(self):
        n, full = self.n, self.N
        rows = []
        for i in range(n):
            rows.append({full: 1, full ^ (1 << i): -1})  # H(N)-H(N-i) >= 0
        for i, j in itertools.combinations(range(n), 2):
            rest = [k for k in range(n) if k != i and k != j]
            for r in range(len(rest) + 1):
                for K in itertools.combinations(rest, r):
                    k = sum(1 << t for t in K)
                    d = {}
                    for mm, cf in ((k | 1 << i, 1), (k | 1 << j, 1), (k | 1 << i | 1 << j, -1), (k, -1)):
                        if mm:
                            d[mm] = d.get(mm, 0) + cf
                    rows.append(d)
        # convert ">= 0" to "<= 0" by negation
        for d in rows:
            self.ub.append(({k: -v for k, v in d.items()}, 0))

    def functional(self):
        for m in range(1, self.N + 1):
            c = self.closure(m)
            if c != m:
                self.eq.append(({c: 1, m: -1}, 0))

    def copy_map(self, mapping):
        """mapping: dict name->name, for a sub-world; impose equal entropies of
        every subset of domain whose image is listed."""
        dom = list(mapping.keys())
        for r in range(1, len(dom) + 1):
            for S in itertools.combinations(dom, r):
                m1 = self.mask(S)
                m2 = self.mask([mapping[s] for s in S])
                if m1 != m2:
                    self.eq.append(({m1: 1, m2: -1}, 0))

    def indep(self, X, Y, Z=()):
        """I(X;Y|Z)=0 with X,Y,Z name lists."""
        mx, my, mz = self.mask(X), self.mask(Y), self.mask(Z)
        d = {}
        for mm, cf in ((mx | mz, 1), (my | mz, 1), (mx | my | mz, -1), (mz, -1)):
            if mm:
                d[mm] = d.get(mm, 0) + cf
        self.eq.append((d, 0))

    def H(self, names):
        return self.mask(names)

    def solve(self, objective, extra_ub=(), extra_eq=()):
        """maximize objective (dict mask->coef) ; returns value and duals."""
        ncol = self.N + 1  # + t variable? objective already in masks
        allub = self.ub + list(extra_ub)
        alleq = self.eq + list(extra_eq)
        A = lil_matrix((len(allub), self.N))
        b = np.zeros(len(allub))
        for r, (d, rhs) in enumerate(allub):
            for k, v in d.items():
                A[r, k - 1] += v
            b[r] = rhs
        Ae = lil_matrix((len(alleq), self.N))
        be = np.zeros(len(alleq))
        for r, (d, rhs) in enumerate(alleq):
            for k, v in d.items():
                Ae[r, k - 1] += v
            be[r] = rhs
        c = np.zeros(self.N)
        for k, v in objective.items():
            c[k - 1] -= v
        res = linprog(c, A_ub=csr_matrix(A), b_ub=b, A_eq=csr_matrix(Ae), b_eq=be,
                      bounds=[(0, None)] * self.N, method="highs")
        return res
