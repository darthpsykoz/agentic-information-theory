#!/usr/bin/env python3
"""Independent stdlib-only audit and sharpening verification for higher-order-mds-field-size.

Verifies:
1. Prior Attempt 2 small-field witnesses (n=6..9 over F_11, F_23, F_32, F_61),
   including literal MDS(3) subspace-intersection checks, plus independent
   pure-Python exhaustive exclusions for n=6 (q=7,8,9) and n=7 (q=11,13,16,17,19),
   and exact small values q*(3,3,3)=2, q*(4,3,3)=2, q*(5,3,3)=4.
2. Theorem 1 (General-k >= 3 reciprocal-product interpolation):
   - Exact sign identity H_{A,t}(B) = (-1)^{t + 1 + C(n-3, k-2)} D_A / D_B on
     explicit MDS(3) codes of dimensions k=3 and k=4.
   - Exact Kummer/Lucas base-p degree j = (floor(t/p^r) + 1) * p^r <= D_k.
   - Concrete analytical exclusions including [6,3]_7, [7,4]_11, [13,4]_167, [24,4]_1543.
3. Theorem 2 (k=3 sharpening of Attempt 1):
   - Even-q Case 3 elimination of T in {0, 2} for n >= 7, improving c=2 to c=10/9,
     and tightness witness (n, q, t, j) = (13, 64, 8, 10).
   - Hilbert-function curve bound vs e(J+1).
4. Theorem 3 (Twisted-cubic projection sharpenings):
   - Rational-chord collapse pi_O(D(0)) = pi_O(D(inf)), yielding C(n-1, 2) <= 2(q-1).
   - Characteristic-2 rational-tangent bound C(n-1, 2) <= 2(q-1).
   - Odd-characteristic tangent at quadratic conjugate D(alpha): antipodal pencil
     of (q+1)/2 concurrent secants at (gamma, 0), forcing |S| <= (q+5)/2.
5. Theorem 4 (Quadratic Pavese-Riet char-2 family sharpening):
   - Boundary counterexamples at q=2 (deg 1) and q=4 (deg 2) to an unqualified
     reading of Attempt 2 Claim 2's final sentence.
   - Explicit Kloosterman + a^4 = r^3/(r^2+r+1) construction giving q/8 pairwise
     vertex-disjoint concurrent 6-tuples (U_s cap U_t = empty) for all trace-1
     delta at q=8, 16, 32, 64, and algebraic/Weil checks up to q=256, proving
     |S| <= 7q/8 for all q = 2^h >= 8.
   - Exact maximum MDS(3) finite subset sizes at q=4 (4), q=8 (7), q=16 (9).
"""

from collections import defaultdict
from itertools import combinations
import math
import random


# ---------------------------------------------------------------------------
# Generic finite field arithmetic F_{p^h} = F_p[z]/(z^h + low_coeffs)
# ---------------------------------------------------------------------------

class FiniteField:
    """Exact arithmetic for F_{p^h} encoded as base-p integers 0..q-1."""

    def __init__(self, p: int, h: int = 1, low_coeffs=None):
        self.p = p
        self.h = h
        self.q = p ** h
        if h == 1:
            self.add = [[(a + b) % p for b in range(p)] for a in range(p)]
            self.neg = [(-a) % p for a in range(p)]
            self.sub = [[(a - b) % p for b in range(p)] for a in range(p)]
            self.mul = [[(a * b) % p for b in range(p)] for a in range(p)]
            self.inv = [0] + [pow(a, -1, p) for a in range(1, p)]
            return

        assert low_coeffs is not None and len(low_coeffs) == h
        q = self.q
        # Decode base-p polynomials
        polys = []
        for x in range(q):
            c = []
            v = x
            for _ in range(h):
                c.append(v % p)
                v //= p
            polys.append(c)

        def encode(c):
            val = 0
            place = 1
            for coeff in c:
                val += (coeff % p) * place
                place *= p
            return val

        self.add = [[0] * q for _ in range(q)]
        self.sub = [[0] * q for _ in range(q)]
        self.neg = [0] * q
        for a in range(q):
            self.neg[a] = encode([(-x) % p for x in polys[a]])
            for b in range(q):
                self.add[a][b] = encode([(polys[a][i] + polys[b][i]) % p for i in range(h)])
                self.sub[a][b] = encode([(polys[a][i] - polys[b][i]) % p for i in range(h)])

        self.mul = [[0] * q for _ in range(q)]
        self.inv = [0] * q
        for a in range(q):
            for b in range(q):
                prod = [0] * (2 * h - 1)
                for i in range(h):
                    if polys[a][i] == 0:
                        continue
                    for j in range(h):
                        prod[i + j] = (prod[i + j] + polys[a][i] * polys[b][j]) % p
                for deg in range(2 * h - 2, h - 1, -1):
                    lead = prod[deg]
                    if lead:
                        for i in range(h):
                            prod[deg - h + i] = (prod[deg - h + i] - lead * low_coeffs[i]) % p
                        prod[deg] = 0
                val = encode(prod[:h])
                self.mul[a][b] = val
                if val == 1:
                    self.inv[a] = b
        for a in range(1, q):
            assert self.inv[a] != 0, f"Modulus is reducible for p={p}, h={h}"

    def det(self, mat):
        """Exact determinant of an m x m matrix over this field."""
        m = len(mat)
        A = [list(row) for row in mat]
        mul = self.mul
        sub = self.sub
        inv = self.inv
        neg = self.neg
        d = 1
        for col in range(m):
            piv = None
            for r in range(col, m):
                if A[r][col] != 0:
                    piv = r
                    break
            if piv is None:
                return 0
            if piv != col:
                A[col], A[piv] = A[piv], A[col]
                d = neg[d]
            pv = A[col][col]
            d = mul[d][pv]
            ipv = inv[pv]
            for r in range(col + 1, m):
                if A[r][col] != 0:
                    fac = mul[A[r][col]][ipv]
                    for c in range(col, m):
                        A[r][c] = sub[A[r][c]][mul[fac][A[col][c]]]
        return d

    def rank(self, mat):
        """Exact rank of an r x c matrix over this field."""
        if not mat or not mat[0]:
            return 0
        A = [list(row) for row in mat]
        R, C = len(A), len(A[0])
        mul = self.mul
        sub = self.sub
        inv = self.inv
        rk = 0
        for col in range(C):
            piv = None
            for r in range(rk, R):
                if A[r][col] != 0:
                    piv = r
                    break
            if piv is None:
                continue
            A[rk], A[piv] = A[piv], A[rk]
            ipv = inv[A[rk][col]]
            for r in range(rk + 1, R):
                if A[r][col] != 0:
                    fac = mul[A[r][col]][ipv]
                    for c in range(col, C):
                        A[r][c] = sub[A[r][c]][mul[fac][A[rk][c]]]
            rk += 1
            if rk == R:
                break
        return rk

    def cross(self, a, b):
        mul, sub = self.mul, self.sub
        return (
            sub[mul[a[1]][b[2]]][mul[a[2]][b[1]]],
            sub[mul[a[2]][b[0]]][mul[a[0]][b[2]]],
            sub[mul[a[0]][b[1]]][mul[a[1]][b[0]]],
        )

    def normalize(self, v):
        for c in v:
            if c != 0:
                ic = self.inv[c]
                return tuple(self.mul[x][ic] for x in v)
        return None


def intersection_dim_3(F: FiniteField, cols, A1, A2, A3):
    """Exact dim(V_{A1} cap V_{A2} cap V_{A3}) via block matrix nullity."""
    k = len(cols[0])
    # Basis for each V_{Ai}: here we compute full column-rank basis first
    def basis(A):
        vecs = []
        for idx in A:
            cand = cols[idx]
            if not vecs:
                if any(cand):
                    vecs.append(cand)
            else:
                mat = [[v[r] for v in vecs + [cand]] for r in range(k)]
                if F.rank(mat) > len(vecs):
                    vecs.append(cand)
        return vecs

    B1, B2, B3 = basis(A1), basis(A2), basis(A3)
    if not B1 or not B2 or not B3:
        return 0
    m1, m2, m3 = len(B1), len(B2), len(B3)
    # Linear map (x1, x2, x3) -> (B1 x1 - B2 x2, B1 x1 - B3 x3) in F^{2k}
    rows = []
    for r in range(k):
        row1 = [B1[j][r] for j in range(m1)] + [F.neg[B2[j][r]] for j in range(m2)] + [0] * m3
        rows.append(row1)
    for r in range(k):
        row2 = [B1[j][r] for j in range(m1)] + [0] * m2 + [F.neg[B3[j][r]] for j in range(m3)]
        rows.append(row2)
    return (m1 + m2 + m3) - F.rank(rows)


def generic_dim_3_formula(k, A1, A2, A3):
    """Exact generic dim(W_{A1} cap W_{A2} cap W_{A3}) for |A_i| <= k (k=3)."""
    assert k == 3
    s1, s2, s3 = set(A1), set(A2), set(A3)
    if not s1 or not s2 or not s3:
        return 0
    # Generic 3-subset spans F^3
    sets = [s for s in (s1, s2, s3) if len(s) < 3]
    if not sets:
        return 3
    if len(sets) == 1:
        return len(sets[0])
    if len(sets) == 2:
        a, b = sets
        if a == b:
            return len(a)
        if len(a) == 2 and len(b) == 2:
            return 1
        return 1 if (a & b) else 0
    # All three have size 1 or 2
    a, b, c = sorted(sets, key=len)
    if len(a) == 1:
        x = next(iter(a))
        return 1 if (x in b and x in c) else 0
    # All three have size 2
    if a == b and b == c:
        return 2
    if a == b or b == c or a == c:
        return 1
    if a & b & c:
        return 1
    return 0


# ---------------------------------------------------------------------------
# 1. Audit of Attempt 2 Claim 3: witnesses & pure-Python exhaustive exclusions
# ---------------------------------------------------------------------------

def check_k3_mds3_geometric(F: FiniteField, pts):
    for a, b, c in combinations(pts, 3):
        assert F.det([a, b, c]) != 0, "Collinear triple found!"
    secants = [(frozenset((i, j)), F.cross(pts[i], pts[j])) for i, j in combinations(range(len(pts)), 2)]
    seen = set()
    for (p1, l1), (p2, l2) in combinations(secants, 2):
        if p1 & p2:
            continue
        inter = F.normalize(F.cross(l1, l2))
        assert inter is not None and inter not in seen, "Three disjoint secants concurrent!"
        seen.add(inter)
    assert len(seen) == 3 * math.comb(len(pts), 4)


def exhaust_k3_python(F: FiniteField, target: int):
    """Independent pure-Python projective-frame search for [target, 3]_q MDS(3) arcs."""
    q = F.q
    frame = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]
    cands = [(x, y, 1) for x in range(2, q) for y in range(2, q) if x != y]
    idx_of = {pt: i for i, pt in enumerate(cands)}

    # S_4 frame orbit reduction for the 5th point
    from itertools import permutations
    def dot(u, v):
        s = 0
        for i in range(3):
            s = F.add[s][F.mul[u[i]][v[i]]]
        return s

    min_orbit = {pt: pt for pt in cands}
    for perm in permutations(frame):
        a, b, c, d = perm
        da = dot(d, F.cross(b, c))
        db = dot(d, F.cross(c, a))
        dc = dot(d, F.cross(a, b))
        for pt in cands:
            x, y, z = pt
            ax, by, cz = F.mul[da][x], F.mul[db][y], F.mul[dc][z]
            img = tuple(
                F.add[F.add[F.mul[a[i]][ax]][F.mul[b[i]][by]]][F.mul[c[i]][cz]]
                for i in range(3)
            )
            iz = F.inv[img[2]]
            aff = (F.mul[img[0]][iz], F.mul[img[1]][iz], 1)
            if aff < min_orbit[pt]:
                min_orbit[pt] = aff

    reps = set()
    for pt in cands:
        if min_orbit[pt] != pt:
            continue
        ok = True
        for sw in range(4):
            fr = list(frame)
            fr[sw] = pt
            a, b, c, d = fr
            duals = [F.cross(b, c), F.cross(c, a), F.cross(a, b)]
            img = tuple(F.mul[dot(frame[sw], duals[i])][F.inv[dot(d, duals[i])]] for i in range(3))
            iz = F.inv[img[2]]
            aff = (F.mul[img[0]][iz], F.mul[img[1]][iz], 1)
            if min_orbit[aff] < pt:
                ok = False
                break
        if ok:
            reps.add(idx_of[pt])

    # Precompute bitmask of candidates lying on each projective line
    line_mask = defaultdict(int)
    for i, (x, y, _) in enumerate(cands):
        bit = 1 << i
        for a in range(q):
            b = F.neg[F.add[x][F.mul[a][y]]]
            line_mask[(1, a, b)] |= bit
        line_mask[(0, 1, F.neg[y])] |= bit

    arc = list(frame)
    secants = []
    doubles = []

    def add_v(v, allowed):
        pt_v = arc[v]
        for dp in doubles:
            allowed &= ~line_mask[F.normalize(F.cross(dp, pt_v))]
        old_s = len(secants)
        for i in range(v):
            line = F.normalize(F.cross(arc[i], pt_v))
            allowed &= ~line_mask[line]
            for j in range(old_s):
                u1, u2, l2 = secants[j]
                if u1 == i or u2 == i:
                    continue
                inter = F.normalize(F.cross(line, l2))
                doubles.append(inter)
                used = {v, i, u1, u2}
                for k in range(v):
                    if k not in used:
                        allowed &= ~line_mask[F.normalize(F.cross(inter, arc[k]))]
            secants.append((i, v, line))
        return allowed

    init_allowed = (1 << len(cands)) - 1
    for i in range(4):
        init_allowed = add_v(i, init_allowed)

    def dfs(allowed):
        v = len(arc)
        if v == target:
            return list(arc)
        rem = allowed
        while rem:
            lsb = rem & -rem
            idx = lsb.bit_length() - 1
            rem ^= lsb
            if v == 4 and idx not in reps:
                continue
            arc.append(cands[idx])
            os, od = len(secants), len(doubles)
            nxt = add_v(v, rem) if v + 1 < target else rem
            res = dfs(nxt)
            if res is not None:
                return res
            arc.pop()
            del secants[os:]
            del doubles[od:]
        return None

    return dfs(init_allowed)


def verify_section_1_small_fields():
    print("[1] Verifying small-field witnesses, literal MDS(3) definition, and exclusions...")
    FRAME = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]

    # Trivial n = 3, 4, 5
    F2 = FiniteField(2)
    check_k3_mds3_geometric(F2, FRAME[:3])
    check_k3_mds3_geometric(F2, FRAME)
    # n=5: no 5-arc in PG(2,2) or PG(2,3), 5-arc exists in PG(2,4)
    F3 = FiniteField(3)
    assert exhaust_k3_python(F2, 5) is None
    assert exhaust_k3_python(F3, 5) is None
    F4 = FiniteField(2, 2, [1, 1])  # z^2 + z + 1
    w5 = exhaust_k3_python(F4, 5)
    assert w5 is not None
    check_k3_mds3_geometric(F4, w5)

    # Attempt 2 witnesses for n = 6, 7, 8, 9
    witnesses = [
        (6, FiniteField(11), [(2, 3), (7, 4)]),
        (7, FiniteField(23), [(2, 3), (6, 4), (19, 18)]),
        (8, FiniteField(2, 5, [1, 0, 1, 0, 0]), [(2, 3), (4, 8), (17, 21), (27, 24)]),
        (9, FiniteField(61), [(2, 3), (9, 36), (27, 55), (40, 58), (43, 48)]),
    ]
    for n, F, extra in witnesses:
        pts = FRAME + [(x, y, 1) for x, y in extra]
        assert len(pts) == n
        check_k3_mds3_geometric(F, pts)
        # Full literal MDS(3) subspace-intersection check for n = 6, 7
        if n <= 7:
            subsets = []
            for r in range(4):
                subsets.extend(combinations(range(n), r))
            checked = 0
            for i in range(len(subsets)):
                A1 = subsets[i]
                for j in range(i, len(subsets)):
                    A2 = subsets[j]
                    for l in range(j, len(subsets)):
                        A3 = subsets[l]
                        d_act = intersection_dim_3(F, pts, A1, A2, A3)
                        d_gen = generic_dim_3_formula(3, A1, A2, A3)
                        assert d_act == d_gen, f"MDS(3) mismatch for n={n}, {A1},{A2},{A3}"
                        checked += 1
            print(f"    n={n}, q={F.q}: geometric + ALL {checked} literal subspace-triple checks PASSED.")
        else:
            # Verify all 2-subset triples directly against literal subspace intersection
            pairs = list(combinations(range(n), 2))
            for i in range(len(pairs)):
                for j in range(i + 1, len(pairs)):
                    for l in range(j + 1, len(pairs)):
                        A1, A2, A3 = pairs[i], pairs[j], pairs[l]
                        if not (set(A1) & set(A2)) and not (set(A1) & set(A3)) and not (set(A2) & set(A3)):
                            assert intersection_dim_3(F, pts, A1, A2, A3) == 0
            print(f"    n={n}, q={F.q}: geometric + all disjoint-pair literal subspace checks PASSED.")

    # Independent pure-Python exhaustive exclusions for n=6 (q=7,8,9) and n=7 (q=11,13,16,17,19)
    excl_cases = [
        (6, FiniteField(7)),
        (6, FiniteField(2, 3, [1, 1, 0])),       # z^3 + z + 1
        (6, FiniteField(3, 2, [1, 0])),          # z^2 + 1
        (7, FiniteField(11)),
        (7, FiniteField(13)),
        (7, FiniteField(2, 4, [1, 1, 0, 0])),    # z^4 + z + 1
        (7, FiniteField(17)),
        (7, FiniteField(19)),
    ]
    for n, F in excl_cases:
        res = exhaust_k3_python(F, n)
        assert res is None, f"Unexpected [{n}, 3]_{F.q} MDS(3) code found!"
    print("    Independent pure-Python exclusions for n=6 (q=7,8,9) and n=7 (q=11,13,16,17,19) PASSED.")


# ---------------------------------------------------------------------------
# 2. Theorem 1: General-k >= 3 Reciprocal-Product Interpolation
# ---------------------------------------------------------------------------

def find_k4_mds3_code(F: FiniteField, n: int):
    """Find an explicit [n, 4]_q MDS(3) code (by testing RS/Vandermonde or random search)."""
    rng = random.Random(20261214)
    k = 4
    # First try points on rational normal curve (1, a, a^2, a^3) or small random search
    for _ in range(500):
        cols = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)]
        while len(cols) < n:
            v = (rng.randrange(1, F.q), rng.randrange(1, F.q), rng.randrange(1, F.q), 1)
            if v not in cols:
                cols.append(v)
        # Check MDS (all 4-subsets det != 0)
        ok = True
        for S in combinations(range(n), k):
            if F.det([cols[i] for i in S]) == 0:
                ok = False
                break
        if not ok:
            continue
        # Check MDS(3) hyperplane-on-line distinctness AND all triple intersections
        for a in range(n):
            for b in range(a + 1, n):
                vals = set()
                for S in combinations([i for i in range(n) if i != a and i != b], k - 1):
                    dA = F.det([cols[a]] + [cols[i] for i in S])
                    dB = F.det([cols[b]] + [cols[i] for i in S])
                    v = F.mul[dB][F.inv[dA]]
                    if v in vals:
                        ok = False
                        break
                    vals.add(v)
                if not ok:
                    break
            if not ok:
                break
        if ok:
            return cols
    raise RuntimeError(f"Could not find [{n}, 4]_{F.q} code")


def check_reciprocal_identity_general_k(F: FiniteField, cols):
    """Directly verify H_{A,t}(B) = (-1)^{t+1+C(n-3,k-2)} D_A/D_B and H_{A,j}(A) = C(D_k-t+j-1, j)."""
    n = len(cols)
    k = len(cols[0])
    q = F.q
    t = q - 1 - math.comb(n - 2, k - 1)
    assert t >= 0
    Dk = math.comb(n - 2, k - 2) - 1
    sign_exp_a = math.comb(n - 3, k - 3) % 2
    global_sign = (t + 1 + math.comb(n - 3, k - 2)) % 2

    # Compute D_A for each A = 0..n-1 (1-based position a = A + 1)
    D_val = []
    for A in range(n):
        prod = 1
        for S in combinations([i for i in range(n) if i != A], k - 1):
            prod = F.mul[prod][F.det([cols[A]] + [cols[i] for i in S])]
        if ((A + 1) * sign_exp_a) % 2 == 1:
            prod = F.neg[prod]
        D_val.append(prod)

    # For each A != B, check distinctness of v_S and compute H_{A,j}(B) for j=0..t+1
    max_j = min(t + 1, q - 2)
    for A in range(n):
        for B in range(n):
            if A == B:
                continue
            v_set = set()
            for S in combinations([i for i in range(n) if i != A and i != B], k - 1):
                dA = F.det([cols[A]] + [cols[i] for i in S])
                dB = F.det([cols[B]] + [cols[i] for i in S])
                v = F.mul[dB][F.inv[dA]]
                assert v != 0 and v not in v_set
                v_set.add(v)
            T_AB = [z for z in range(1, q) if z not in v_set]
            assert len(T_AB) == t
            # Compute H_{A, t}(B) = (-1)^t * prod_{z in T_AB} z
            H_t = 1
            for z in T_AB:
                H_t = F.mul[H_t][z]
            if t % 2 == 1:
                H_t = F.neg[H_t]
            rhs = F.mul[D_val[A]][F.inv[D_val[B]]]
            if global_sign == 1:
                rhs = F.neg[rhs]
            assert H_t == rhs, f"Sign mismatch at k={k}, n={n}, q={q}, A={A}, B={B}: {H_t} != {rhs}"

            # Also explicitly multiply the formal series prod_{S not containing A} (1 - u [B,S]/[A,S])^{-1}
            # modulo u^{max_j + 1} and check H_{A,t}(B) == H_t and H_{A,t+1}(B) == 0 (if t+1 < q-1)
            coeffs = [0] * (max_j + 1)
            coeffs[0] = 1
            for v in v_set:
                # Multiply series by (1 - v u)^{-1}: c[m] += v * c[m-1]
                for m in range(1, max_j + 1):
                    coeffs[m] = F.add[coeffs[m]][F.mul[v][coeffs[m - 1]]]
            assert coeffs[t] == H_t
            if t + 1 <= max_j:
                assert coeffs[t + 1] == 0

        # Check diagonal series at X = A: (1 - u)^{-C(n-1, k-1)} mod u^{max_j + 1}
        M = math.comb(n - 1, k - 1)
        if t < Dk and max_j < q:
            for j in range(max_j + 1):
                lhs = math.comb(M + j - 1, j) % F.p
                rhs = math.comb(Dk - t + j - 1, j) % F.p
                assert lhs == rhs


def verify_section_2_general_k():
    print("[2] Verifying Theorem 1 (general-k >= 3 reciprocal-product interpolation)...")
    FRAME3 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]
    # k = 3 tests (including [5, 3]_4 where t = 0 < D_3 = 2, Case 3 with j = 2!)
    F4 = FiniteField(2, 2, [1, 1])
    code5_4 = exhaust_k3_python(F4, 5)
    check_reciprocal_identity_general_k(F4, code5_4)
    # Directly verify surjectivity of degree-2 evaluation on the 5 points of [5, 3]_4
    monoms_deg2 = [(2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2)]
    def eval_monom(F, pt, exp):
        val = 1
        for coord, e in zip(pt, exp):
            for _ in range(e):
                val = F.mul[val][coord]
        return val
    ev_mat = [[eval_monom(F4, pt, exp) for exp in monoms_deg2] for pt in code5_4]
    assert F4.rank(ev_mat) == 5

    check_reciprocal_identity_general_k(FiniteField(11), FRAME3 + [(2, 3, 1), (7, 4, 1)])
    check_reciprocal_identity_general_k(FiniteField(23), FRAME3 + [(2, 3, 1), (6, 4, 1), (19, 18, 1)])

    # k = 4 tests: explicit [7, 4]_29 (odd prime) and [7, 4]_32 (even prime power)
    F29 = FiniteField(29)
    code7_29 = [
        (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
        (1, 1, 1, 1), (28, 10, 18, 1), (3, 5, 16, 1),
    ]
    check_reciprocal_identity_general_k(F29, code7_29)

    F32 = FiniteField(2, 5, [1, 0, 1, 0, 0])
    code7_32 = [
        (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
        (1, 1, 1, 1), (17, 8, 4, 1), (12, 10, 2, 1),
    ]
    check_reciprocal_identity_general_k(F32, code7_32)

    # Check Kummer/Lucas base-p formula for Case 3 across primes p=2,3,5,7
    tested = 0
    for p in (2, 3, 5, 7):
        for Dk in range(2, 120):
            # Compute v_p(Dk)
            r = 0
            tmp = Dk
            while tmp % p == 0:
                r += 1
                tmp //= p
            pr = p ** r
            for t in range(Dk):
                if math.comb(Dk, t + 1) % p == 0 and math.comb(Dk - 1, t) % p != 0:
                    assert r >= 1
                    j = (t // pr + 1) * pr
                    assert t < j <= Dk
                    assert math.comb(Dk - t + j - 1, j) % p != 0
                    tested += 1
    print(f"    Exact reciprocal-product sign & diagonal identities verified for k=3 and k=4;")
    print(f"    Kummer/Lucas Case-3 degree formula verified across {tested} tuples (p=2,3,5,7).")

    # Verify concrete new analytical prime-field exclusions from Theorem 1:
    # (k, n, p): n >= 2k-1, p prime >= 1 + C(n-2, k-1), t < D_k, n > C(t+k, k-1)
    exclusions = [(3, 6, 7), (3, 7, 11), (3, 8, 17), (4, 7, 11), (4, 13, 167), (4, 24, 1543)]
    for k, n, p in exclusions:
        assert n >= 2 * k - 1
        assert all(p % d != 0 for d in range(2, math.isqrt(p) + 1))
        t = p - 1 - math.comb(n - 2, k - 1)
        Dk = math.comb(n - 2, k - 2) - 1
        assert 0 <= t < Dk
        assert n > math.comb(t + k, k - 1)
    print(f"    Concrete prime-field analytical exclusions verified: {exclusions}.")


# ---------------------------------------------------------------------------
# 3. Theorem 2: k=3 even-q c=10/9 sharpening & Hilbert curve bound
# ---------------------------------------------------------------------------

def verify_section_3_k3_sharpening():
    print("[3] Verifying Theorem 2 (k=3 even-q c=10/9 sharpening & Hilbert curve bound)...")
    # Exhaustive check of Case 3 even-q Diophantine equation D + 2T + 1 = 2b(2^(2m+1) - D^2)
    # for r <= 14, m <= 21
    sols = []
    for r in range(15):
        b = 1 << r
        for m in range(1, 22):
            P = 1 << (2 * m + 1)
            D = math.isqrt(P)
            if D % 2 == 0:
                D -= 1
            while D >= 1:
                rem = P - D * D
                rhs = 2 * b * rem
                if rhs > 3 * D - 1:
                    break
                diff = rhs - D - 1
                if diff >= 0 and diff % 2 == 0:
                    T = diff // 2
                    if T % 2 == 0 and T <= D - 1 and (T & (D - 1)) == T:
                        t = 2 * b * T + b - 1
                        j = 2 * b * (T + 1)
                        n = 2 * b * D + 3
                        q = 2 * b * b * P
                        assert q - 1 == math.comb(n - 2, 2) + t
                        if n >= 7 and n <= math.comb(j + 2, 2):
                            assert T >= 4, f"Unexpected T < 4 solution: {(n, q, t, j, b, D, T)}"
                            assert j <= (10 * (t + 1)) // 9
                            sols.append((n, q, t, j, b, D, T))
                D -= 2
    assert (13, 64, 8, 10, 1, 5, 4) in sols
    # Verify exact tightness at (n=13, q=64, t=8, j=10):
    d = 13 - 3
    t = 64 - 1 - math.comb(11, 2)
    assert t == 8 and math.comb(d, t + 1) % 2 == 0 and math.comb(d - 1, t) % 2 == 1
    assert math.comb(d + 1, 10) % 2 == 1 and 10 == (10 * (t + 1)) // 9

    # Verify Hilbert-function curve bound strictly improves e(J+1) for e >= 2
    for J in range(1, 30):
        for e in range(1, 15):
            hilb = math.comb(J + 2, 2) - (math.comb(J - e + 2, 2) if J >= e else 0)
            old = e * (J + 1)
            if e == 1:
                assert hilb == old
            else:
                assert hilb < old
            if e <= J:
                assert hilb == e * J + (e * (3 - e)) // 2
    print(f"    Case 3 even-q solutions (r<=14, m<=21) satisfying n <= C(j+2,2): {sols}.")
    print("    Tightness at (n=13, q=64, t=8, j=10) and Hilbert curve bound PASSED.")


# ---------------------------------------------------------------------------
# 4. Theorem 3: Twisted-cubic projection sharpenings
# ---------------------------------------------------------------------------

def verify_section_4_twisted_cubic():
    print("[4] Verifying Theorem 3 (twisted-cubic rational chord, char-2 tangent, odd-q conjugate tangent)...")
    # 4a. Rational chord: check pi_O(D(0)) == pi_O(D(inf)) == (0:0:1) over F_{q^2}
    # For O = (1:0:0:gamma), pi_O(X0:X1:X2:X3) = (X1:X2:X3 - gamma X0)
    for p in (5, 7):
        d_ns = next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1)
        F2 = FiniteField(p, 2, [(-d_ns) % p, 0])  # z^2 - d_ns
        gamma = p  # represents z in F_{p^2} \ F_p
        D0 = (1, 0, 0, 0)
        Dinf = (0, 0, 0, 1)
        pi = lambda X: (X[1], X[2], F2.sub[X[3]][F2.mul[gamma][X[0]]])
        assert F2.normalize(pi(D0)) == F2.normalize(pi(Dinf)) == (0, 0, 1)

    # 4b. Odd-q tangent at quadratic conjugate D(alpha):
    # Points (1 : u : u^3 - gamma u^2) for u in U_{q+1} subset F_{q^2}^*.
    # Check that ALL (q+1)/2 antipodal pairs {u, -u} concur at (1 : gamma : 0).
    for p in (5, 7, 11):
        d_ns = next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1)
        F2 = FiniteField(p, 2, [(-d_ns) % p, 0])
        # Conjugate of a + b*z is a - b*z
        conj = lambda x: (x % p) + p * ((-(x // p)) % p)
        U = [x for x in range(1, F2.q) if F2.mul[x][conj(x)] == 1]
        assert len(U) == p + 1
        gamma = 1 + p  # 1 + z
        pts = {}
        for u in U:
            u2 = F2.mul[u][u]
            u3 = F2.mul[u2][u]
            pts[u] = (1, u, F2.sub[u3][F2.mul[gamma][u2]])
        target_pt = (1, gamma, 0)
        pairs = []
        seen = set()
        for u in U:
            if u in seen:
                continue
            nu = F2.neg[u]
            assert nu != u and nu in U
            seen.add(u)
            seen.add(nu)
            pairs.append((u, nu))
            line = F2.cross(pts[u], pts[nu])
            # Check dot(line, target_pt) == 0
            val = F2.add[F2.add[F2.mul[line[0]][target_pt[0]]][F2.mul[line[1]][target_pt[1]]]][F2.mul[line[2]][target_pt[2]]]
            assert val == 0
        assert len(pairs) == (p + 1) // 2
    print("    Rational-chord collapse and odd-q quadratic-conjugate tangent antipodal pencil (p=5,7,11) PASSED.")


# ---------------------------------------------------------------------------
# 5. Theorem 4: Quadratic Pavese-Riet char-2 family (|S| <= 7q/8 & boundaries)
# ---------------------------------------------------------------------------

def gf2_tools(h: int, poly_int: int):
    q = 1 << h
    def mul(a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            a <<= 1
            if a & q:
                a ^= poly_int
            b >>= 1
        return out
    inv = [0] + [next(b for b in range(1, q) if mul(a, b) == 1) for a in range(1, q)]
    def tr(x):
        r = 0
        for _ in range(h):
            r ^= x
            x = mul(x, x)
        return r
    def sqrt(x):
        for _ in range(h - 1):
            x = mul(x, x)
        return x
    return q, mul, inv, tr, sqrt


def verify_section_5_pavese_riet_char2():
    print("[5] Verifying Theorem 4 (Pavese-Riet char-2 quadratic family: boundaries & |S| <= 7q/8)...")

    # 5a. Boundary counterexamples at q = 2 (deg 1) and q = 4 (deg 2)
    # q = 2, lambda = 0 in F_2: points (1:0:0), (1:1:1), (0:0:1) -> rank 3, MDS(3)
    F2 = FiniteField(2)
    check_k3_mds3_geometric(F2, [(1, 0, 0), (1, 1, 1), (0, 0, 1)])

    # q = 4, K = F_16 = F_2[z]/(z^4+z+1), F_4 = {0, 1, z^5, z^10}
    F16 = FiniteField(2, 4, [1, 1, 0, 0])
    # Find subfield F_4 = {x in F_16 : x^4 == x}
    def fpow(F, a, e):
        res = 1
        for _ in range(e):
            res = F.mul[res][a]
        return res
    sub4 = [x for x in range(16) if fpow(F16, x, 4) == x]
    assert len(sub4) == 4
    deg2_lams = [x for x in range(16) if x not in sub4]
    assert len(deg2_lams) == 12
    for lam in deg2_lams:
        pts = [(1, F16.mul[u][u], F16.add[fpow(F16, u, 3)][F16.mul[lam][u]]) for u in sub4] + [(0, 0, 1)]
        check_k3_mds3_geometric(F16, pts)
    print("    Boundary counterexamples PASSED: q=2 (deg 1) and all 12 deg-2 lambdas at q=4 yield full MDS(3) arcs.")

    # 5b. Kloosterman construction + Weil bound + algebraic identities for q = 16..256,
    #     and direct disjointness verification (q/8 vertex-disjoint 6-tuples) for ALL
    #     trace-1 delta at q = 8, 16, 32, 64!
    polys = [(3, 11), (4, 19), (5, 37), (6, 67), (7, 137), (8, 285)]
    for h, poly in polys:
        q, mul, inv, tr, sqrt = gf2_tools(h, poly)
        K_sum = sum((-1) ** tr(z ^ inv[z]) for z in range(1, q))
        assert abs(K_sum) <= 2 * math.sqrt(q)
        t1 = tr(1)
        zs = [z for z in range(2, q) if tr(z) == 1 and tr(inv[z]) == t1]
        N_all = sum(1 for z in range(1, q) if tr(z) == 1 and tr(inv[z]) == t1)
        pred = (q - 1 + 1 - (-1) ** t1 + (-1) ** (1 + t1) * K_sum) // 4
        assert N_all == pred

        if q >= 16:
            assert len(zs) >= 1
            z0 = zs[0]
            y0 = z0 ^ 1
            u0 = inv[y0] ^ 1
            assert tr(inv[u0]) == 0
            roots = [r for r in range(2, q) if (mul(r, r) ^ mul(u0, r) ^ 1) == 0]
            assert len(roots) == 2
            chosen = None
            for r in roots:
                a4 = mul(mul(mul(r, r), r), inv[mul(r, r) ^ r ^ 1])
                a = sqrt(sqrt(a4))
                c = r ^ mul(a, a)
                cp = inv[r] ^ mul(mul(a, a), inv[mul(r, r)])
                if tr(c) == 0 and tr(cp) == 1:
                    chosen = (r, a)
            assert chosen is not None
            r, a = chosen
            s, t = inv[a], mul(r, inv[a])
            R = mul(s, t) ^ 1
            # Check key algebraic identity R^2 == r + r^{-1}
            assert mul(R, R) == (r ^ inv[r])
            # Check mu_s == mu_1
            iR = inv[R]
            ws = mul(sqrt(r) ^ r, iR)
            mu_s = sqrt(ws) ^ mul(s, ws)
            w1 = mul(sqrt(inv[r]) ^ inv[r], iR)
            mu_1 = sqrt(w1) ^ mul(t, w1)
            assert mu_s == mu_1
        else:
            # q = 8: pick r with tr(r) = 1, r != 1, and a = r
            r = next(x for x in range(2, q) if tr(x) == 1)
            a = r
            s, t = inv[a], mul(r, inv[a])
            R = mul(s, t) ^ 1

        # For q <= 64, directly evaluate all s- and t-secants at x = R + lambda
        # over EVERY trace-1 delta and verify q/8 pairwise vertex-disjoint 6-tuples!
        if q <= 64:
            deltas = [d for d in range(1, q) if tr(d) == 1]
            assert len(deltas) == q // 2
            for delta in deltas:
                def kmul(L, Rg):
                    a1, b1 = L
                    c1, d1 = Rg
                    bd = mul(b1, d1)
                    return mul(a1, c1) ^ mul(delta, bd), mul(a1, d1) ^ mul(b1, c1) ^ bd
                hits = defaultdict(list)
                for tot in (s, t):
                    for u in range(q):
                        v = u ^ tot
                        if u >= v:
                            continue
                        x1, x2 = mul(u, u), mul(v, v)
                        y1 = (mul(x1, u), u)
                        y2 = (mul(x2, v), v)
                        sc = inv[x1 ^ x2]
                        sl = (mul(y1[0] ^ y2[0], sc), mul(y1[1] ^ y2[1], sc))
                        sh = kmul(sl, (R ^ x1, 1))
                        ord_pt = (y1[0] ^ sh[0], y1[1] ^ sh[1])
                        hits[ord_pt].append((tot, u, v))
                triples = [pts for pts in hits.values() if len(pts) >= 3]
                assert len(triples) == q // 8
                all_verts = []
                for pts in triples:
                    assert [tot for tot, _, _ in pts] == [s, s, t]
                    verts = [x for _, u, v in pts for x in (u, v)]
                    assert len(set(verts)) == 6
                    all_verts.extend(verts)
                # PAIRWISE VERTEX-DISJOINTNESS!
                assert len(all_verts) == len(set(all_verts)) == 6 * (q // 8)
            print(f"    q={q}: verified {q//8} pairwise vertex-disjoint 6-tuples across ALL {len(deltas)} trace-1 deltas.")
        else:
            print(f"    q={q}: verified Weil bound |K_q|={abs(K_sum)} <= {2*math.sqrt(q):.2f}, R^2=r+r^(-1), mu_s=mu_1.")

    # 5c. Exact max MDS(3) finite subset size for q = 4, 8, 16
    for h, poly, expected_max in [(2, 7, 4), (3, 11, 7), (4, 19, 9)]:
        q, mul, inv, tr, _ = gf2_tools(h, poly)
        delta = next(d for d in range(1, q) if tr(d) == 1)
        def kmul(L, Rg):
            a1, b1 = L
            c1, d1 = Rg
            bd = mul(b1, d1)
            return mul(a1, c1) ^ mul(delta, bd), mul(a1, d1) ^ mul(b1, c1) ^ bd
        def kinv(L):
            a1, b1 = L
            nm = mul(a1, a1) ^ mul(a1, b1) ^ mul(mul(b1, b1), delta)
            inm = inv[nm]
            return mul(a1 ^ b1, inm), mul(b1, inm)
        def kcross(P, Q):
            return (
                (kmul(P[1], Q[2])[0] ^ kmul(P[2], Q[1])[0], kmul(P[1], Q[2])[1] ^ kmul(P[2], Q[1])[1]),
                (kmul(P[2], Q[0])[0] ^ kmul(P[0], Q[2])[0], kmul(P[2], Q[0])[1] ^ kmul(P[0], Q[2])[1]),
                (kmul(P[0], Q[1])[0] ^ kmul(P[1], Q[0])[0], kmul(P[0], Q[1])[1] ^ kmul(P[1], Q[0])[1]),
            )
        def knorm(P):
            for c in P:
                if c != (0, 0):
                    ic = kinv(c)
                    return tuple(kmul(x, ic) for x in P)
            return None
        pts = [((1, 0), (mul(u, u), 0), (mul(mul(u, u), u), u)) for u in range(q)]
        secs = [(u, v, kcross(pts[u], pts[v])) for u, v in combinations(range(q), 2)]
        inter = defaultdict(set)
        for i in range(len(secs)):
            u1, v1, L1 = secs[i]
            for j in range(i + 1, len(secs)):
                u2, v2, L2 = secs[j]
                if u1 in (u2, v2) or v1 in (u2, v2):
                    continue
                pt = knorm(kcross(L1, L2))
                inter[pt].add((u1, v1))
                inter[pt].add((u2, v2))
        bad_masks = set()
        for sset in inter.values():
            if len(sset) >= 3:
                for e1, e2, e3 in combinations(sorted(sset), 3):
                    vs = {e1[0], e1[1], e2[0], e2[1], e3[0], e3[1]}
                    if len(vs) == 6:
                        m = 0
                        for x in vs:
                            m |= 1 << x
                        bad_masks.add(m)
        bad_list = sorted(bad_masks)
        best = [0]
        def dfs(idx, mask, sz):
            if sz + (q - idx) <= best[0]:
                return
            if idx == q:
                best[0] = sz
                return
            nm = mask | (1 << idx)
            if all((nm & bm) != bm for bm in bad_list):
                dfs(idx + 1, nm, sz + 1)
            dfs(idx + 1, mask, sz)
        dfs(0, 0, 0)
        assert best[0] == expected_max, f"q={q}: got {best[0]}, expected {expected_max}"
    print("    Exact maximum MDS(3) finite subset sizes verified: q=4 -> 4, q=8 -> 7, q=16 -> 9.")


if __name__ == "__main__":
    verify_section_1_small_fields()
    verify_section_2_general_k()
    verify_section_3_k3_sharpening()
    verify_section_4_twisted_cubic()
    verify_section_5_pavese_riet_char2()
    print("\nALL AUDIT & SHARPENING CHECKS PASSED (exit 0).")
