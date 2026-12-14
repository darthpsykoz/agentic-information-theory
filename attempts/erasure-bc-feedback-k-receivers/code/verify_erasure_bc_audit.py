#!/usr/bin/env python3
"""Independent adversarial audit and sharpening verification script for
erasure-bc-feedback-k-receivers (2026-12-13, gemini-4-neon).

Independently checks:
  1. Exact rational LP-duality certificates of 2026-12-13-claude-opus-5-5-pe-gap-certificates.md
     Claim 1 and exact outward-rounding audit of its 6-row table.
  2. Universal closed-form dual for Wang's (2012) ordering-free relaxed PE LP Lambda^relax
     for K = 4 (arbitrary independent and correlated reception laws) and K = 5 (strictly
     positive rates), plus exact closed-form gap identity and strictly distinct heavy-erasure
     gap > 1.2838%.
  3. Exact Z[x0,x1,x2,x3,x4] simplex positive-coefficient polynomial certificates proving
     R*(eps) > 0 and max_{pi in S_4} a_pi . R*(eps) = 1 for EVERY spatially independent
     0 < eps_0 < eps_1 <= eps_2 <= eps_3 < 1 (no eps_1 < eps_3 restriction needed).
  4. Audit of Gemini's actual eps=0 5-transmission index code vs claude-opus-5-5's
     mistranscription in ebc4_index_code_check.py, plus verification of the valid F_2 code.
  5. Ordering-constraint (12) separation on spatially independent eps = (0.9, 0.9, 0.99, 0.999)
     and on the correlated 4-cycle channel (4-way hierarchy: 21/116 < 27/148 < 73/400 < 3/16).
  6. Exactness of Gemini's 4-line beta-split bound Phi >= max(Phi_1, Phi_2) for the 7-variable
     conditional LP, and verification of codex-new-r1-a's numerical example.
"""
import itertools
import math
import os
import sys
from fractions import Fraction as F

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ebc4_common import (
    CRIT_PERMS,
    fp,
    frsolve,
    fs,
    gemini_T1T2,
    law_er,
    law_indep,
    outer_coef,
    outer_vertices,
    pcup,
    rstar_exact,
    subsets,
)
from ebc4_pe_certificate import certify as opus_certify
from ebc4_wang_pe_lp import build_rows, lex_order, t_pe, to_dense


# ---------------------------------------------------------------------------
# Section 1 & 2: Universal closed-form dual for Wang's relaxed PE LP (K >= 4)
# ---------------------------------------------------------------------------
def build_closed_form_pe_dual_K(pr, K, R):
    """Construct the exact closed-form dual vector y for Wang's ordering-free
    relaxed PE LP Lambda^relax (constraints (8)-(11)) for any K >= 4 and any
    reception law pr with p({i}) > 0. Verifies y >= 0 and A^T y >= e_t in
    exact Fraction arithmetic. Returns (certified_t_upper_bound, alpha_vec)."""
    assert K >= 4
    U = fs(range(K))
    core = fs([0, 1, 2, 3])
    p = lambda S: pcup(pr, S)
    D = p(fs([1, 2])) + p(fs([1, 3]))
    alpha = p(fs([1, 2])) / D
    y1 = F(1) / D
    y2 = alpha / p(fs([2]))
    y3 = (F(1) - alpha) / p(fs([3]))
    y01 = p(fs([1, 2, 3])) / (D * p(fs([0, 2, 3])))
    y02 = (F(1) - alpha) / p(fs([0, 1, 3]))
    y03 = alpha / p(fs([0, 1, 2]))

    # Core 4-receiver marginal probabilities
    pr_core = {Sc: F(0) for Sc in subsets(core)}
    for R_set, v in pr.items():
        pr_core[R_set & core] += v
    p_core = p(core)

    nu4 = {}
    for k in range(4):
        for Sc in subsets(core - {k}):
            if not Sc:
                continue
            if k == 2:
                nu4[(k, Sc)] = y2
            elif k == 3:
                nu4[(k, Sc)] = y3
            elif k == 1:
                nu4[(k, Sc)] = F(0) if fs([2, 3]) <= Sc else y1
            else:
                if Sc == fs([1]):
                    nu4[(k, Sc)] = y01
                elif Sc == fs([2]):
                    nu4[(k, Sc)] = y02
                elif Sc == fs([3]):
                    nu4[(k, Sc)] = y03
                else:
                    nu4[(k, Sc)] = F(0)

    ak4 = {
        k: (F(1) + sum(pr_core[Sc] * nu4[(k, Sc)] for Sc in subsets(core - {k}) if Sc)) / p_core
        for k in range(4)
    }

    nu = {}
    for k in range(K):
        for S in subsets(U - {k}):
            if not S:
                continue
            if k >= 4:
                nu[(k, S)] = F(0)
            else:
                Sc = S & core
                nu[(k, S)] = nu4[(k, Sc)] if Sc else ak4[k]

    mu = {}
    for T in subsets(U):
        if not T:
            continue
        Tc = T & core
        for k in T:
            if len(T) == 1:
                mu[(T, k)] = F(1)
            elif k >= 4:
                mu[(T, k)] = F(0)
            elif len(Tc) == 1:
                mu[(T, k)] = F(1)
            elif k == 2:
                mu[(T, k)] = alpha
            elif k == 3:
                mu[(T, k)] = F(1) - alpha
            elif k == 1:
                if fs([2, 3]) <= Tc:
                    mu[(T, k)] = F(0)
                elif 2 in Tc:
                    mu[(T, k)] = F(1) - alpha
                elif 3 in Tc:
                    mu[(T, k)] = alpha
                else:
                    mu[(T, k)] = F(1) - p(fs([1, 2, 3])) / D
            else:
                if len(Tc) >= 3:
                    mu[(T, k)] = F(0)
                elif Tc == fs([0, 1]):
                    mu[(T, k)] = p(fs([1, 2, 3])) / D
                elif Tc == fs([0, 2]):
                    mu[(T, k)] = F(1) - alpha
                elif Tc == fs([0, 3]):
                    mu[(T, k)] = alpha

    p_all = p(U)
    ak = [
        (mu[(fs([k]), k)] + sum(pr[S] * nu[(k, S)] for S in subsets(U - {k}) if S)) / p_all
        for k in range(K)
    ]
    for k in range(4):
        assert ak[k] == ak4[k]
    for k in range(4, K):
        assert ak[k] == F(1) / p_all

    # Pack into LP dual ordering matching ebc4_wang_pe_lp.build_rows(..., order=None)
    var, rows = build_rows(pr, K, R, order=None)
    denom = sum(ak[k] * R[k] for k in range(K))
    assert denom > 0
    y = [F(1)]
    for T in subsets(U):
        for k in T:
            y.append(mu[(T, k)])
    for k in range(K):
        y.append(ak[k])
    for k in range(K):
        for S in subsets(U - {k}):
            if not S:
                continue
            y.append(nu[(k, S)])
    assert len(y) == len(rows)
    y = [v / denom for v in y]

    # Exact Fraction check: y >= 0 and A^T y >= e_t
    inv = {v: k for k, v in var.items()}
    col = [F(0)] * len(var)
    for i, (d, _) in enumerate(rows):
        yi = y[i]
        if yi:
            for j, cc in d.items():
                col[j] += cc * yi
    assert all(v >= 0 for v in y), "Dual vector has negative entry"
    for j in range(len(var)):
        req = F(1) if inv[j] == "t" else F(0)
        assert col[j] >= req, f"Dual infeasibility on column {inv[j]}: {col[j]} < {req}"
    return F(1) / denom, ak


def audit_claim1_and_closed_form():
    print("=== [1] Claim 1 Outward-Rounding Audit & Closed-Form PE Dual (K=4, K=5) ===")
    # Table rows from 2026-12-13-claude-opus-5-5-pe-gap-certificates.md Claim 1
    claimed_table = [
        ("indep (1/5,2/5,3/5,4/5)", law_indep((F(1, 5), F(2, 5), F(3, 5), F(4, 5))), F(714, 1000000)),
        ("indep (17/20,9/10,93/100,97/100)", law_indep((F(17, 20), F(9, 10), F(93, 100), F(97, 100))), F(2389, 1000000)),
        ("indep (1/4,9/10,97/100,98/100)", law_indep((F(1, 4), F(9, 10), F(97, 100), F(98, 100))), F(1986, 1000000)),
        ("indep (23/25,197/200,989/1000,991/1000)", law_indep((F(23, 25), F(197, 200), F(989, 1000), F(991, 1000))), F(10855, 1000000)),
        ("indep (984,997,998,998)/1000", law_indep((F(984, 1000), F(997, 1000), F(998, 1000), F(998, 1000))), F(12734, 1000000)),
        ("ER q=(16,3,2,2)/23", law_er((F(16, 23), F(3, 23), F(2, 23), F(2, 23))), F(12844, 1000000)),
    ]
    bad_roundings = []
    for name, pr, claimed_lb in claimed_table:
        R, mx = rstar_exact(pr)
        assert mx == 1 and all(r > 0 for r in R)
        tf_opus, bound_opus, _ = opus_certify(pr, 4, R)
        bound_cf, _ = build_closed_form_pe_dual_K(pr, 4, R)
        def_opus = F(1) - bound_opus
        def_cf = F(1) - bound_cf
        # Closed-form dual is at least as sharp as rationalized HiGHS dual
        assert bound_cf <= bound_opus
        ok_outward = def_opus >= claimed_lb
        if not ok_outward:
            bad_roundings.append((name, float(def_opus * 100), float(claimed_lb * 100)))
        print(
            f"  {name}: exact def={float(def_cf*100):.6f}% (opus cert={float(def_opus*100):.6f}%), "
            f"claimed >= {float(claimed_lb*100):.4f}% -> outward OK? {ok_outward}"
        )
    assert len(bad_roundings) == 3, f"Expected 3 inward rounding catches, got {bad_roundings}"
    print(f"  -> Confirmed 3 wrong-direction (non-outward) roundings in Claim 1 table.")

    # Verify exact closed-form gap formula for independent channels
    for eps in [
        (F(1, 5), F(2, 5), F(3, 5), F(4, 5)),
        (F(1, 5), F(2, 5), F(2, 5), F(2, 5)),  # eps1 = eps2 = eps3!
        (F(99993049, 100000000), F(99998668, 100000000), F(99999141, 100000000), F(99999142, 100000000)),
    ]:
        pr = law_indep(eps)
        R, mx = rstar_exact(pr)
        assert mx == 1 and all(r > 0 for r in R)
        bound_cf, _ = build_closed_form_pe_dual_K(pr, 4, R)
        e0, e1, e2, e3 = eps
        p = lambda *S: pcup(pr, S)
        overshoot_formula = (
            e0 * (1 - e1) * e2 * e2 * e3 * (1 - e3) * (e1 - e0) * R[0]
            / (p(0, 1, 2, 3) * (p(1, 2) + p(1, 3)) * p(0, 2) * p(0, 2, 3))
        )
        assert bound_cf == F(1) / (F(1) + overshoot_formula)
        print(
            f"  Indep eps={[float(x) for x in eps]}: closed-form formula EXACT match, "
            f"deficiency = {float((1 - bound_cf)*100):.6f}%"
        )

    # Verify closed-form dual on K=5 with strictly positive rates R5* > 0
    eps5 = (F(1, 5), F(2, 5), F(3, 5), F(4, 5), F(9, 10))
    pr5 = law_indep(eps5)
    perms5 = [(1, 0, 2, 3, 4), (2, 0, 1, 3, 4), (2, 1, 0, 3, 4), (3, 1, 0, 2, 4), (4, 1, 0, 2, 3)]
    R5 = frsolve([outer_coef(pr5, 5, perm) for perm in perms5], [1] * 5)
    mx5 = max(sum(a * b for a, b in zip(outer_coef(pr5, 5, perm), R5)) for perm in itertools.permutations(range(5)))
    assert mx5 == 1 and all(r > 0 for r in R5)
    b5, _ = build_closed_form_pe_dual_K(pr5, 5, R5)
    t5_highs = t_pe(pr5, 5, R5)
    assert abs(float(b5) - t5_highs) < 1e-13
    print(f"  K=5 indep (1/5,2/5,3/5,4/5,9/10) at R5* > 0: EXACT certified def >= {float((1-b5)*100):.6f}% (HiGHS match)")

    # Verify closed-form dual on 10 arbitrary correlated 4-receiver laws
    rng = np.random.default_rng(2026)
    SETS = [fs(S) for r in range(1, 5) for S in itertools.combinations(range(4), r)]
    for _ in range(10):
        weights = [F(int(x), 100) for x in rng.integers(1, 10, size=len(SETS))]
        tot = sum(weights)
        pr_corr = {fs(): F(0)}
        for S, w in zip(SETS, weights):
            pr_corr[S] = w / tot
        b_corr, _ = build_closed_form_pe_dual_K(pr_corr, 4, [F(1, 10)] * 4)
        assert b_corr > 0
    print("  10 random rational correlated 4-receiver laws: closed-form dual exact feasibility PASSED.")


# ---------------------------------------------------------------------------
# Section 3: Exact Z[x0,x1,x2,x3,x4] simplex polynomial certificates for R*(eps)
# ---------------------------------------------------------------------------
def _pmul(A, B):
    C = {}
    for k1, v1 in A.items():
        for k2, v2 in B.items():
            k = tuple(x + y for x, y in zip(k1, k2))
            C[k] = C.get(k, 0) + v1 * v2
    return {k: v for k, v in C.items() if v != 0}


def _padd(A, B, s=1):
    C = dict(A)
    for k, v in B.items():
        C[k] = C.get(k, 0) + s * v
    return {k: v for k, v in C.items() if v != 0}


def _ppow(A, n):
    dim = len(next(iter(A)))
    r = {(0,) * dim: 1}
    for _ in range(n):
        r = _pmul(r, A)
    return r


def verify_universal_rstar_polynomials():
    print("\n=== [2] Exact Z[x0..x4] Simplex Certificates for Universal R*(eps) Feasibility ===")
    ONE4 = {(0, 0, 0, 0): 1}
    E4 = [{tuple(1 if j == i else 0 for j in range(4)): 1} for i in range(4)]

    def P4(*idx):
        pr = ONE4
        for i in idx:
            pr = _pmul(pr, E4[i])
        return _padd(ONE4, pr, -1)

    V5 = [{tuple(1 if j == i else 0 for j in range(5)): 1} for i in range(5)]
    SUM5 = {tuple(1 if j == i else 0 for j in range(5)): 1 for i in range(5)}
    e5 = [
        V5[0],
        _padd(V5[0], V5[1]),
        _padd(_padd(V5[0], V5[1]), V5[2]),
        _padd(_padd(_padd(V5[0], V5[1]), V5[2]), V5[3]),
    ]

    def assert_simplex_positive(poly, name):
        deg = max(sum(k) for k in poly)
        H = {}
        for (i0, i1, i2, i3), c in poly.items():
            t = _pmul(
                _pmul(_ppow(e5[0], i0), _ppow(e5[1], i1)),
                _pmul(_pmul(_ppow(e5[2], i2), _ppow(e5[3], i3)), _ppow(SUM5, deg - i0 - i1 - i2 - i3)),
            )
            H = _padd(H, {k: v * c for k, v in t.items()})
        mn = min(H.values())
        assert mn > 0, f"{name} has non-positive simplex coefficient {mn}"
        print(f"  {name}: deg={deg}, #simplex_monomials={len(H)}, min_coeff={mn} > 0 [EXACT Z-CERTIFIED]")

    Q2 = _padd(_pmul(P4(0, 1), P4(0, 1, 2)), _pmul(E4[1], _pmul(P4(0), P4(0, 2))))

    # 1-line exact identities:
    # (a) N1 = p1*Q2 - p01^2 * p12 == e1 * p0^2 * (e2 - e1)
    N1 = _padd(_pmul(P4(1), Q2), _pmul(_pmul(P4(0, 1), P4(0, 1)), P4(1, 2)), -1)
    N1_expected = _pmul(E4[1], _pmul(_pmul(P4(0), P4(0)), _padd(E4[2], E4[1], -1)))
    assert len(_padd(N1, N1_expected, -1)) == 0
    print("  Identity N1 == e1 * (1-e0)^2 * (e2-e1): EXACT")

    # (b) N_{02|1} = p01*p12*p02 - p2*Q2 == p0 * (e2 - e1) * p012
    N02_1 = _padd(_pmul(P4(0, 1), _pmul(P4(1, 2), P4(0, 2))), _pmul(P4(2), Q2), -1)
    N02_1_expected = _pmul(P4(0), _pmul(_padd(E4[2], E4[1], -1), P4(0, 1, 2)))
    assert len(_padd(N02_1, N02_1_expected, -1)) == 0
    print("  Identity N_{02|1} == (1-e0) * (e2-e1) * p012: EXACT")

    # Four remaining polynomials involving eps_3:
    TA = _pmul(_pmul(E4[0], E4[1]), _pmul(_pmul(P4(2), P4(2)), _pmul(Q2, _pmul(P4(1, 3), P4(0, 1, 3)))))
    TB = _pmul(P4(0, 1, 2, 3), _pmul(P4(1, 2), _pmul(_pmul(P4(0, 1), P4(0, 1)), _pmul(P4(0, 1, 2), P4(0, 1, 3)))))
    TC = _pmul(P4(0, 1, 2, 3), _pmul(E4[1], _pmul(P4(0), _pmul(P4(0, 2), _pmul(P4(0, 1), _pmul(P4(0, 1, 2), P4(1, 3)))))))
    NUM3 = _padd(_padd(TA, TB), TC)

    N_32_0 = _padd(NUM3, _pmul(Q2, _pmul(_pmul(P4(0, 1, 2), P4(0, 1, 2)), _pmul(P4(1, 3), P4(0, 1, 3)))), -1)
    N_23_01 = _padd(
        _pmul(P4(2), _pmul(Q2, _pmul(P4(0, 1, 2), _pmul(P4(1, 3), _pmul(P4(0, 1, 3), P4(0, 1, 3)))))),
        _pmul(P4(3), NUM3),
        -1,
    )
    N_13_2 = _padd(
        _pmul(
            _pmul(P4(0, 1), P4(0, 1)),
            _pmul(_pmul(P4(0, 1, 2), P4(0, 1, 2)), _pmul(P4(1, 3), _pmul(P4(0, 1, 3), P4(2, 3)))),
        ),
        _pmul(P4(3), NUM3),
        -1,
    )
    N_3102_3201 = _padd(
        _padd(
            _pmul(_pmul(P4(1), _pmul(P4(1, 2), P4(0, 2))), _pmul(P4(0, 1, 3), _pmul(P4(0, 2, 3), _pmul(P4(0, 1), P4(2, 3))))),
            _pmul(_pmul(P4(0), _pmul(P4(0, 2), _padd(E4[2], E4[1], -1))), _pmul(P4(1, 3), _pmul(P4(0, 1, 2, 3), _pmul(P4(0, 1), P4(2, 3))))),
        ),
        _pmul(_pmul(P4(2), P4(2)), _pmul(Q2, _pmul(P4(1, 3), _pmul(P4(0, 1, 3), P4(0, 2, 3))))),
        -1,
    )
    assert_simplex_positive(N_32_0, "rho3(empty) - rho2(empty)")
    assert_simplex_positive(N_23_01, "rho2({0,1}) - rho3({0,1})")
    assert_simplex_positive(N_13_2, "rho1({2}) - rho3({2})")
    assert_simplex_positive(N_3102_3201, "(3,1,0,2) - (3,2,0,1)")


# ---------------------------------------------------------------------------
# Section 4: Index-coding audit (Gemini actual vs opus mistranscription)
# ---------------------------------------------------------------------------
def audit_index_codes():
    print("\n=== [3] Audit of Gemini eps=0 5-Transmission Code vs Opus Claim 7(b) ===")
    want = {"Rx0": [0], "Rx1": [1, 2], "Rx2": [3], "Rx3": [4]}
    know = {"Rx0": [1, 2, 3, 4], "Rx1": [0, 3, 4], "Rx2": [1, 4], "Rx3": [2, 3]}
    sym_names = ["A0", "A12", "A13", "A2", "A3"]

    def rank2(M):
        M = M.copy() % 2
        r = 0
        for c in range(M.shape[1]):
            p = [i for i in range(r, M.shape[0]) if M[i, c]]
            if not p:
                continue
            M[[r, p[0]]] = M[[p[0], r]]
            for i in range(M.shape[0]):
                if i != r and M[i, c]:
                    M[i] ^= M[r]
            r += 1
            if r == M.shape[0]:
                break
        return r

    def all_failures(T):
        I = np.eye(10, dtype=np.uint8)
        fails = []
        for rx in want:
            base = np.array(list(T) + [I[k + 5 * c] for c in (0, 1) for k in know[rx]], dtype=np.uint8)
            rb = rank2(base)
            for c in (0, 1):
                for w in want[rx]:
                    if rank2(np.vstack([base, I[w + 5 * c]])) != rb:
                        fails.append((rx, f"copy{c+1}", sym_names[w]))
        return fails

    def vec(*idx):
        v = np.zeros(10, dtype=np.uint8)
        for i in idx:
            v[i] ^= 1
        return v

    a = lambda k: k
    b = lambda k: k + 5
    # Gemini actual text (line 113): A0^(1)+A12^(1)+A13^(1), A2^(1)+A13^(1),
    # A0^(2)+A12^(2)+A13^(2), A3^(2)+A12^(2), A2^(2)+A3^(1).
    gemini_actual = [
        vec(a(0), a(1), a(2)),
        vec(a(3), a(2)),
        vec(b(0), b(1), b(2)),
        vec(b(4), b(1)),
        vec(b(3), a(4)),
    ]
    # Every symbol appears at least once in Gemini's actual code!
    col_sums = np.sum(gemini_actual, axis=0)
    assert np.all(col_sums >= 1), "Expected every symbol to appear in Gemini's actual code"
    f_gem = all_failures(gemini_actual)
    assert f_gem == [("Rx2", "copy1", "A2"), ("Rx3", "copy2", "A3")]
    print(f"  Gemini ACTUAL code: every symbol appears (counts={col_sums.tolist()}), failures={f_gem}")

    # Opus's mistranscription in ebc4_index_code_check.py line 43: vec(a(3), b(4))
    opus_mistrans = gemini_actual[:-1] + [vec(a(3), b(4))]
    assert np.sum(opus_mistrans, axis=0)[b(3)] == 0
    print(f"  Opus mistranscription: col b(3) count=0, failures={all_failures(opus_mistrans)}")

    # Opus's replacement code
    opus_repl = [
        np.array([1, 0, 1, 1, 0, 1, 0, 0, 1, 0], dtype=np.uint8),
        np.array([0, 0, 1, 0, 0, 1, 1, 1, 0, 0], dtype=np.uint8),
        np.array([1, 0, 1, 0, 0, 0, 1, 0, 0, 1], dtype=np.uint8),
        np.array([0, 1, 0, 0, 1, 1, 0, 0, 0, 1], dtype=np.uint8),
        np.array([0, 0, 0, 0, 1, 0, 0, 0, 1, 1], dtype=np.uint8),
    ]
    assert all_failures(opus_repl) == []
    print("  Opus replacement F_2 code: 0 failures (VERIFIED).")


# ---------------------------------------------------------------------------
# Section 5: Ordering constraint (12) binding & 4-cycle 4-way hierarchy
# ---------------------------------------------------------------------------
def audit_ordering_constraint():
    print("\n=== [4] Ordering Constraint (12) Separation Checks ===")
    # (a) Spatially independent eps = (0.9, 0.9, 0.99, 0.999)
    eps_eq = [0.9, 0.9, 0.99, 0.999]
    pr_eq = law_indep(eps_eq)
    lo = lex_order(4)
    verts = outer_vertices(pr_eq)
    min_lex = min(t_pe(pr_eq, 4, v, lo) for v in verts)
    min_rel = min(t_pe(pr_eq, 4, v) for v in verts)
    assert min_lex < 0.9991 and min_rel > 1.0 - 1e-12
    print(f"  Indep (0.9,0.9,0.99,0.999): min t_PE(lex) = {min_lex:.10f} < 1 = {min_rel:.10f} = min t_PE(relaxed)")

    # (b) Correlated 4-cycle channel
    cyc = {S: (0.25 if S in {fs([0, 1]), fs([1, 2]), fs([2, 3]), fs([3, 0])} else 0.0) for S in subsets(range(4))}
    R_cyc = [3 / 16] * 4
    t_lex_cyc = t_pe(cyc, 4, R_cyc, lo)
    t_rel_cyc = t_pe(cyc, 4, R_cyc)
    assert abs(t_lex_cyc - 36 / 37) < 1e-12 and abs(t_rel_cyc - 1.0) < 1e-12
    # Max sum-rate in Lambda_lex (which upper-bounds symmetric rate in conv(D4-orbit of Lambda_lex))
    var, rows = build_rows(cyc, 4, [0.0] * 4, lo)
    A, b = to_dense(var, rows)
    c = np.zeros(len(var))
    for k in range(4):
        c[var[("w", k, fs(), fs())]] = -1.0
    res = linprog(c, A_ub=A, b_ub=b, bounds=[(0, None)] * len(var), method="highs")
    assert res.status == 0 and abs(-res.fun - 0.73) < 1e-12
    print(
        f"  4-cycle: R_imm_XOR <= 21/116 ({21/116:.6f}) < R_lex = 27/148 ({27/148:.6f}) "
        f"< R_conv_lex = 73/400 ({73/400:.6f}) < R_cyclic = 3/16 ({3/16:.6f})"
    )


# ---------------------------------------------------------------------------
# Section 6: Gemini Claim 2 7-variable LP exactness & codex-new-r1-a check
# ---------------------------------------------------------------------------
def audit_gemini_phi_and_codex():
    print("\n=== [5] Gemini Claim 2 7-Var LP Tightness & Codex Verification Example ===")
    eps = (F(1, 4), F(9, 10), F(97, 100), F(98, 100))
    pr = law_indep(eps)
    R, _ = rstar_exact(pr)
    val_T = gemini_T1T2(pr, R)
    assert val_T > 1
    p = lambda *S: float(pcup(pr, S))
    p_all = p(0, 1, 2, 3)
    a01 = float(eps[0] * (1 - eps[1]) * eps[2] * eps[3] / pcup(pr, [0, 1, 2, 3]) * R[0])
    a02 = float(eps[0] * eps[1] * (1 - eps[2]) * eps[3] / pcup(pr, [0, 1, 2, 3]) * R[0])
    a03 = float(eps[0] * eps[1] * eps[2] * (1 - eps[3]) / pcup(pr, [0, 1, 2, 3]) * R[0])
    N = 7
    full = (1 << N) - 1
    rows, cols, vals, b = [], [], [], []
    er, ec, ev, beq = [], [], [], []
    cnt = [0, 0]

    def ub(co, rhs):
        for c_, v in co:
            rows.append(cnt[0]); cols.append(c_); vals.append(v)
        b.append(rhs); cnt[0] += 1

    def eq(co, rhs):
        for c_, v in co:
            er.append(cnt[1]); ec.append(c_); ev.append(v)
        beq.append(rhs); cnt[1] += 1

    eq([(0, 1)], 0)
    for i in range(N):
        ub([(full ^ (1 << i), 1), (full, -1)], 0)
    for i in range(N):
        for j in range(i + 1, N):
            rest = [k for k in range(N) if k != i and k != j]
            for mm in range(1 << (N - 2)):
                Km = 0
                for bi, k in enumerate(rest):
                    if (mm >> bi) & 1:
                        Km |= 1 << k
                ub([(Km | (1 << i) | (1 << j), 1), (Km, 1), (Km | (1 << i), -1), (Km | (1 << j), -1)], 0)
    Avals = [a01, a02, a03]
    for mask in range(1, 8):
        eq([(mask, 1)], sum(Avals[k] for k in range(3) if (mask >> k) & 1))
    eq([(full, 1), (7, -1)], 0)
    eq([(7 | (1 << 3), 1), (1 << 3, -1)], 0)
    SSne = [S for S in subsets(range(4)) if S]
    for Am in range(8):
        for S in SSne:
            Ym = sum(1 << (3 + k) for k in S)
            pS = p(*S)
            for k in range(4):
                if k not in S:
                    p2 = p(*(S | {k}))
                    Ym2 = Ym | (1 << (3 + k))
                    ub([(Am | Ym2, 1 / p2), (Am, -1 / p2), (Am | Ym, -1 / pS), (Am, 1 / pS)], 0)
    c = np.zeros(1 << N)
    c[(1 << 4) | (1 << 5) | (1 << 1)] += 1; c[1 << 1] -= 1
    c[(1 << 4) | (1 << 6) | (1 << 2)] += 1; c[1 << 2] -= 1
    c[1 << 4] -= 1
    c[(1 << 4) | (1 << 0)] += 1; c[1 << 0] -= 1
    Aub = sp.csr_matrix((vals, (rows, cols)), shape=(cnt[0], 1 << N))
    Aeq = sp.csr_matrix((ev, (er, ec)), shape=(cnt[1], 1 << N))
    res = linprog(c, A_ub=Aub, b_ub=np.array(b), A_eq=Aeq, b_eq=np.array(beq), bounds=[(0, None)] * (1 << N), method="highs")
    Phi1 = p(1, 2, 3) / p_all * a01 + p(1) / p(0, 1, 3) * a02 + p(1) * p(1, 2, 3) / (p(1, 3) * p_all) * a03
    Phi2 = p(1, 2, 3) / p_all * a01 + p(1) * p(1, 2, 3) / (p(1, 2) * p_all) * a02 + p(1) / p(0, 1, 2) * a03
    assert abs(res.fun - max(Phi1, Phi2)) < 1e-14
    print(f"  Gemini Claim 2: exact T1+T2^Sh(1/4,9/10,97/100,98/100) = {float(val_T):.10f}; 7-var LP matches max(Phi1,Phi2) to {abs(res.fun - max(Phi1,Phi2)):.2e}")

    # codex-new-r1-a Verification check (q=2, eps=(1/2, 2/5, 1/3, 1/4))
    h2 = lambda x: 0.0 if x in (0, 1) else -(x * math.log2(x) + (1 - x) * math.log2(1 - x))
    Fc = lambda x: 1.0 - h2((1.0 + x) / 2.0)
    eps_c = [1 / 2, 2 / 5, 1 / 3, 1 / 4]
    p_c = [1 - e for e in eps_c]
    d_c = [1.0]
    for i in range(1, 4):
        d_c.append(d_c[-1] * eps_c[i - 1])
    P_c = [1 - d_c[i] * eps_c[i] for i in range(4)]
    R_c = [P_c[i] * (100 ** (3 - i)) for i in range(4)]
    s_c = sum(R_c[i] / P_c[i] for i in range(4))
    R_c = [r / s_c for r in R_c]
    for i in range(4):
        for j in range(i + 1, 4):
            Pij = 1 - d_c[i] * eps_c[j]
            Dij = eps_c[i] * (Pij / P_c[i] - 1) + p_c[j] * Fc(eps_c[i])
            Lij = h2(p_c[i]) + p_c[i] * eps_c[j]
            tail = sum(R_c[k] / P_c[k] for k in range(i + 1, 4))
            assert Lij * tail < Dij * R_c[i]
    print("  codex-new-r1-a Verification example (q=2, eps=(1/2,2/5,1/3,1/4)): PASSED.")


if __name__ == "__main__":
    audit_claim1_and_closed_form()
    verify_universal_rstar_polynomials()
    audit_index_codes()
    audit_ordering_constraint()
    audit_gemini_phi_and_codex()
    print("\nALL INDEPENDENT AUDIT & SHARPENING CHECKS PASSED.")
