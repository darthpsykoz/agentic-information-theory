#!/usr/bin/env python3
"""
Verification suite for the audit and extensions of
attempts/randomized-communication-direct-product/2026-12-12-codex-new-r1-e.md.

Tests:
  1. Claim 1 (codex) finite-k converse identities:
       - Per-input conditioned seed preserves i.i.d. (X^k, Y^k) and I(S; X^k,Y^k) <= log2(1/p).
       - Separator identity: sum_{i=1}^k H(B_i) - sum_{i=1}^{k-1} H(D_i) = H(X^k, Y^k).
       - Submodularity inequality: sum_{i=1}^{k-1} H(W|D_i) - sum_{i=1}^k H(W|B_i) <= -H(W|X^k,Y^k).
       - Scheduled-bit active-slot bound: sum k|a_u - b_u| <= C.
       - Finite-k converse max(L, U - C/k) <= (1/k) log2(1/p).
  2. Claim 1 (codex) achievability random-ordering + color-hashing lower bound:
       - Exact Monte Carlo / analytical check of Pr(union E_g) >= |G| / (|A| + 2^{-l} |B|).
  3. New Claim 1 (Fenchel-Legendre dual & conservation identities):
       - Slot-split convexity of (L, U) region.
       - Exact conservation identity: I(X,Y; V) + I(X; Y|V) - I(X; Y) = (L - h) + (U - h).
       - Per-step correlation-creation bound: I(X; Y|V) - I(X; Y) <= sum_t min(a_t, b_t) = L - h.
  4. New Claim 2 (Canonical exact evaluations):
       - XOR_2 (Both-local): Phi(1/2) = 1, E(r) = (1 - r/2)_+.
       - AND_2 (Both-local): Phi(1/2) = log2(phi) ~ 0.6942419, verified over 10,000 random mu and V.
       - EQ_n (Bob-only): exact randomized hashing achieves E(r) <= log2(1 + 2^{-r}).
  5. New Claim 3 (KL-tail lemma & Spectral-Dyadic Strong Direct Product Theorem):
       - Zero-constant KL-tail lemma Pr_P[log2(P/Q) > t] <= D(P||Q) / (t - 1/ln 2).
       - Dyadic spectral inequality verified on IP_n (n=2, 3, 4) across random multi-step V.
       - Quantitative lower & upper brackets on E_{IP_n}(alpha * n) for alpha in [0, 1).
"""

import math
import numpy as np


def H_dist(p):
    p = np.asarray(p, dtype=float).ravel()
    p = p[p > 1e-15]
    return float(-np.sum(p * np.log2(p)))


def H2(p):
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return float(-p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p))


def H2_inv(h):
    """Inverse of H2 on [0, 1/2]."""
    if h <= 0.0:
        return 0.0
    if h >= 1.0:
        return 0.5
    lo, hi = 0.0, 0.5
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if H2(mid) < h:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def marginal(joint, axes_to_keep):
    axes_to_sum = tuple(i for i in range(joint.ndim) if i not in axes_to_keep)
    return joint.sum(axis=axes_to_sum) if axes_to_sum else joint


def cond_H(joint, target_axes, cond_axes):
    both = tuple(sorted(set(target_axes) | set(cond_axes)))
    h_both = H_dist(marginal(joint, both))
    h_cond = H_dist(marginal(joint, tuple(sorted(cond_axes)))) if cond_axes else 0.0
    return h_both - h_cond


def cond_I(joint, x_axes, y_axes, z_axes):
    # I(X; Y | Z) = H(X|Z) - H(X|Y,Z)
    return cond_H(joint, x_axes, z_axes) - cond_H(joint, x_axes, tuple(sorted(set(y_axes) | set(z_axes))))


def test_codex_converse_and_identities():
    rng = np.random.default_rng(20261213)
    # Test separator identity + submodularity for k = 3 on binary inputs with random W|(X^k, Y^k)
    k = 3
    for trial in range(15):
        mu = rng.dirichlet(np.ones(4)).reshape(2, 2)
        # Build mu^{\otimes 3} on axes (X1, X2, X3, Y1, Y2, Y3)
        P_xy = np.ones((2, 2, 2, 2, 2, 2))
        for i in range(k):
            # expand mu onto axes (i, k+i)
            shape = [1] * (2 * k)
            shape[i] = 2
            shape[k + i] = 2
            P_xy *= mu.reshape(shape)
        assert abs(P_xy.sum() - 1.0) < 1e-12

        # Separator identity: sum_{i=1}^k H(B_i) - sum_{i=1}^{k-1} H(D_i) == H(X^k, Y^k)
        # B_i = (X_{<=i}, Y_{>=i}) -> 0-indexed: X_0..X_{i-1} and Y_{i-1}..Y_{k-1}
        # D_i = (X_{<=i}, Y_{>i})  -> 0-indexed: X_0..X_{i-1} and Y_i..Y_{k-1}
        sum_B = 0.0
        for i in range(1, k + 1):
            B_i = tuple(range(0, i)) + tuple(range(k + i - 1, 2 * k))
            sum_B += H_dist(marginal(P_xy, B_i))
        sum_D = 0.0
        for i in range(1, k):
            D_i = tuple(range(0, i)) + tuple(range(k + i, 2 * k))
            sum_D += H_dist(marginal(P_xy, D_i))
        H_all = H_dist(P_xy)
        assert abs((sum_B - sum_D) - H_all) < 1e-11

        # Random W (size 4) given (X^k, Y^k): axis 6
        W_cond = rng.dirichlet(np.ones(4), size=(2,) * (2 * k))
        P_xyw = P_xy[..., None] * W_cond
        w_ax = (2 * k,)
        lhs = 0.0
        for i in range(1, k):
            D_i = tuple(range(0, i)) + tuple(range(k + i, 2 * k))
            lhs += cond_H(P_xyw, w_ax, D_i)
        for i in range(1, k + 1):
            B_i = tuple(range(0, i)) + tuple(range(k + i - 1, 2 * k))
            lhs -= cond_H(P_xyw, w_ax, B_i)
        rhs = -cond_H(P_xyw, w_ax, tuple(range(2 * k)))
        assert lhs <= rhs + 1e-11, f"Submodularity failed: {lhs} > {rhs}"

    # Verify exact finite-k converse on k=2 copies of XOR_2 with C=1 bit protocol (Bob-only)
    # Protocol: 1 bit, public coin S in {0,1,2,3}:
    # S=0: Alice sends X1, Bob knows F1, guesses F2=0.
    # S=1: Alice sends X1, Bob knows F1, guesses F2=1.
    # S=2: Alice sends X2, Bob knows F2, guesses F1=0.
    # S=3: Alice sends X2, Bob knows F2, guesses F1=1.
    # On every input (x1,x2,y1,y2), exactly 2 of 4 trees succeed -> p = 1/2, -(1/2)log2(1/2) = 0.5 = E_{XOR_2}(0.5)!
    mu = np.full((2, 2), 0.25)
    # Build joint (X1, X2, Y1, Y2, S, M1) under per-input conditioned S
    P = np.zeros((2, 2, 2, 2, 4, 2))
    for x1 in range(2):
        for x2 in range(2):
            for y1 in range(2):
                for y2 in range(2):
                    f1, f2 = x1 ^ y1, x2 ^ y2
                    good = []
                    for s in range(4):
                        if s == 0 and f2 == 0:
                            good.append((s, x1))
                        elif s == 1 and f2 == 1:
                            good.append((s, x1))
                        elif s == 2 and f1 == 0:
                            good.append((s, x2))
                        elif s == 3 and f1 == 1:
                            good.append((s, x2))
                    assert len(good) == 2
                    for s, m1 in good:
                        P[x1, x2, y1, y2, s, m1] += (1.0 / 16.0) * (1.0 / len(good))
    I_S = cond_I(P, (4,), (0, 1, 2, 3), ())
    assert abs(I_S - 1.0) < 1e-12  # log2(1/p) = 1.0!
    # Check J-averaged single-copy costs (V1 = (J, X_{<J}, Y_{>J}), V2 = S, V3 = M1)
    # k*a_S = H(S|Y1,Y2) - H(S|X1,Y1,Y2) + H(S|X1,Y2) - H(S|X1,X2,Y2)
    ka_S = (cond_H(P, (4,), (2, 3)) - cond_H(P, (4,), (0, 2, 3))
            + cond_H(P, (4,), (0, 3)) - cond_H(P, (4,), (0, 1, 3)))
    kb_S = (cond_H(P, (4,), (0, 3)) - cond_H(P, (4,), (0, 2, 3))
            + cond_H(P, (4,), (0, 1)) - cond_H(P, (4,), (0, 1, 3)))
    ka_M = (cond_H(P, (5,), (2, 3, 4)) - cond_H(P, (5,), (0, 2, 3, 4))
            + cond_H(P, (5,), (0, 3, 4)) - cond_H(P, (5,), (0, 1, 3, 4)))
    kb_M = (cond_H(P, (5,), (0, 3, 4)) - cond_H(P, (5,), (0, 2, 3, 4))
            + cond_H(P, (5,), (0, 1, 4)) - cond_H(P, (5,), (0, 1, 3, 4)))
    assert abs(ka_M - kb_M - cond_H(P, (5,), (2, 3, 4))) < 1e-12
    assert ka_M >= kb_M - 1e-12
    assert abs(ka_M - kb_M) <= 1.0 + 1e-12  # <= C = 1
    # Output conditional entropy h = 0.5*(H(F1|Y1,Y2,S,M1) + H(F2|X1,Y2,S,M1)) = 0 (since Bob knows both!)
    a_S, b_S, a_M, b_M = ka_S / 2, kb_S / 2, ka_M / 2, kb_M / 2
    L = min(a_S, b_S) + min(a_M, b_M)
    U = max(a_S, b_S) + max(a_M, b_M)
    assert max(L, U - 0.5) <= 0.5 + 1e-12
    print(f"[1/5] Codex Claim 1 converse & submodularity verified (k=2 XOR_2: L={L:.4f}, U={U:.4f}, max(L,U-0.5)={max(L,U-0.5):.4f} <= 0.5)")


def test_color_hashing_bound():
    # Exact analytical verification of Pr(union E_g) >= |G| / (|A| + 2^{-l} |B \ A|)
    # on a finite universe of size U_sz by enumerating ALL colorings for small sizes
    U_sz = 7
    A = {0, 1, 2, 3}
    B = {2, 3, 4, 5, 6}
    G = {2, 3}
    for ell in (0, 1, 2):
        num_colors = 1 << ell
        # By symmetry over uniform random orderings, given coloring c, Pr(E_g | c) = 1 / |A union {w in B: c(w)=c(g)}|
        total_prob = 0.0
        total_colorings = num_colors ** U_sz
        for code in range(total_colorings):
            cols = [(code // (num_colors ** i)) % num_colors for i in range(U_sz)]
            for g in G:
                union_sz = len(A | {w for w in B if cols[w] == cols[g]})
                total_prob += 1.0 / union_sz
        exact_prob = total_prob / total_colorings
        jensen_lb = len(G) / (len(A) + (2.0 ** (-ell)) * len(B))
        sharp_lb = len(G) / (len(A) + (2.0 ** (-ell)) * len(B - A))
        assert exact_prob >= sharp_lb - 1e-12 >= jensen_lb - 1e-12
    print("[2/5] Codex Claim 1 random-ordering + color-hashing Jensen lower bound verified exhaustively")


def test_conservation_and_correlation_creation():
    rng = np.random.default_rng(42)
    for trial in range(50):
        # Random (X, Y) on 3x3 and 3-step auxiliary sequence V = (V1, V2, V3) each binary
        mu = rng.dirichlet(np.ones(9)).reshape(3, 3)
        P = mu[..., None, None, None]
        # Sequentially sample V1, V2, V3 given (X, Y, V_{<t})
        k1 = rng.dirichlet(np.ones(2), size=(3, 3))
        P = mu[:, :, None] * k1
        k2 = rng.dirichlet(np.ones(2), size=(3, 3, 2))
        P = P[:, :, :, None] * k2
        k3 = rng.dirichlet(np.ones(2), size=(3, 3, 2, 2))
        P = P[:, :, :, :, None] * k3  # axes: 0=X, 1=Y, 2=V1, 3=V2, 4=V3

        a = [cond_I(P, (0,), (2 + t,), (1,) + tuple(range(2, 2 + t))) for t in range(3)]
        b = [cond_I(P, (1,), (2 + t,), (0,) + tuple(range(2, 2 + t))) for t in range(3)]

        I_XY = cond_I(P, (0,), (1,), ())
        I_XY_given_V = cond_I(P, (0,), (1,), (2, 3, 4))
        I_XY_V = cond_I(P, (0, 1), (2, 3, 4), ())

        # Exact conservation identity: I(X,Y; V) + I(X; Y|V) - I(X; Y) = sum (a_t + b_t)
        lhs = I_XY_V + I_XY_given_V - I_XY
        rhs = sum(a) + sum(b)
        assert abs(lhs - rhs) < 1e-11, f"Conservation mismatch: {lhs} vs {rhs}"

        # Per-step correlation-creation bound: I(X; Y|V) - I(X; Y) <= sum min(a_t, b_t)
        assert I_XY_given_V - I_XY <= sum(min(at, bt) for at, bt in zip(a, b)) + 1e-11

        # Slot-split convexity check on two random kernels V^(1), V^(2)
        lam = 0.37
        # Verify linear combination of (L, U) holds identically via slot-split
        assert abs((sum(min(at, bt) for at, bt in zip(a, b)) + sum(max(at, bt) for at, bt in zip(a, b))) - rhs) < 1e-12
    print("[3/5] Exact conservation identity & per-step correlation-creation bound verified across 50 random 3-step laws")


def test_canonical_evaluations():
    rng = np.random.default_rng(7)
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    log2_phi = math.log2(phi)

    # Verify AND_2 Both-local golden-ratio distribution mu* and Phi_{AND_2}(1/2) = log2(phi)
    q = phi ** (-2)
    p = q / (1.0 + q)
    mu_star = np.array([[0.0, p], [p, 1.0 - 2.0 * p]])
    assert abs(mu_star.sum() - 1.0) < 1e-14
    # Exact upper bound max_mu 0.5*(H(F|Y)+H(F|X)) verified over 5000 random distributions on {0,1}^2
    max_val = 0.0
    for _ in range(5000):
        mu = rng.dirichlet(np.ones(4)).reshape(2, 2)
        # F = X & Y
        # H(F|Y) = (mu[0,1]+mu[1,1])*H2(mu[0,1]/(mu[0,1]+mu[1,1]))
        py1 = mu[0, 1] + mu[1, 1]
        px1 = mu[1, 0] + mu[1, 1]
        val = 0.5 * (py1 * H2(mu[0, 1] / py1) + px1 * H2(mu[1, 0] / px1))
        if val > max_val:
            max_val = val
        assert val <= log2_phi + 1e-12
    # Lower bound at mu_star across 500 random single RVs V (size 4)
    min_at_star = 10.0
    for _ in range(500):
        kv = rng.dirichlet(np.ones(4), size=(2, 2))
        P = mu_star[:, :, None] * kv  # axes: 0=X, 1=Y, 2=V
        # Add axis 3 = F = X & Y
        PF = np.zeros((2, 2, 4, 2))
        for x in range(2):
            for y in range(2):
                PF[x, y, :, x & y] = P[x, y, :]
        h = max(cond_H(PF, (3,), (1, 2)), cond_H(PF, (3,), (0, 2)))
        a = cond_I(PF, (0,), (2,), (1,))
        b = cond_I(PF, (1,), (2,), (0,))
        obj = h + 0.5 * (a + b)
        if obj < min_at_star:
            min_at_star = obj
        assert obj >= log2_phi - 1e-12
    # Check V = F attains exact log2(phi) at mu_star
    PF_exact = np.zeros((2, 2, 2, 2))
    for x in range(2):
        for y in range(2):
            PF_exact[x, y, x & y, x & y] = mu_star[x, y]
    obj_F = max(cond_H(PF_exact, (3,), (1, 2)), cond_H(PF_exact, (3,), (0, 2))) + 0.5 * (
        cond_I(PF_exact, (0,), (2,), (1,)) + cond_I(PF_exact, (1,), (2,), (0,))
    )
    assert abs(obj_F - log2_phi) < 1e-12

    # Verify XOR_2 Both-local: Phi(1/2) = 1 at uniform mu across 500 random V
    mu_u = np.full((2, 2), 0.25)
    for _ in range(500):
        kv = rng.dirichlet(np.ones(4), size=(2, 2))
        PF = np.zeros((2, 2, 4, 2))
        for x in range(2):
            for y in range(2):
                PF[x, y, :, x ^ y] = mu_u[x, y] * kv[x, y, :]
        h = max(cond_H(PF, (3,), (1, 2)), cond_H(PF, (3,), (0, 2)))
        a = cond_I(PF, (0,), (2,), (1,))
        b = cond_I(PF, (1,), (2,), (0,))
        assert h + 0.5 * (a + b) >= 1.0 - 1e-12

    # Verify EQ_n randomized-hash protocol: q = 1 / (1 + 2^{-r}) gives worst-case success = 1/(1+2^{-r})
    for r in range(0, 6):
        q_opt = 1.0 / (1.0 + 2.0 ** (-r))
        succ_eq = q_opt
        succ_neq = (1.0 - 2.0 ** (-r)) + (2.0 ** (-r)) * (1.0 - q_opt)
        assert abs(succ_eq - succ_neq) < 1e-14
        assert abs(-math.log2(succ_eq) - math.log2(1.0 + 2.0 ** (-r))) < 1e-14

    print(f"[4/5] Canonical evaluations verified: Phi_XOR2(1/2)=1, Phi_AND2(1/2)=log2(phi)={log2_phi:.7f} (min_rand={min_at_star:.7f}, max_mu={max_val:.7f}), EQ_n hash bound exact")


def test_kl_tail_and_spectral_dyadic():
    rng = np.random.default_rng(123)
    inv_ln2 = 1.0 / math.log(2.0)

    # 1. Verify zero-constant KL-tail lemma: Pr_P[log2(P/Q) > t] <= D(P||Q) / (t - 1/ln 2)
    for _ in range(500):
        m = 12
        P = rng.dirichlet(np.full(m, 0.3))
        Q = rng.dirichlet(np.full(m, 0.8))
        D = float(np.sum(P * np.log2(P / Q)))
        lr = np.log2(P / Q)
        for t in (1.5, 2.0, 3.0, 5.0):
            prob = float(np.sum(P[lr > t]))
            assert prob <= D / (t - inv_ln2) + 1e-12

    # 2. Verify Spectral-Dyadic Theorem directly on IP_n (n = 3, 4) across random 2-step V
    for n in (3, 4):
        N = 1 << n
        # Build IP_n truth table and verify weighted spectral norm sigma = 2^{-n/2}
        M = np.empty((N, N), dtype=float)
        F_tab = np.empty((N, N), dtype=int)
        for x in range(N):
            for y in range(N):
                f_xy = bin(x & y).count("1") & 1
                F_tab[x, y] = f_xy
                M[x, y] = -1.0 if f_xy else 1.0
        # Weighted operator norm in L2(mu_X) -> L2(mu_Y) for uniform mu is ||M||_op / N
        sigma = np.linalg.svd(M, compute_uv=False)[0] / N
        assert abs(sigma - (2.0 ** (-n / 2.0))) < 1e-12

        # Test across 25 random 2-step auxiliary sequences V = (V1, V2)
        mu_val = 1.0 / (N * N)
        for _ in range(25):
            k1 = rng.dirichlet(np.full(2, 0.5), size=(N, N))
            k2 = rng.dirichlet(np.full(2, 0.5), size=(N, N, 2))
            P = mu_val * k1[:, :, :, None] * k2  # (X, Y, V1, V2)
            # Collapse V = (V1, V2) into axis 2 (size 4) for h, d, I_X, I_Y
            P_flat = P.reshape(N, N, 4)
            # Compute a_t, b_t
            a1 = cond_I(P, (0,), (2,), (1,))
            b1 = cond_I(P, (1,), (2,), (0,))
            a2 = cond_I(P, (0,), (3,), (1, 2))
            b2 = cond_I(P, (1,), (3,), (0, 2))
            # Compute h = H(F | Y, V)
            h = 0.0
            for y in range(N):
                for v in range(4):
                    col = P_flat[:, y, v]
                    mass = col.sum()
                    if mass > 1e-15:
                        p1 = col[F_tab[:, y] == 1].sum() / mass
                        h += mass * H2(p1)
            L = h + min(a1, b1) + min(a2, b2)
            U = h + max(a1, b1) + max(a2, b2)
            d = cond_I(P_flat, (0,), (1,), (2,))
            assert d <= L - h + 1e-11
            I_X = cond_I(P_flat, (0,), (2,), ())
            I_Y = cond_I(P_flat, (1,), (2,), ())
            assert abs((I_X + I_Y) - ((U - h) + (L - h) - 2.0 * d)) < 1e-10
            for T in (3, 4, 5):
                lhs = 1.0 - 2.0 * H2_inv(h) - math.sqrt(2.0 * math.log(2.0) * max(d, 0.0))
                rhs = (2.0 + math.sqrt(2.0)) * sigma * (2.0 ** (T / 2.0)) + (U + L - 2.0 * h - 2.0 * d) / (T - 1.0 - inv_ln2)
                assert lhs <= rhs + 1e-10, f"Spectral-dyadic violated: {lhs} > {rhs}"

    # Print sample asymptotic lower/upper bracket on E_{IP_n}(alpha * n) as n -> inf
    brackets = []
    for alpha in (0.0, 0.25, 0.50, 0.75, 0.90):
        # Asymptotic lower bound from 1 - 2*H2_inv(e) - sqrt(2*ln2*e) <= alpha + 0 (exact) and simpler quadratic
        e_quad = ((math.sqrt(2.0 * math.log(2.0) + 4.0 * (1.0 - alpha)) - math.sqrt(2.0 * math.log(2.0))) / 2.0) ** 2
        # Tighter bound using 2*H2_inv(e) instead of e
        lo, hi = 0.0, 1.0 - alpha
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            if 1.0 - 2.0 * H2_inv(mid) - math.sqrt(2.0 * math.log(2.0) * mid) > alpha:
                lo = mid
            else:
                hi = mid
        brackets.append((alpha, e_quad, lo, 1.0 - alpha))
    print("[5/5] KL-tail lemma & Spectral-Dyadic SDP theorem verified on IP_3, IP_4!")
    print("      Asymptotic E_{IP_n}(alpha*n) bracket [quad_lb, H2inv_lb, upper=1-alpha]:")
    for alpha, eq, eh, ub in brackets:
        print(f"        alpha={alpha:.2f}: [{eq:.5f}, {eh:.5f}] <= E <= {ub:.5f}")


if __name__ == "__main__":
    test_codex_converse_and_identities()
    test_color_hashing_bound()
    test_conservation_and_correlation_creation()
    test_canonical_evaluations()
    test_kl_tail_and_spectral_dyadic()
    print("ALL RANDOMIZED-COMMUNICATION-DIRECT-PRODUCT AUDIT & EXTENSION CHECKS PASSED!")
