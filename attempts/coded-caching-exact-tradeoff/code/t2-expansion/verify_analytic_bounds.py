"""Exact rational verification of the two closed-form analytic converses:
  1. Mixed-n Slack-Cancellation Converse (Theorem A): eliminates the single-file
     concavity slack eta = z(1) - ((N-1)/N) z(0) >= 0 between two YMA Lemma 5
     instances (n1, alpha1) and (n2, alpha2) with S(n1, alpha1) < 0 < S(n2, alpha2).
  2. Bounded-Slope Concave-Polytope Converse (Theorem B): exact minimum of YMA
     Lemma 5 over the bounded-slope increment polytope
         0 <= delta_0 <= delta_1 <= ... <= delta_{N-1} <= 1,  sum delta_i = m,
     evaluated at its two-step trapezoid extreme points (a, b), and cross-checked
     against the exact single-cache LP!

Also verifies the exact closed-form asymptotic dominance over BOTH YMA (2019)
Theorem 2 and Theorem 4 for K = 2t + 4 (all t >= 3) and generates exact rational
comparison tables.
"""
import sys
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, "attempts/coded-caching-exact-tradeoff/code/man-corner-lp")
import known_converses as kc


def Rman_chord(N, K, M, n):
    return F(2 * K - n + 1, n + 1) - F(K * (K + 1), n * (n + 1)) * M / N


def S_val(N, K, n, alpha):
    L = K - n
    beta = N - alpha * L
    return F(2 * K, n * (n + 1) * alpha) * (F(alpha * (2 * n + 1 - K), 2) - beta)


def verify_slack_identity(N, K, n, alpha):
    """Symbolically verify (on exact rational test vectors z(f)) that
    YMA Lemma 5 + concavity z(f) <= f z(1) - (f-1) z(0) yields:
        L5(z) >= Rman_chord(N, K, z(0), n) + S_val(N, K, n, alpha) * eta
    with equality for every linear z(f) = m*(N-f)/N and every piecewise-linear
    z(f) that is linear on [0, N-1] (wait: exact identity for the substituted
    form L5_sub(z0, z1) == Rman_chord(z0) + S(n,alpha) * (z1 - (N-1)/N z0))!
    """
    L = K - n
    T = n * (n + 1) // 2
    beta = N - alpha * L
    assert beta >= 1
    # Check identity as a linear function of (z0, z1) by testing 3 independent pairs:
    # (z0, z1) in {(0,0), (1,0), (0,1)}
    for z0, z1 in [(F(0), F(0)), (F(1), F(0)), (F(0), F(1))]:
        zf = lambda f: f * z1 - (f - 1) * z0
        lhs = F(1) - (z0 - z1) + (F(n * alpha * L) - n * zf(beta) - sum(zf(beta + j * alpha) for j in range(L))) / (T * alpha)
        eta = z1 - F(N - 1, N) * z0
        rhs = Rman_chord(N, K, z0, n) + S_val(N, K, n, alpha) * eta
        assert lhs == rhs, f"Identity failed at {(N, K, n, alpha, z0, z1)}: {lhs} != {rhs}"


def mixed_n_bound(N, K, M, all_alpha=True):
    pos, neg = [], []
    best = F(0)
    best_witness = None
    for n in range(max(1, K - N + 1), K):
        L = K - n
        amax = (N - 1) // L
        alist = range(1, amax + 1) if all_alpha else [amax]
        for alpha in alist:
            s = S_val(N, K, n, alpha)
            r = Rman_chord(N, K, M, n)
            if s >= 0:
                if r > best:
                    best = r
                    best_witness = ("single", n, alpha)
                pos.append((n, alpha, s, r))
            else:
                neg.append((n, alpha, s, r))
    for n1, a1, s1, r1 in neg:
        for n2, a2, s2, r2 in pos:
            val = (s2 * r1 - s1 * r2) / (s2 - s1)
            if val > best:
                best = val
                best_witness = ("mix", (n1, a1), (n2, a2))
    return best, best_witness


def eval_L5_at_z(N, K, n, alpha, z_fn):
    L = K - n
    T = n * (n + 1) // 2
    beta = N - alpha * L
    return F(1) - (z_fn(0) - z_fn(1)) + (
        F(n * alpha * L) - n * z_fn(beta) - sum(z_fn(beta + j * alpha) for j in range(L))
    ) / (T * alpha)


def bounded_slope_L5_exact(N, K, M, n, alpha):
    """Exact minimum of L5(n, alpha; z) over all concave z with 0 <= delta_0 <= ... <= delta_{N-1} <= 1
    and sum delta_i = m <= M.
    Note: since L5 is nonincreasing in m (Wait: check whether m = M is always worst-case!
    Actually allow any m <= M: extreme points of {0 <= d_0 <= ... <= d_{N-1} <= 1, sum d_i <= M}
    are ALL two-step trapezoids with sum = M PLUS the all-step {0, 1} points with sum <= M!).
    """
    best_min = None
    best_ab = None
    # Extreme points with sum d_i = M:
    for a in range(N + 1):
        for b in range(a, N + 1):
            if N - b <= M <= N - a:
                if a == b:
                    if M != N - a:
                        continue
                    theta = F(0)
                else:
                    theta = (M - (N - b)) / (b - a)
                def z_fn(f, a=a, b=b, theta=theta):
                    if f >= b:
                        return F(N - f)
                    elif f >= a:
                        return F(N - b) + theta * (b - f)
                    else:
                        return F(N - b) + theta * (b - a)
                val = eval_L5_at_z(N, K, n, alpha, z_fn)
                if best_min is None or val < best_min:
                    best_min = val
                    best_ab = (a, b, theta)
    # Extreme points with sum d_i < M (all d_i in {0, 1}, so a == b and N - a < M):
    for a in range(N + 1):
        if N - a < M:
            def z_fn_int(f, a=a):
                return F(N - max(f, a))
            val = eval_L5_at_z(N, K, n, alpha, z_fn_int)
            if best_min is None or val < best_min:
                best_min = val
                best_ab = (a, a, F(0))
    return best_min, best_ab


def cross_check_bounded_slope_lp(N, K, M, n, alpha):
    """Independently solve min L5(n, alpha; delta) over 0 <= d_0 <= ... <= d_{N-1} <= 1, sum d_i <= M
    using SciPy LP and verify exact match with bounded_slope_L5_exact."""
    L = K - n
    T = n * (n + 1) // 2
    beta = N - alpha * L
    # L5 = 1 + n*L/T - d_0 - (1/(T*alpha)) * [ n * sum_{i=beta}^{N-1} d_i + sum_{j=0}^{L-1} sum_{i=beta+j*alpha}^{N-1} d_i ]
    c = np.zeros(N)
    c[0] -= 1.0
    coef = 1.0 / (T * alpha)
    for i in range(beta, N):
        c[i] -= n * coef
    for j in range(L):
        for i in range(beta + j * alpha, N):
            c[i] -= coef
    # Constraints: d_i - d_{i+1} <= 0, sum d_i <= M, 0 <= d_i <= 1
    A_ub = np.zeros((N, N))
    b_ub = np.zeros(N)
    for i in range(N - 1):
        A_ub[i, i] = 1.0
        A_ub[i, i + 1] = -1.0
    A_ub[N - 1, :] = 1.0
    b_ub[N - 1] = float(M)
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=[(0, 1)] * N, method="highs")
    assert res.status == 0
    lp_val = 1.0 + (n * L) / T + res.fun
    ex_val, _ = bounded_slope_L5_exact(N, K, M, n, alpha)
    assert abs(lp_val - float(ex_val)) < 1e-11, (N, K, M, n, alpha, lp_val, float(ex_val))


def main():
    # 1. Verify exact slack identity for all 3 <= K <= 12, K <= N <= 25
    cnt = 0
    for K in range(3, 13):
        for N in range(K, 26):
            for n in range(1, K):
                L = K - n
                for alpha in range(1, (N - 1) // L + 1):
                    verify_slack_identity(N, K, n, alpha)
                    cnt += 1
    print(f"[PASS] Verified exact slack identity (*) on {cnt} (N,K,n,alpha) tuples!")

    # 2. Cross-check bounded-slope extreme-point formula against LP
    cnt2 = 0
    for K, t, N in [(6, 2, 8), (6, 2, 11), (6, 2, 15), (7, 2, 9), (7, 2, 10),
                    (7, 3, 9), (8, 2, 10), (8, 2, 11), (8, 2, 12), (8, 3, 14), (9, 4, 11)]:
        M = F(t * N, K)
        for n in range(1, K):
            a = (N - 1) // (K - n)
            cross_check_bounded_slope_lp(N, K, M, n, a)
            cnt2 += 1
    print(f"[PASS] Cross-checked bounded-slope extreme-point formula against LP on {cnt2} instances!")

    # 3. Verify asymptotic closed-form theorem for K = 2t + 4, t >= 3 (up to t = 60!)
    for t in range(3, 61):
        K = 2 * t + 4
        our_inf = F(t * t + 7 * t + 11, (t + 2) ** 2)
        # Check YMA Thm 2 at N = inf
        yma2_inf = max(
            s - 1 + a - F(s * (s - 1) + 2 * a * s, 2 * K) * t
            for s in range(1, K + 1)
            for a in (F(0), F(1))
        )
        # Check YMA Thm 4 at N = inf
        yma4_inf = F(0)
        for n in range(1, K):
            if K - 2 * n - 1 <= 0:
                val = F(2 * K - n + 1, n + 1) - F(K + 1, n * (n + 1)) * t
            else:
                val = F(2 * K - n + 1, n + 1) - F(2 * (K - n), n * (n + 1)) * t
            yma4_inf = max(yma4_inf, val)
        assert our_inf > yma2_inf, (t, our_inf, yma2_inf)
        assert our_inf > yma4_inf, (t, our_inf, yma4_inf)
    print("[PASS] Verified closed-form K=2t+4 asymptotic dominance over BOTH YMA2 and YMA4 for all t=3..60!")

    # 4. Print exact rational table on key benchmark corners
    print("\nExact Rational Comparison Table (MixN = Theorem A, BSlope = Theorem B):")
    print(f"{'(N,K,t)':>10} {'MAN':>8} {'YMA2':>10} {'YMA4':>10} {'MixN':>12} {'BSlope':>12} {'Gain':>10} {'Witness'}")
    for N, K, t in [
        (6, 6, 2), (8, 6, 2), (9, 6, 2), (11, 6, 2), (12, 6, 2), (15, 6, 2), (18, 6, 2),
        (7, 7, 2), (9, 7, 2), (10, 7, 2), (11, 7, 2), (20, 7, 2), (40, 7, 2),
        (9, 7, 3),
        (10, 8, 2), (11, 8, 2), (12, 8, 2), (40, 8, 2),
        (10, 8, 3), (14, 8, 3), (15, 8, 3),
        (11, 9, 4), (12, 9, 4), (16, 9, 4),
    ]:
        M = F(t * N, K)
        man = F(K - t, t + 1)
        y2 = kc.thm2(N, K, M)
        y4 = kc.thm4(N, K, M)
        ym = max(y2, y4)
        mb, wit = mixed_n_bound(N, K, M, all_alpha=True)
        bs = max(bounded_slope_L5_exact(N, K, M, n, (N - 1) // (K - n))[0] for n in range(1, K))
        best = max(mb, bs)
        gain = best - ym
        print(f"{str((N,K,t)):>10} {str(man):>8} {str(y2):>10} {str(y4):>10} {str(mb):>12} {str(bs):>12} {float(gain):+10.5f} {wit}")


if __name__ == "__main__":
    main()
