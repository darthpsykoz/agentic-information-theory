"""Monte Carlo check of Claim 1 of 2026-12-12-codex-new-r1-f.md (layered stacks).

Run:  python3 check_layered_stacks.py      (numpy; a few minutes)

A vertically periodic stack: n layers per height H at heights z_i; layer i is a
rectangular grid with sides sqrt(A_i), sqrt(B_i) (A_i B_i = 1), rotation th_i and
origin o_i.  Claim 1 asserts
        H * D  >=  K * sum_i ((h_{i-1}+h_i)/2)^{5/3},  K = 19/(64*2^{1/3}),
under 9/10 <= A_i, B_i <= 10/9 and 32 u_i^3 < min(A_i,B_i),
u_i = ((A_i+B_i)/4 - h_{i-1} h_i)_+.  D = spatial mean of the squared distance
to the stack, estimated by uniform sampling of x,y in [0,L]^2 (L = 4000, which
approximates the horizontal spatial mean up to O(1/L)) and z in [0,H).
We report ratio = H*D / RHS (Claim 1 says ratio >= 1) with a 4-sigma error bar.
"""
import numpy as np

K = 19 / (64 * 2 ** (1 / 3))
L = 4000.0


def mean_sq_dist(z, A, th, org, H, rng, S=2_000_000, reps=4):
    n = len(z)
    vals = []
    for _ in range(reps):
        x = rng.random(S) * L
        y = rng.random(S) * L
        t = rng.random(S) * H
        best = np.full(S, np.inf)
        for i in range(n):
            a, b = np.sqrt(A[i]), np.sqrt(1 / A[i])
            c, s = np.cos(th[i]), np.sin(th[i])
            u = (c * x + s * y) - org[i][0]
            v = (-s * x + c * y) - org[i][1]
            du = u - a * np.round(u / a)
            dv = v - b * np.round(v / b)
            q = du * du + dv * dv
            for k in (-1, 0, 1):
                dz = t - (z[i] + k * H)
                best = np.minimum(best, q + dz * dz)
        vals.append(best.mean())
        se = best.std() / np.sqrt(S)
    vals = np.array(vals)
    return vals.mean(), max(vals.std() / np.sqrt(reps), se / np.sqrt(reps))


def rhs(z, H):
    n = len(z)
    h = [(z[(i + 1) % n] - z[i]) % H if n > 1 else H for i in range(n)]
    return K * sum(((h[i - 1] + h[i]) / 2) ** (5 / 3) for i in range(n)), h


def admissible(z, A, H):
    _, h = rhs(z, H)
    n = len(z)
    ok = True
    for i in range(n):
        Ai, Bi = A[i], 1 / A[i]
        u = max((Ai + Bi) / 4 - h[i - 1] * h[i], 0)
        ok &= (0.9 <= Ai <= 10 / 9) and 32 * u ** 3 < min(Ai, Bi)
    return ok


def run(name, z, A, th, org, H, rng):
    R, h = rhs(z, H)
    D, se = mean_sq_dist(z, A, th, org, H, rng)
    adm = admissible(z, A, H)
    r = H * D / R
    print(f"{name:34s} n={len(z)} adm={adm!s:5s} ratio={r:.5f} +- {4 * H * se / R:.5f}")
    return r


if __name__ == "__main__":
    rng = np.random.default_rng(12122026)
    # 1. BCC: two square layers, gap 1/2, half shift  -> ratio 1
    run("BCC", [0, .5], [1, 1], [0, 0], [(0, 0), (.5, .5)], 1.0, rng)
    # 2. simple cubic stack (no shift), gaps 1 -> admissible? (c=1)
    run("simple cubic", [0], [1], [0], [(0, 0)], 1.0, rng)
    # 3. FCC-like ABC stacking is not rectangular; skip.  Quarter shift BCC variant
    run("square layers, quarter shift", [0, .5], [1, 1], [0, 0], [(0, 0), (.25, .25)], 1.0, rng)
    # 4. near-BCC perturbations.  Both layers share the SAME rectangular lattice
    #    (common A, no rotation) and the second origin is the half-period
    #    (sqrt(A)/2, 1/(2 sqrt(A))) plus a small offset, so the stack is periodic.
    #    (If the two layers have different A, or a relative rotation, the layers
    #    are incommensurate and the spatial mean averages over all relative
    #    shifts -- a far-from-BCC configuration with ratio ~1.12.)
    for j in range(16):
        eps = [0.01, 0.03, 0.06, 0.1][j % 4]
        z = [0, 0.5 + eps * rng.normal()]
        a = float(np.exp(eps * rng.normal()))
        A = [a, a]
        org = [(0, 0), (np.sqrt(a) * (0.5 + eps * rng.normal()),
                        (0.5 + eps * rng.normal()) / np.sqrt(a))]
        run(f"near-BCC eps={eps} #{j // 4}", z, A, [0, 0], org, 1.0, rng)
    # 4b. same lattice, relative rotation 0.02 rad (incommensurate, moire)
    run("BCC layers, rel. rotation 0.02", [0, .5], [1, 1], [0, 0.02], [(0, 0), (.5, .5)], 1.0, rng)
    run("BCC layers, A = 1 vs 1.03", [0, .5], [1, 1.03], [0, 0], [(0, 0), (.5, .5)], 1.0, rng)
    # 5. random admissible stacks with independent rotations
    cnt = 0
    while cnt < 8:
        n = int(rng.integers(2, 6))
        gaps = rng.uniform(0.45, 0.8, size=n)
        H = gaps.sum()
        z = list(np.concatenate([[0], np.cumsum(gaps)[:-1]]))
        A = list(rng.uniform(0.9, 10 / 9, size=n))
        th = list(rng.uniform(0, np.pi / 2, size=n))
        org = [tuple(rng.uniform(0, 1, 2)) for _ in range(n)]
        if not admissible(z, A, H):
            continue
        run(f"random admissible #{cnt}", z, A, th, org, H, rng)
        cnt += 1
    # 6. outside the hypotheses: small gaps (for information only)
    for j in range(3):
        n = 4
        gaps = rng.uniform(0.2, 0.4, size=n)
        H = gaps.sum()
        z = list(np.concatenate([[0], np.cumsum(gaps)[:-1]]))
        A = [1.0] * n
        org = [tuple(rng.uniform(0, 1, 2)) for _ in range(n)]
        run(f"non-admissible small gaps #{j}", z, A, [0] * n, org, H, rng)
