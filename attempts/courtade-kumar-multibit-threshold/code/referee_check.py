"""Independent referee checks for 2026-12-13-codex-scheduled.md.

Run:  python3 -I attempts/courtade-kumar-multibit-threshold/code/referee_check.py
Needs numpy. Uses float64 with cancellation-free formulas (posteriors of the
complementary cells are summed directly, -x ln x near 1 uses log1p). Nothing
here is interval-certified; it is a numerical audit, not a proof.

Sections
  A  exact I(f(X);Y) for adversarial k-bit quantizers on n <= 10 at small p,
     compared with k(1-h); claim-2 stability ratio (gap/h)/sum_j d(A_j);
     low-noise prediction gap ~ (E_cut - k) p ln(1/p).
  B  single cells of mass 2^-k on n = 5 (all sets, k = 3, 4): D_p(A) > k a h.
  C  tail-symmetric quantizers (head bits x tail Hamming weight) for tail
     lengths up to 400: probes uniformity in n far beyond n <= 10.
  D  lemma-level checks: the dimension-free Bessel bound, the cube level-set
     edge inequality 2 sum_{edges} min(t_v,t_w) <= sum t_w log2(beta/t_w), and
     the head bound H(S)/h >= k|S| - 2e(S) - |S \\ {0}|/8.
"""
import itertools
import math
import random

import numpy as np

rng = random.Random(20261213)
nrng = np.random.default_rng(20261213)


def hnat(p):
    return -p * math.log(p) - (1 - p) * math.log1p(-p)


def noise(v, n, p, bits=None):
    """Apply BSC(p) noise to the coordinates in `bits` of arrays indexed by x."""
    v = v.copy()
    idx = np.arange(1 << n)
    for i in (range(n) if bits is None else bits):
        v = (1 - p) * v + p * v[idx ^ (1 << i)]
    return v


def phi_pair(x, eps):
    """-x ln x where eps = 1 - x is supplied separately (accurate near 1)."""
    out = np.zeros_like(x)
    small = x < 0.5
    xs = x[small]
    pos = xs > 0
    tmp = np.zeros_like(xs)
    tmp[pos] = -xs[pos] * np.log(xs[pos])
    out[small] = tmp
    e = eps[~small]
    out[~small] = -(1 - e) * np.log1p(-e)
    return out


def cell_scores(labels, n, k, p):
    """Return (H(f) nats, list of D_p(A_j), list of masses) for a labelling."""
    N = 1 << n
    post = []
    masses = []
    for j in range(1 << k):
        F = (labels == j).astype(float)
        masses.append(F.mean())
        post.append(noise(F, n, p))
    post = np.array(post)
    tot = post.sum(axis=0)
    D = []
    for j in range(1 << k):
        eps = tot - post[j]
        D.append(float(phi_pair(post[j], eps).sum() / N))
    m = np.array(masses)
    Hf = float(-(m[m > 0] * np.log(m[m > 0])).sum())
    return Hf, D, masses


def gap(labels, n, k, p):
    """k(ln2 - h) - I(f(X);Y), split as entropy deficit + conditional excess."""
    Hf, D, _ = cell_scores(labels, n, k, p)
    h = hnat(p)
    return (k * math.log(2) - Hf) + (sum(D) - k * h)


def subcubes(n, k):
    out = []
    for S in itertools.combinations(range(n), k):
        for pat in range(1 << k):
            mask = sum(1 << i for i in S)
            val = sum(((pat >> t) & 1) << S[t] for t in range(k))
            out.append((mask, val))
    return out


def dist_to_subcube(F, n, k, cubes, xs):
    """min |A Delta C| / 2^n over codimension-k subcubes C."""
    best = 2.0
    for mask, val in cubes:
        C = ((xs & mask) == val)
        best = min(best, float(np.mean(F != C)))
    return best


def edge_cut(labels, n):
    """E_cut = (1/2^n) sum_j |boundary(A_j)| = (2/2^n) * #bichromatic edges."""
    idx = np.arange(1 << n)
    cut = 0
    for i in range(n):
        cut += int(np.sum(labels != labels[idx ^ (1 << i)]))
    return cut / (1 << n)


# --------------------------------------------------------------- families
def fam_dictator(n, k):
    xs = np.arange(1 << n)
    return xs & ((1 << k) - 1)


def fam_swaps(n, k, r):
    lab = fam_dictator(n, k).copy()
    for _ in range(r):
        a, b = rng.randrange(1 << n), rng.randrange(1 << n)
        lab[a], lab[b] = lab[b], lab[a]
    return lab


def fam_random_balanced(n, k):
    lab = np.repeat(np.arange(1 << k), 1 << (n - k))
    nrng.shuffle(lab)
    return lab


def fam_random(n, k):
    return nrng.integers(0, 1 << k, size=1 << n)


def fam_weight_intervals(n, k):
    xs = np.arange(1 << n)
    w = np.array([bin(x).count("1") for x in xs])
    cuts = np.quantile(w, np.linspace(0, 1, (1 << k) + 1)[1:-1])
    return np.searchsorted(cuts, w, side="right").astype(int)


def fam_block_majority(n, k):
    """k bits, each the majority (ties -> first bit) of a block."""
    xs = np.arange(1 << n)
    blocks = np.array_split(np.arange(n), k)
    lab = np.zeros(1 << n, dtype=int)
    for t, B in enumerate(blocks):
        s = sum(((xs >> i) & 1) for i in B)
        bit = (2 * s > len(B)) | ((2 * s == len(B)) & ((xs >> B[0]) & 1 == 1))
        lab |= bit.astype(int) << t
    return lab


def fam_hamming_syndrome():
    """n=7, k=3: syndrome of the [7,4] Hamming code (cells = cosets)."""
    xs = np.arange(128)
    lab = np.zeros(128, dtype=int)
    for i in range(7):
        lab ^= ((xs >> i) & 1) * (i + 1)
    return lab


def fam_shortened_hamming(n):
    """k = n-4 ... use syndrome of length-n shortened code with 4 checks? no:
    cells = cosets of a code of dimension n-k given by column labels 1..n in F_2^4
    (k = 4), i.e. a 4-bit quantizer for 5 <= n <= 10."""
    xs = np.arange(1 << n)
    lab = np.zeros(1 << n, dtype=int)
    cols = [c for c in range(1, 16)][:n]
    for i, c in enumerate(cols):
        lab ^= ((xs >> i) & 1) * c
    return lab


def fam_tiny_cells(n, k):
    """One cell is a single point; rest dictator-like on the remaining labels."""
    lab = fam_dictator(n, k).copy()
    lab[lab == 0] = 1
    lab[0] = 0
    return lab


def fam_nonsurjective(n, k):
    lab = fam_dictator(n, k).copy()
    lab[lab == (1 << k) - 1] = 0
    return lab


def fam_nondecision_tiling():
    """k=3, n=4 tiling by 8 edges, every axis used twice."""
    edges = [(0b0000, 0b1000), (0b0100, 0b0110), (0b1010, 0b1110), (0b1111, 0b0111),
             (0b1011, 0b1001), (0b0101, 0b0001), (0b0010, 0b0011), (0b1100, 0b1101)]
    lab = np.zeros(16, dtype=int)
    for j, (a, b) in enumerate(edges):
        lab[a] = lab[b] = j
    return lab


def section_A():
    print("== A: adversarial quantizers, n <= 10 ==")
    ps = [1e-2, 1e-4, 1e-8]
    worst_neg = 0.0
    worst_ratio = math.inf
    pred_err = 0.0
    count = 0
    cases = []
    for n in range(2, 11):
        for k in range(1, min(n, 4) + 1):
            cases.append(("dictator", n, k, fam_dictator(n, k)))
            cases.append(("swap1", n, k, fam_swaps(n, k, 1)))
            cases.append(("swap3", n, k, fam_swaps(n, k, 3)))
            if n > k:
                cases.append(("randbal", n, k, fam_random_balanced(n, k)))
                cases.append(("rand", n, k, fam_random(n, k)))
                cases.append(("weight", n, k, fam_weight_intervals(n, k)))
            if n >= 2 * k:
                cases.append(("blockmaj", n, k, fam_block_majority(n, k)))
            if n > k:
                cases.append(("tiny", n, k, fam_tiny_cells(n, k)))
            if k >= 2:
                cases.append(("nonsurj", n, k, fam_nonsurjective(n, k)))
    cases.append(("hamming743", 7, 3, fam_hamming_syndrome()))
    for n in range(5, 11):
        cases.append(("shortHam", n, 4, fam_shortened_hamming(n)))
    cases.append(("nondectree", 4, 3, fam_nondecision_tiling()))
    lines = []
    for name, n, k, lab in cases:
        xs = np.arange(1 << n)
        cubes = subcubes(n, k)
        dsum = sum(dist_to_subcube((lab == j), n, k, cubes, xs) for j in range(1 << k))
        ecut = edge_cut(lab, n)
        for p in ps:
            g = gap(lab, n, k, p)
            h = hnat(p)
            count += 1
            worst_neg = min(worst_neg, g / h if dsum > 0 else 0.0)
            if dsum == 0:
                assert abs(g) <= 1e-9 * h + 1e-14, (name, n, k, p, g)
            else:
                assert g > 0, (name, n, k, p, g)
                worst_ratio = min(worst_ratio, (g / h) / dsum)
            Hf, _, _ = cell_scores(lab, n, k, p)
            if abs(Hf - k * math.log(2)) < 1e-12 and p == 1e-8:
                pred = (ecut - k) * p * math.log(1 / p)
                if pred > 0:
                    pred_err = max(pred_err, abs(g / pred - 1))
        if name in ("hamming743", "nondectree") or (name == "shortHam" and n in (5, 10)):
            g = gap(lab, n, k, 1e-4)
            lines.append(f"   {name:10s} n={n} k={k} E_cut={ecut:.4f} sum d={dsum:.4f} "
                         f"gap/h(p=1e-4)={g / hnat(1e-4):.4f}")
    print("\n".join(lines))
    print(f"   cases x noises: {count}; every non-tiling has gap > 0; tilings gap = 0")
    print(f"   min over non-tilings of (gap/h)/sum_j d(A_j): {worst_ratio:.4f}")
    print(f"   balanced cases at p=1e-8: max |gap/((E_cut-k) p ln(1/p)) - 1| = {pred_err:.4f}")


def section_B():
    print("== B: all cells of mass 2^-k on n = 5 ==")
    n = 5
    N = 32
    for k, p in ((3, 1e-6), (4, 1e-6), (3, 1e-2), (4, 1e-2)):
        h = hnat(p)
        size = 1 << (n - k)
        worst = math.inf
        cnt = 0
        for cell in itertools.combinations(range(N), size):
            F = np.zeros(N)
            F[list(cell)] = 1
            # subcube iff exactly n-k coordinates vary
            vary = sum(len({(x >> i) & 1 for x in cell}) > 1 for i in range(n))
            if vary == n - k:
                continue
            P = noise(F, n, p)
            Q = noise(1 - F, n, p)
            D = float(phi_pair(P, Q).sum() / N)
            a = size / N
            worst = min(worst, (D - k * a * h) / (a * h))
            cnt += 1
        assert worst > 0
        print(f"   k={k} p={p:g}: {cnt} non-subcube cells, min (D-kah)/(ah) = {worst:.4f}")


# ----------------------------------------- C: tail-symmetric quantizers
def weight_kernel(m, p):
    """Posterior kernel P(wt X_tail = u | wt Y_tail = v) and law of wt Y."""
    from scipy.stats import binom
    T = np.zeros((m + 1, m + 1))  # T[u, v] = P(wt Y = v | wt X = u)
    for u in range(m + 1):
        kept = binom.pmf(np.arange(u + 1), u, 1 - p)          # ones that stay
        flip = binom.pmf(np.arange(m - u + 1), m - u, p)      # zeros that flip
        T[u, :] = np.convolve(kept, flip)
    pu = binom.pmf(np.arange(m + 1), m, 0.5)
    joint = pu[:, None] * T
    pv = joint.sum(axis=0)
    keep = pv > 0                # drop numerically impossible output weights
    post = joint[:, keep] / pv[None, keep]  # post[u, v]
    return post, pv[keep]


def tail_symmetric_gap(S, k, m, p, post, pv):
    """S[w, u] in {0..2^k-1}: label of head pattern w with tail weight u."""
    K2 = 1 << k
    from scipy.stats import binom
    pu = binom.pmf(np.arange(m + 1), m, 0.5)  # law of tail weight
    # head channel M[w', w]
    M = np.zeros((K2, K2))
    for w in range(K2):
        for w2 in range(K2):
            d = bin(w ^ w2).count("1")
            M[w2, w] = p ** d * (1 - p) ** (k - d)
    masses = np.zeros(K2)
    posts = []
    for j in range(K2):
        Fj = (S == j).astype(float)            # [w, u]
        masses[j] = (Fj * pu[None, :]).sum() / K2
        posts.append(M @ (Fj @ post))          # [w', v]
    posts = np.array(posts)
    tot = posts.sum(axis=0)
    D = 0.0
    for j in range(K2):
        D += float((phi_pair(posts[j].ravel(), (tot - posts[j]).ravel()).reshape(K2, -1)
                    * pv[None, :]).sum() / K2)
    nz = masses[masses > 0]
    Hf = float(-(nz * np.log(nz)).sum())
    return (k * math.log(2) - Hf) + (D - k * hnat(p))


def section_C():
    print("== C: tail-symmetric quantizers, tail length up to 400 ==")
    for p in (1e-3, 1e-6):
        h = hnat(p)
        for m in (1, 5, 20, 60, 150, 400):
            post, pv = weight_kernel(m, p)
            worst = math.inf
            tried = 0
            zero_tilings = 0
            for k in (1, 2, 3):
                K2 = 1 << k
                base = np.repeat(np.arange(K2)[:, None], m + 1, axis=1)
                g0 = tail_symmetric_gap(base, k, m, p, post, pv)
                assert abs(g0) < 1e-9 * h, (k, m, p, g0)
                for trial in range(40):
                    S = base.copy()
                    mode = trial % 4
                    if mode == 0:      # perturb a few weight layers
                        for _ in range(1 + trial % 3):
                            S[rng.randrange(K2), int(nrng.binomial(m, 0.5))] = rng.randrange(K2)
                    elif mode == 1:    # head label xor a weight-threshold bit
                        t = int(nrng.binomial(m, 0.5))
                        S = S ^ (np.arange(m + 1)[None, :] >= t).astype(int)
                    elif mode == 2:    # fully random label grid
                        S = np.array([[rng.randrange(K2) for _ in range(m + 1)] for _ in range(K2)])
                    else:              # parity of tail weight mixed into one head bit
                        S = S ^ (np.arange(m + 1)[None, :] % 2)
                    g = tail_symmetric_gap(S, k, m, p, post, pv)
                    tried += 1
                    rows_const = all(len(set(S[w])) == 1 for w in range(K2))
                    if rows_const and len({S[w][0] for w in range(K2)}) == K2:
                        assert abs(g) < 1e-9 * h  # a relabelled tiling
                        continue
                    if abs(g) < 1e-9 * h:
                        # zero gap: must be a genuine subcube tiling (only possible
                        # for tiny tails); verify by expanding to the full cube.
                        assert m + k <= 10, (k, m, S)
                        n_full = m + k
                        xs = np.arange(1 << n_full)
                        wt = np.array([bin(x >> k).count('1') for x in xs])
                        lab = S[xs & (K2 - 1), wt]
                        cubes = subcubes(n_full, k)
                        assert all(dist_to_subcube(lab == j, n_full, k, cubes, xs) == 0
                                   for j in range(K2))
                        zero_tilings += 1
                        continue
                    # d0 = Pr(label differs from the head tiling); sum_j d(A_j) <= 2 d0
                    from scipy.stats import binom as _b
                    pu_ = _b.pmf(np.arange(m + 1), m, 0.5)
                    d0 = float(((S != base) * pu_[None, :]).sum() / K2)
                    assert g > 0, (k, m, p, g)
                    worst = min(worst, g / (h * 2 * d0))
            print(f"   p={p:g} tail m={m:3d}: {tried} quantizers, min gap/(2 h d0) over non-tilings = {worst:.4g}; "
                  f"zero-gap grids (verified subcube tilings) = {zero_tilings}")
            assert worst > 0


# ------------------------------------------------------- D: lemma checks
def section_D():
    print("== D: lemma-level checks ==")
    # D1: sum_i |Delta_i P_t v(x)|^2 <= 4 r^2/(1-r^2) ||v||_inf^2
    worst = 0.0
    for n in (4, 7, 10):
        idx = np.arange(1 << n)
        for _ in range(30):
            v = nrng.uniform(-1, 1, size=1 << n)
            if rng.random() < 0.5:
                v = np.sign(v)
            r = rng.uniform(0.01, 0.99)
            Pv = noise(v, n, (1 - r) / 2)
            s = sum((Pv - Pv[idx ^ (1 << i)]) ** 2 for i in range(n))
            worst = max(worst, float(s.max()) / (4 * r * r / (1 - r * r) * np.abs(v).max() ** 2))
    print(f"   Bessel bound: max ratio LHS/RHS = {worst:.4f} (must be <= 1)")
    assert worst <= 1 + 1e-12
    # D2: 2 sum_{edges vw} min(t_v,t_w) <= sum_w t_w log2(beta/t_w), beta = sum t
    worst = -math.inf
    for k in range(1, 7):
        V = 1 << k
        E = [(v, v ^ (1 << i)) for v in range(V) for i in range(k) if v < v ^ (1 << i)]
        for _ in range(300):
            mode = rng.randrange(3)
            if mode == 0:
                t = [rng.random() for _ in range(V)]
            elif mode == 1:
                t = [rng.random() if rng.random() < 0.5 else 0.0 for _ in range(V)]
            else:  # subcube-like supports
                d = rng.randrange(k + 1)
                t = [1.0 if (v >> d) == 0 else rng.random() * 1e-3 for v in range(V)]
            beta = sum(t)
            if beta == 0:
                continue
            lhs = 2 * sum(min(t[a], t[b]) for a, b in E)
            rhs = sum(x * math.log2(beta / x) for x in t if x > 0)
            worst = max(worst, lhs - rhs)
    print(f"   level-set edge inequality: max(LHS-RHS) = {worst:.3e} (must be <= 0)")
    assert worst <= 1e-9
    # D3: H(S)/h >= k|S| - 2e(S) - |S\{0}|/8 at very small p
    for p in (1e-200, 1e-300):
        h = hnat(p)
        worst = math.inf
        for k in range(1, 5):
            V = 1 << k
            M = np.array([[p ** bin(a ^ b).count("1") * (1 - p) ** (k - bin(a ^ b).count("1"))
                           for b in range(V)] for a in range(V)])
            for mask in range(1, 1 << V):
                S = [v for v in range(V) if mask >> v & 1]
                ind = np.zeros(V)
                ind[S] = 1
                mu = M @ ind
                eps = M @ (1 - ind)  # 1 - mu, computed without cancellation
                H = float(phi_pair(mu, eps).sum())
                e = sum(1 for a in S for b in S if a < b and bin(a ^ b).count("1") == 1)
                rhs = k * len(S) - 2 * e - len([v for v in S if v]) / 8
                worst = min(worst, H / h - rhs)
        print(f"   head bound at p={p:g}: min(H(S)/h - RHS) over k<=4, all S = {worst:.4f}")
        assert worst >= -1e-9


if __name__ == "__main__":
    section_A()
    section_B()
    section_C()
    section_D()
    print("all referee checks passed")
