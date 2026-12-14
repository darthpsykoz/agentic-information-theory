r"""Independent audit and sharpening verifier for shannon-capacity-c9.

Independently audits:
  1. attempts/shannon-capacity-c9/2026-12-12-codex-new-r1-g.md (Attempt 1)
  2. attempts/shannon-capacity-c9/2026-12-13-codex-scheduled.md (Attempt 2)

And certifies three sharpenings / extensions:
  - Sharpening 1: Complete classification and exact enumeration of 78-word
    independent sets in C_9^{\boxtimes 3} (11,747,592 total; 1,527,984 maximal).
  - Sharpening 2: Strict improvement of the product local optimality radius of
    Q = B_1 x ... x B_k in C_9^{\boxtimes 3k} from |Q \ S| <= 17 to |Q \ S| <= 26
    (with local (81^k - 1)-rigidity: S not subset Q => |S| <= 81^k - 2), plus
    explicit sharpness witness at |Q \ S| = 54 with |S| = 81^k for all k >= 1.
  - Sharpening 3: Exact octant-clique covering identity for C_{2^d+1}^{\boxtimes d}
    (checked for d = 2, 3, 4, 5), giving the unrestricted deficit inequality
    sum_{w in S \ Q} ((2^d - 1)/2^d)^{|I(w)|} <= |Q \ S|.
"""

from collections import Counter, deque
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, cos, pi

R9 = range(9)
V3 = tuple(product(R9, repeat=3))


def confusable(u, v):
    return all((a - b) % 9 in (0, 1, 8) for a, b in zip(u, v))


def vbit(v):
    return 1 << (81 * v[0] + 9 * v[1] + v[2])


def syndrome(v):
    return (v[0] + 2 * v[1] + 4 * v[2]) % 9


def build_base_structures():
    """Construct C_9^2 max projections, C_9^3 closed neighborhoods, and 72 planes."""
    # All 18-word independent sets in C_9^{\boxtimes 2}
    valid_rows = [
        (a, b) for a, b in combinations(R9, 2) if (b - a) % 9 not in (0, 1, 8)
    ]
    projections = []

    def build_proj(chosen):
        if len(chosen) == 9:
            projections.append(tuple((i, j) for i, r in enumerate(chosen) for j in r))
            return
        adj = chosen[-1:] + (chosen[:1] if len(chosen) == 8 else [])
        for r in valid_rows:
            if all((x - y) % 9 not in (0, 1, 8) for s in adj for x in r for y in s):
                build_proj(chosen + [r])

    build_proj([])
    assert len(projections) == 36
    # Independently verify each projection is an independent set of size 18 in C_9^{\boxtimes 2}
    for proj in projections:
        assert len(proj) == 18
        for u, v in combinations(proj, 2):
            assert not confusable(u, v)

    closed = {
        vbit(v): sum(vbit(w) for w in V3 if confusable(v, w))
        for v in V3
    }
    planes = [
        sum(vbit(v) for v in V3 if (v[0] + a * v[1] + b * v[2]) % 9 == t)
        for a, b, t in product((2, 4, 5, 7), (2, 4, 5, 7), R9)
        if a != b and a + b != 9
    ]
    assert len(set(planes)) == 72
    for b in planes:
        assert b.bit_count() == 81
        for v in V3:
            bv = vbit(v)
            if b & bv:
                assert (b & closed[bv]) == bv

    inter_sizes = Counter((a & b).bit_count() for a, b in combinations(planes, 2))
    assert set(inter_sizes.keys()) == {0, 9, 27}

    slices = {}
    lifts = {}
    for axis, start in product(range(3), R9):
        pair = (start, (start + 1) % 9)
        slices[axis, start] = sum(vbit(v) for v in V3 if v[axis] in pair)
        for b in planes:
            assert (b & slices[axis, start]).bit_count() == 18
        lifts[axis, start] = [
            tuple(
                sum(vbit(u[:axis] + (lvl,) + u[axis:]) for lvl in pair)
                for u in proj
            )
            for proj in projections
        ]

    # Verify single orbit of 72 planes under D_9 \wr S_3
    p0 = planes[0]
    orbit = set()
    for perm in permutations(range(3)):
        for signs in product((-1, 1), repeat=3):
            for shift in R9:
                # Shifting coordinate 0 by shift already translates all t mod 9
                img = 0
                for v in V3:
                    if p0 & vbit(v):
                        w = [0, 0, 0]
                        for k in range(3):
                            w[k] = (signs[k] * v[perm[k]] + (shift if k == 0 else 0)) % 9
                        img |= vbit(tuple(w))
                orbit.add(img)
    assert orbit == set(planes)
    return projections, closed, planes, slices, lifts


def audit_attempt1_and_78_leaves(closed, planes, slices, lifts):
    """Audit Attempt 1 (margin > 6 for |S| >= 78, 77-word sharpness, slope bound)
    and collect exact leaf statistics at target = 78 and target = 79."""

    def impose(todo, allowed, required, forced, target):
        if not todo:
            yield allowed, forced
            return
        key = todo[0]
        for groups in lifts[key]:
            possible = allowed & (~slices[key] | sum(groups))
            oblig = required + groups
            chosen = forced
            while possible.bit_count() >= target and not (chosen & ~possible):
                for grp in oblig:
                    avail = possible & grp
                    if not avail:
                        break
                    if avail != grp and not (chosen & avail):
                        chosen |= avail
                        possible &= ~(closed[avail] ^ avail)
                        break
                else:
                    yield from impose(todo[1:], possible, oblig, chosen, target)
                    break
                if not avail:
                    break

    canon_triples = [
        t for t in combinations(R9, 3)
        if all(t <= tuple(sorted((s * x + k) % 9 for x in t))
               for s in (-1, 1) for k in R9)
    ]
    assert len(canon_triples) == 7

    leaves78 = Counter()
    leaves79 = Counter()
    assignments78 = 0
    slice_masks = tuple(slices.values())

    def branch_exact(allowed, plane, chosen=0):
        tot = allowed.bit_count() + chosen.bit_count()
        if tot < 78:
            return
        outside = allowed & ~plane
        if not outside:
            k = chosen.bit_count()
            a_cnt = allowed.bit_count()
            leaves78[(a_cnt, k)] += 1
            if tot >= 79:
                leaves79[(a_cnt, k)] += 1
                assert k <= 2
                assert not k or tot < 80
            # Independently verify Attempt 1's margin > 6 on EVERY slice for EVERY 78-word leaf!
            slack = tot - 78
            for d in slice_masks:
                margin_lb = (allowed & d).bit_count() - (chosen & d).bit_count() - slack
                assert margin_lb > 6
            return
        pt = outside & -outside
        branch_exact(allowed ^ pt, plane, chosen)
        branch_exact(allowed & ~closed[pt], plane, chosen | pt)

    for ts in combinations_with_replacement(canon_triples, 3):
        todo = [(axis, ts[axis][j]) for j in range(3) for axis in range(3)]
        for allowed, forced in impose(todo, (1 << 729) - 1, (), 0, 78):
            matching_planes = [b for b in planes if not (forced & ~b)]
            assert len(matching_planes) >= 1
            branch_exact(allowed, matching_planes[0])
            assignments78 += 1

    assert assignments78 == 6048
    assert leaves79 == Counter({(77, 2): 7414, (78, 1): 28470, (81, 0): 6048})
    assert max(k for _, k in leaves78) == 6
    assert min(a for a, _ in leaves78) == 72

    # Verify Attempt 1's 77-word sharpness example
    ex_x = [(5, 6, 4), (6, 7, 0), (6, 7, 2), (7, 6, 6), (7, 7, 4)]
    x_mask = sum(vbit(v) for v in ex_x)
    s77 = sum(
        vbit(v) for v in V3
        if (v[0] + 7 * v[1] + 4 * v[2] - 5) % 9 == 0 and not (closed[vbit(v)] & x_mask)
    ) | x_mask
    assert s77.bit_count() == 77
    for v in V3:
        bv = vbit(v)
        if s77 & bv:
            assert (s77 & closed[bv]) == bv
    best_min_margin = max(
        min((s77 & d & b).bit_count() - (s77 & d & ~b).bit_count() for d in slice_masks)
        for b in planes
    )
    assert best_min_margin == 6

    # Exhaustively verify Attempt 1 Claim 2's slope-intersection bound:
    # Distinct slopes m != m' (mod 9), unit intercept gaps => |L cap L'| <= 6.
    units = (1, 2, 4, 5, 7, 8)
    max_inter_unit_diff = 0
    max_inter_nonunit_diff = 0
    for m1, m2 in product(units, units):
        if m1 == m2:
            continue
        for c1, g1, d1, g2 in product(R9, units, R9, units):
            l1 = {( (m1 * v + c) % 9, v ) for v in R9 for c in (c1, (c1 + g1) % 9)}
            l2 = {( (m2 * v + d) % 9, v ) for v in R9 for d in (d1, (d1 + g2) % 9)}
            inter = len(l1 & l2)
            if (m1 - m2) % 9 in (3, 6):
                max_inter_nonunit_diff = max(max_inter_nonunit_diff, inter)
            else:
                max_inter_unit_diff = max(max_inter_unit_diff, inter)
    assert max_inter_unit_diff == 4
    assert max_inter_nonunit_diff == 6

    # Verify Lovasz theta numerical values and 346^3 < 81^4
    theta_c9 = 9 * cos(pi / 9) / (1 + cos(pi / 9))
    assert 4.36008 < theta_c9 < 4.36010
    assert int(theta_c9 ** 4) == 361
    assert int(theta_c9 ** 5) == 1575
    assert 346 ** 3 < 81 ** 4

    print("[Audit 1] Full-slice assignments (target=78):", assignments78)
    print("[Audit 1] Exact leaves (target=78):", sorted(leaves78.items()))
    print("[Audit 1] Exact leaves (target=79):", sorted(leaves79.items()))
    print("[Audit 1] 77-word best min margin:", best_min_margin)
    print("[Audit 1] Slope intersections (unit diff / nonunit diff):",
          max_inter_unit_diff, "/", max_inter_nonunit_diff)


def audit_attempt2_and_classify_78():
    """Independently verify Attempt 2 (Claim 1 & Claim 2 at DELETE_LIMIT=17)
    and prove Sharpening 1 (complete exact 78-word classification & maximality)."""
    P = [v for v in V3 if syndrome(v) == 0]
    O = [v for v in V3 if syndrome(v) != 0]
    P_idx = {v: i for i, v in enumerate(P)}
    N = [sum(1 << P_idx[u] for u in P if confusable(v, u)) for v in O]

    # Verify algebraic degree characterization: deg = 4 iff syn in {3,6}, else 3
    deg_by_syn = Counter((syndrome(v), N[i].bit_count()) for i, v in enumerate(O))
    assert deg_by_syn == Counter({
        (1, 3): 81, (2, 3): 81, (3, 4): 81, (4, 3): 81,
        (5, 3): 81, (6, 4): 81, (7, 3): 81, (8, 3): 81,
    })

    # Verify pairwise intersection structure (both nonconfusable and confusable)
    nonconf_union = Counter()
    nonconf_inter = Counter()
    conf_inter = Counter()
    for i, j in combinations(range(len(O)), 2):
        di, dj = N[i].bit_count(), N[j].bit_count()
        inter = (N[i] & N[j]).bit_count()
        uni = di + dj - inter
        if confusable(O[i], O[j]):
            conf_inter[(min(di, dj), max(di, dj), inter)] += 1
        else:
            nonconf_inter[(min(di, dj), max(di, dj), inter)] += 1
            nonconf_union[(min(di, dj), max(di, dj), uni)] += 1

    assert max(inter for _, _, inter in nonconf_inter) == 2
    assert nonconf_union[(3, 3, 4)] == 243
    assert min(uni for _, _, uni in nonconf_union) == 4
    # Distinct outsiders never have identical P-neighborhoods
    assert len(set(N)) == len(O) == 648

    # Attempt 2 counts
    count_80 = 72 * 81
    count_79 = 72 * (comb(81, 2) + 486 + 243)
    max_79 = 72 * (486 + 243)
    assert count_80 == 5832
    assert count_79 == 285768
    assert max_79 == 52488

    # Verify Aut(C_9^3, P) acts transitively on deg-3 and deg-4 outsiders
    def cyc(v):
        return ((-v[2]) % 9, v[0], v[1])

    def neg(v):
        return ((-v[0]) % 9, (-v[1]) % 9, (-v[2]) % 9)

    for v in P:
        assert syndrome(cyc(v)) == 0 and syndrome(neg(v)) == 0
    # Verify cyc and neg preserve confusability on all of V3 (check against 0, since linear!)
    for d in product((-1, 0, 1), repeat=3):
        dmod = tuple(x % 9 for x in d)
        assert confusable((0, 0, 0), cyc(dmod)) and confusable((0, 0, 0), neg(dmod))
    assert {(pow(2, k, 9) * s) % 9 for k in range(3) for s in (1, -1)} == {1, 2, 4, 5, 7, 8}
    assert {(3 * pow(2, k, 9) * s) % 9 for k in range(3) for s in (1, -1)} == {3, 6}

    # Independently verify Attempt 2 Claim 2 (DELETE_LIMIT = 17) via the 3-orbit reduction
    O_idx = {v: i for i, v in enumerate(O)}

    def rect(i, j):
        return sum(N[j] << (81 * u) for u in range(81) if (N[i] >> u) & 1)

    def compat(u, v):
        return not (confusable(O[u[0]], O[v[0]]) and confusable(O[u[1]], O[v[1]]))

    def max_cnt(mask, cands, limit):
        best = 0
        for idx, (w, m) in enumerate(cands):
            nm = mask | m
            rem = [
                (w2, m2) for w2, m2 in cands[idx + 1:]
                if (nm | m2).bit_count() <= limit and compat(w, w2)
            ]
            best = max(best, 1 + max_cnt(nm, rem, limit))
        return best

    best17 = 0
    for r, s in ((1, 1), (1, 3), (3, 3)):
        a, b = O_idx[(r, 0, 0)], O_idx[(s, 0, 0)]
        anc = rect(a, b)
        cands = []
        for x in range(len(O)):
            ox = (N[x] & N[a]).bit_count()
            if not ox:
                continue
            for y in range(len(O)):
                oy = (N[y] & N[b]).bit_count()
                if not oy:
                    continue
                uni = anc.bit_count() + N[x].bit_count() * N[y].bit_count() - ox * oy
                if uni <= 17 and compat((a, b), (x, y)):
                    cands.append(((x, y), rect(x, y)))
        best17 = max(best17, 1 + max_cnt(anc, cands, 17))
    assert best17 == 4
    print("[Audit 2] 80-word:", count_80, "79-word:", count_79, "(maximal:", max_79, ")")
    print("[Audit 2] Max two-block outsiders at budget 17 (3-orbit check):", best17)

    # Sharpening 1: Enumerate ALL connected outsider sets X in O with 1 <= |X| <= 6 and |N_P(X)| <= |X| + 3
    conf_mask = [0] * len(O)
    ov_adj = [[] for _ in range(len(O))]
    for i in range(len(O)):
        cm = 0
        for j in range(len(O)):
            if confusable(O[i], O[j]):
                cm |= 1 << j
            elif N[i] & N[j]:
                ov_adj[i].append(j)
        conf_mask[i] = cm

    counts_78 = Counter()
    non_max_tight = 0
    for s in range(len(O)):
        def dfs78(k, mask, front_mask, excl_mask, chosen_mask, conf_union):
            nonlocal non_max_tight
            f = mask.bit_count()
            if f <= k + 3:
                counts_78[(k, f)] += 1
                if f == k + 3:
                    # Directly verify inclusion-maximality: no outsider y outside chosen_mask
                    # is nonconfusable with X and has N[y] subset mask!
                    avail_y = ((1 << len(O)) - 1) ^ conf_union
                    # Only y overlapping mask can have N[y] subset mask
                    # Check all y with (N[y] & ~mask) == 0 and (avail_y >> y) & 1
                    m_check = avail_y
                    while m_check:
                        lsb = m_check & -m_check
                        y = lsb.bit_length() - 1
                        m_check ^= lsb
                        if (N[y] & ~mask) == 0:
                            non_max_tight += 1
            if k == 6:
                return
            fm = front_mask & ~excl_mask
            while fm:
                lsb = fm & -fm
                v = lsb.bit_length() - 1
                fm ^= lsb
                excl_mask |= lsb
                nm = mask | N[v]
                if nm.bit_count() <= 9:
                    nfm = front_mask
                    for w in ov_adj[v]:
                        if w > s:
                            nfm |= 1 << w
                    nfm &= ~(excl_mask | conf_mask[v])
                    dfs78(k + 1, nm, nfm, excl_mask | conf_mask[v],
                          chosen_mask | lsb, conf_union | conf_mask[v])

        init_excl = ((1 << (s + 1)) - 1) | conf_mask[s]
        init_front = 0
        for w in ov_adj[s]:
            if w > s:
                init_front |= 1 << w
        init_front &= ~init_excl
        dfs78(1, N[s], init_front, init_excl, 1 << s, conf_mask[s])

    expected_78 = Counter({
        (1, 3): 486, (1, 4): 162, (2, 4): 243, (2, 5): 7047,
        (3, 6): 8748, (4, 7): 4050, (5, 8): 972, (6, 9): 243,
    })
    assert counts_78 == expected_78
    assert non_max_tight == 0

    per_plane_78 = comb(81, 3) + sum(
        cnt * comb(81 - f, (3 + k) - f) for (k, f), cnt in counts_78.items()
    )
    per_plane_max78 = sum(cnt for (k, f), cnt in counts_78.items() if f == k + 3)
    assert per_plane_78 == 163161
    assert per_plane_max78 == 21222
    assert 72 * per_plane_78 == 11747592
    assert 72 * per_plane_max78 == 1527984
    print("[Sharpening 1] 78-word exact counts per plane:", sorted(counts_78.items()))
    print("[Sharpening 1] Total 78-word codes:", 72 * per_plane_78,
          "(inclusion-maximal:", 72 * per_plane_max78, ")")
    return P, O, N, conf_mask


def certify_sharpening2_radius26(P, O, N, conf_mask):
    r"""Certify Sharpening 2: Local optimality & (81^k - 1)-rigidity for |Q \ S| <= 26,
    and verify the universal sharpness witness at |Q \ S| = 54."""
    O_idx = {v: i for i, v in enumerate(O)}
    hit_by = [[] for _ in range(81)]
    for i, m in enumerate(N):
        for u in range(81):
            if (m >> u) & 1:
                hit_by[u].append(i)

    # 1. Enumerate all connected neighborhood-unions U of size <= 8 containing (1,0,0) or (3,0,0)
    seen_U = set()
    for r in (1, 3):
        x0 = O_idx[(r, 0, 0)]
        q = deque([N[x0]])
        seen_U.add(N[x0])
        while q:
            U = q.popleft()
            cands = set()
            m = U
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                m ^= lsb
                for x in hit_by[u]:
                    cands.add(x)
            for x in cands:
                nU = U | N[x]
                if nU != U and nU.bit_count() <= 8 and nU not in seen_U:
                    seen_U.add(nU)
                    q.append(nU)
    assert len(seen_U) == 18823

    a1 = {0: 0, 1: 0, 2: 0, 3: 1, 4: 2, 5: 2, 6: 3, 7: 4, 8: 5}
    # Verify superadditivity of a1 on {0..8}
    for x in range(9):
        for y in range(9 - x):
            assert a1[x] + a1[y] <= a1[x + y]

    # 2. Verify Distinct-Anchor Clique Cover Lemma for all 18,823 masks U
    #    and simultaneously verify the 4-element U rigidity property (alpha=2 => |A(U)|=2)
    u4_ind2_count = 0
    for U in seen_U:
        sz = U.bit_count()
        cand = set()
        m = U
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            for x in hit_by[u]:
                if (N[x] & ~U) == 0:
                    cand.add(x)
        verts = list(cand)
        k = len(verts)

        if sz == 4:
            has_ind2 = any(
                not (conf_mask[verts[i]] & (1 << verts[j]))
                for i, j in combinations(range(k), 2)
            )
            if has_ind2:
                u4_ind2_count += 1
                assert k == 2
                assert N[verts[0]].bit_count() == 3 and N[verts[1]].bit_count() == 3

        # Build local adjacency (irreflexive) for Bron-Kerbosch
        u_list = [u for u in range(81) if (U >> u) & 1]
        v_adj = [0] * k
        for i in range(k):
            for j in range(k):
                if i != j and (conf_mask[verts[i]] & (1 << verts[j])):
                    v_adj[i] |= 1 << j
        u_cliques = []
        for u in u_list:
            vm = 0
            for i, v in enumerate(verts):
                if (N[v] >> u) & 1:
                    vm |= 1 << i
            clqs = []

            def bk(R_m, P_m, X_m):
                if not P_m and not X_m:
                    if R_m:
                        clqs.append(R_m)
                    return
                piv = (P_m | X_m) & -(P_m | X_m)
                pi = piv.bit_length() - 1
                c_m = P_m & ~v_adj[pi]
                while c_m:
                    lsb = c_m & -c_m
                    vi = lsb.bit_length() - 1
                    c_m ^= lsb
                    bk(R_m | lsb, P_m & v_adj[vi], X_m & v_adj[vi])
                    P_m ^= lsb
                    X_m |= lsb

            bk(0, vm, 0)
            u_cliques.append(clqs)

        all_v = (1 << k) - 1
        max_q = a1[sz]

        def bt(covered, used_u, depth):
            if covered == all_v:
                return True
            if depth == max_q:
                return False
            uncov = all_v ^ covered
            lsb = uncov & -uncov
            for ui in range(len(u_list)):
                if (used_u >> ui) & 1:
                    continue
                for cl in u_cliques[ui]:
                    if cl & lsb:
                        if bt(covered | cl, used_u | (1 << ui), depth + 1):
                            return True
            return False

        assert bt(0, 0, 0), f"Distinct-anchor cover failed for |U|={sz}"

    assert u4_ind2_count == 1
    print("[Sharpening 2] Distinct-Anchor Clique Cover verified on all", len(seen_U), "masks (|U| <= 8).")

    # 3. Compute exact single-group upper bound b(s) for s in {9, 12..26}
    def max_sum_a1(q, max_d, budget):
        dp = {0: 0}
        for _ in range(q):
            ndp = {}
            for cur_s, cur_v in dp.items():
                for d in range(3, max_d + 1):
                    ns = cur_s + d
                    if ns <= budget:
                        nv = cur_v + a1[d]
                        if nv > ndp.get(ns, -1):
                            ndp[ns] = nv
            dp = ndp
        return max(dp.values()) if dp else 0

    b = {}
    for s in range(9, 27):
        best_ub = 0
        for m in range(3, s // 3 + 1):
            for n in range(m, s // 3 + 1):
                if s > m * n:
                    continue
                if m == 4 and n == 4 and s <= 15:
                    # Exact 4x4 rigidity: if alpha(A(U))=alpha(A(W))=2 then |A(U)|=|A(W)|=2,
                    # so 4 pairs require |D|=16 and 3 pairs require |D|>=15!
                    ub = 2 if s <= 14 else 3
                else:
                    ub1 = max_sum_a1(a1[m], n, s - 3 * (m - a1[m]))
                    ub2 = max_sum_a1(a1[n], m, s - 3 * (n - a1[n]))
                    ub = min(ub1, ub2)
                best_ub = max(best_ub, ub)
        if best_ub > 0:
            b[s] = best_ub

    expected_b = {
        9: 1, 12: 2, 13: 2, 14: 2, 15: 3, 16: 4, 17: 4, 18: 4, 19: 4,
        20: 5, 21: 6, 22: 6, 23: 7, 24: 7, 25: 8, 26: 8,
    }
    assert b == expected_b
    print("[Sharpening 2] Single-group upper bound b(s):", b)

    # 4. Verify connected overlap components of size m = 1, 2, 3, 4 and impossibility of m >= 5
    def max_inter(sa, sb):
        return 2 if (sa == 9 and sb == 9) else min(sa // 3, sb // 3)

    # m = 1
    m1_max = max(8 * b[s] - 3 * s for s in b)
    assert m1_max == -11
    print(f"[Sharpening 2] m=1: max(8*|X2|-3*|D2|) <= {m1_max}")

    # m = 2, 3, 4 (connected => every s_a <= 20, spanning subgraph of K_2, K_3, K_4-e)
    vals20 = [9, 12, 13, 14, 15, 16, 17, 18, 19, 20]
    for m, nbrs in [
        (2, [[1], [0]]),
        (3, [[1, 2], [0, 2], [0, 1]]),
        (4, [[1, 2, 3], [0, 2, 3], [0, 1], [0, 1]]),
    ]:
        perms = list(permutations(range(m)))
        worst_margin = -999
        min_lb = 999
        for s in product(vals20, repeat=m):
            best_lb = 0
            for p in perms:
                seen = 0
                cur = 0
                for u in p:
                    pen = sum(max_inter(s[u], s[v]) for v in nbrs[u] if (seen >> v) & 1)
                    if s[u] > pen:
                        cur += s[u] - pen
                    seen |= 1 << u
                if cur > best_lb:
                    best_lb = cur
            min_lb = min(min_lb, best_lb)
            if best_lb <= 26:
                val = sum(b[x] for x in s)
                margin = 8 * val - 3 * best_lb
                worst_margin = max(worst_margin, margin)
                assert margin <= -10, f"Margin failed for m={m}, s={s}: {margin}"
        print(f"[Sharpening 2] m={m}: min_lb={min_lb}, max(8*|X2|-3*|D2|) <= {worst_margin}")

    # m = 5: find all non-isomorphic edge-maximal K_4-free graphs on 5 vertices
    edges5 = list(combinations(range(5), 2))
    k4_free = set()
    for mask in range(1 << len(edges5)):
        adj = [0] * 5
        for idx, (u, v) in enumerate(edges5):
            if (mask >> idx) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        if not any(
            all((adj[u] >> v) & 1 for u, v in combinations(q4, 2))
            for q4 in combinations(range(5), 4)
        ):
            k4_free.add(mask)

    def canon5(mask):
        adj = [0] * 5
        for idx, (u, v) in enumerate(edges5):
            if (mask >> idx) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        best = None
        for p in permutations(range(5)):
            bits = 0
            for idx, (u, v) in enumerate(edges5):
                if (adj[p[u]] >> p[v]) & 1:
                    bits |= 1 << idx
            if best is None or bits < best:
                best = bits
        return best, adj

    uniq_max5 = {}
    for mask in k4_free:
        if all((mask | (1 << idx)) not in k4_free for idx in range(len(edges5)) if not ((mask >> idx) & 1)):
            c, adj = canon5(mask)
            uniq_max5[c] = adj
    assert len(uniq_max5) == 2

    perms5 = list(permutations(range(5)))
    for idx, adj in enumerate(uniq_max5.values()):
        nbrs = [[j for j in range(5) if (adj[i] >> j) & 1] for i in range(5)]
        min_lb5 = 999
        for s in product(vals20, repeat=5):
            p0 = sorted(range(5), key=lambda i: -s[i])
            seen = 0
            lb = 0
            for u in p0:
                pen = sum(max_inter(s[u], s[v]) for v in nbrs[u] if (seen >> v) & 1)
                if s[u] > pen:
                    lb += s[u] - pen
                seen |= 1 << u
            if lb <= 26:
                best_lb = lb
                for p in perms5:
                    seen = 0
                    cur = 0
                    for u in p:
                        pen = sum(max_inter(s[u], s[v]) for v in nbrs[u] if (seen >> v) & 1)
                        if s[u] > pen:
                            cur += s[u] - pen
                        seen |= 1 << u
                    if cur > best_lb:
                        best_lb = cur
                        if best_lb > 26:
                            break
                lb = best_lb
            assert lb >= 28
            min_lb5 = min(min_lb5, lb)
        print(f"[Sharpening 2] m=5 maximal K4-free #{idx}: min_lb = {min_lb5} (> 26, impossible)")

    # 5. Verify universal sharpness witness at |Q \ S| = 54 for k = 1 and k = 2
    P_set = set(P)
    B_alt = {v for v in V3 if (v[0] + 5 * v[1] + 7 * v[2]) % 9 == 0}
    assert len(B_alt) == 81 and len(P_set & B_alt) == 27 and len(P_set - B_alt) == 54
    # k = 2 witness: replace (P \ B_alt) x {p0} by (B_alt \ P) x {p0}
    p0 = P[0]
    Q2 = {(u, v) for u in P for v in P}
    S2 = (Q2 - {(u, p0) for u in P_set - B_alt}) | {(u, p0) for u in B_alt - P_set}
    assert len(S2) == 81 * 81 and len(Q2 - S2) == 54 and len(S2 - Q2) == 54
    # Verify S2 is independent in C_9^{\boxtimes 6} (check all pairs involving S2 \ Q2)
    added = [(u, p0) for u in B_alt - P_set]
    for u, v in added:
        for x, y in S2:
            if (u, v) != (x, y):
                assert not (confusable(u, x) and confusable(v, y))
    print("[Sharpening 2] Universal sharpness witness verified: |Q \\ S| = 54, |S| = 81^k (checked k=1,2).")


def certify_sharpening3_octant_identity():
    """Verify the exact octant-clique covering identity for C_{2^d+1}^{\boxtimes d}, d = 2, 3, 4, 5."""
    for d in (2, 3, 4, 5):
        n = (1 << d) + 1
        counts = Counter()
        for eps in product((-1, 1), repeat=d):
            covered = set()
            for c in product((0, 1), repeat=d):
                syn = sum((1 << i) * c[i] * eps[i] for i in range(d)) % n
                covered.add(syn)
            assert len(covered) == (1 << d)
            for s in covered:
                counts[s] += 1
        assert counts[0] == (1 << d)
        for s in range(1, n):
            assert counts[s] == (1 << d) - 1
    print("[Sharpening 3] Octant-clique identity verified for d = 2, 3, 4, 5 (n = 5, 9, 17, 33).")


if __name__ == "__main__":
    _, closed, planes, slices, lifts = build_base_structures()
    audit_attempt1_and_78_leaves(closed, planes, slices, lifts)
    P, O, N, conf_mask = audit_attempt2_and_classify_78()
    certify_sharpening2_radius26(P, O, N, conf_mask)
    certify_sharpening3_octant_identity()
    print("ALL AUDITS AND SHARPENINGS PASSED.")
