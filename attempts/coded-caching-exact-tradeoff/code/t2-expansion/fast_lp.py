r"""Fast closed-subset, free-file-compressed, partial-symmetry Shannon LP
for centralized (N, K) coded caching with arbitrary coded placement.

Unlike dense 2^(N+K+|D|) bitmask builders, this enumerates ONLY closed subsets
(B, U, W_act, r) where:
  - B subset [|D|] is the set of included broadcasts,
  - U subset [K] is the set of included caches,
  - W_act subset A(B) \ D(U, B) is the set of extra active files (files appearing
    in some demand of B and not already decoded by (U, B)),
  - r in {0, ..., N - |A(B)|} is the count of inactive files outside A(B).

Inactive files outside A(B) are completely symmetric under file permutations
fixing A(B) pointwise, so their identity does not matter. Moreover, for any
subset S, I(i; j | S) = I(i; j | cl(S)), so iterating over closed subsets S
(with canonical representatives for inactive-file additions) generates the EXACT
same set of symmetry-reduced elemental Shannon inequalities as the full 2^n builder,
while scaling effortlessly to N = 15+, K = 7+, |D| = 3..4.
"""
from itertools import combinations, permutations
import time
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog


def compute_partial_maps(N, K, D, max_B=None):
    """For each nonempty subset B (bitmask of demands in D) with |B| <= max_B,
    compute all valid partial maps (B_dst_mask, sigma, pi_on_AB) from B into D.
    """
    m = len(D)
    if max_B is None:
        max_B = m
    # Precompute active files A(B) for each B with |B| <= max_B
    A_of_B = {}
    bms = [bm for bm in range(1, 1 << m) if bm.bit_count() <= max_B]
    for bm in bms:
        s = set()
        for j in range(m):
            if (bm >> j) & 1:
                s.update(D[j])
        A_of_B[bm] = sorted(s)

    maps_of_B = {}
    for bm in bms:
        src_idx = [j for j in range(m) if (bm >> j) & 1]
        c = len(src_idx)
        src_dem = [D[j] for j in src_idx]
        # Group users by their tuple of requested files across src_dem
        src_sig = [tuple(d[k] for d in src_dem) for k in range(K)]
        src_AB = A_of_B[bm]
        # Maps list: (dst_bm, sigma_tuple, pi_dict)
        # Wait: to avoid redundant work when two sigma give the same induced
        # action on (U, W) -- no, sigma acts directly on U! So we need all sigma.
        # Backtracking over k = 0..K-1 is MUCH faster than looping over K! when K>=7.
        res = []
        for dst_idx in permutations(range(m), c):
            dst_bm = 0
            for j in dst_idx:
                dst_bm |= (1 << j)
            dst_dem = [D[j] for j in dst_idx]
            # Quick multiplicity check on demand-vectors
            # Each file f in A(B) has a pattern of counts across src_dem;
            # pi must preserve the multiset of user-signatures modulo relabeling.
            dst_sig = [tuple(d[k] for d in dst_dem) for k in range(K)]
            # Backtrack sigma[0..K-1]
            used_u = [False] * K
            pi_fwd = {}  # src_file -> dst_file
            pi_bwd = {}  # dst_file -> src_file
            sigma = [0] * K

            def bt(k):
                if k == K:
                    res.append((dst_bm, tuple(sigma), dict(pi_fwd)))
                    return
                sk = src_sig[k]
                for u in range(K):
                    if used_u[u]:
                        continue
                    dk = dst_sig[u]
                    added = []
                    ok = True
                    for sf, df in zip(sk, dk):
                        pf = pi_fwd.get(sf)
                        if pf is not None:
                            if pf != df:
                                ok = False
                                break
                        else:
                            if df in pi_bwd:
                                ok = False
                                break
                            pi_fwd[sf] = df
                            pi_bwd[df] = sf
                            added.append((sf, df))
                    if ok:
                        used_u[u] = True
                        sigma[k] = u
                        bt(k + 1)
                        used_u[u] = False
                    for sf, df in added:
                        del pi_fwd[sf]
                        del pi_bwd[df]

            bt(0)
        maps_of_B[bm] = res
    return A_of_B, maps_of_B


class FastCachingLP:
    def __init__(self, N, K, D, max_B=None, verbose=False):
        t0 = time.time()
        self.N, self.K = N, K
        self.D = [tuple(d) for d in D]
        self.m_dem = len(self.D)
        self.max_B = self.m_dem if max_B is None else min(max_B, self.m_dem)
        assert len(set(self.D)) == self.m_dem
        self.verbose = verbose

        self.A_of_B, self.maps_of_B = compute_partial_maps(N, K, self.D, max_B=self.max_B)
        # Convert A_of_B to bitmasks and sorted lists
        self.Amask_of_B = {}
        self.free_of_B = {}
        valid_bms = [bm for bm in range(1 << self.m_dem) if bm.bit_count() <= self.max_B]
        self.valid_bms = valid_bms
        for bm in valid_bms:
            if bm == 0:
                self.Amask_of_B[0] = 0
                self.free_of_B[0] = list(range(N))
            else:
                am = 0
                for f in self.A_of_B[bm]:
                    am |= (1 << f)
                self.Amask_of_B[bm] = am
                self.free_of_B[bm] = [f for f in range(N) if not ((am >> f) & 1)]

        # Precompute bitmask lookup for decoded files D(U, B)
        self.dec_user = {}
        for bm in valid_bms:
            du = [0] * K
            for j in range(self.m_dem):
                if (bm >> j) & 1:
                    dj = self.D[j]
                    for k in range(K):
                        du[k] |= (1 << dj[k])
            self.dec_user[bm] = du

        # Precompute for each bm the list of compiled maps (dst_bm, user_img_arr, file_img_arr)
        self._compiled_maps = {}
        for bm in valid_bms:
            if bm == 0:
                continue
            cm = []
            for dst_bm, sigma, pi_fwd in self.maps_of_B[bm]:
                u_bits = [1 << sigma[k] for k in range(K)]
                f_bits = [0] * N
                for sf, df in pi_fwd.items():
                    f_bits[sf] = 1 << df
                cm.append((dst_bm, u_bits, f_bits))
            self._compiled_maps[bm] = cm

        # Canonical class cache: (bm, U_mask, W_act_mask, r) -> class_id
        # class_id == -1 means empty set (h = 0).
        self._canon_cache = {}
        self.class_key_to_id = {}
        self.id_to_class_key = []

        # Helper to map any closed state (bm, U, W_act_full, r) where W_act_full is
        # bitmask of active files in S (including decoded ones), to class_id.
        # Full library (popcount(W_act_full) + r == N) -> ("full",)
        self._full_id = self._get_or_add_class(("full",))

        # Enumerate all closed states and generate elemental inequalities
        self._build_all()
        if verbose:
            print(
                f"FastCachingLP(N={N}, K={K}, |D|={self.m_dem}): "
                f"{self.num_classes} classes, {len(self.ineq_ids)} distinct ineqs "
                f"in {time.time() - t0:.2f}s",
                flush=True,
            )

    def _get_or_add_class(self, key):
        cid = self.class_key_to_id.get(key)
        if cid is None:
            cid = len(self.id_to_class_key)
            self.class_key_to_id[key] = cid
            self.id_to_class_key.append(key)
        return cid

    def canonical_id(self, bm, U, W_act, r):
        """Return class_id of closed state (bm, U, W_act, r).
        W_act must ALREADY include D(U, bm) and be a subset of A(bm).
        """
        if bm == 0:
            nf = W_act.bit_count() + r
            if nf == 0 and U == 0:
                return -1
            if nf == self.N:
                return self._full_id
            return self._get_or_add_class(("WZ", nf, U.bit_count()))

        if W_act.bit_count() + r == self.N:
            return self._full_id

        state = (bm, U, W_act, r)
        cid = self._canon_cache.get(state)
        if cid is not None:
            return cid

        # Find lexicographically minimal image under all partial maps from bm
        best = None
        for dst_bm, u_bits, f_bits in self._compiled_maps[bm]:
            u2 = 0
            uu = U
            while uu:
                lsb = uu & -uu
                u2 |= u_bits[lsb.bit_length() - 1]
                uu ^= lsb
            w2 = 0
            ww = W_act
            while ww:
                lsb = ww & -ww
                w2 |= f_bits[lsb.bit_length() - 1]
                ww ^= lsb
            cand = (dst_bm, u2, w2, r)
            if best is None or cand < best:
                best = cand
        cid = self._get_or_add_class(("B", best))
        self._canon_cache[state] = cid
        return cid

    def _close_and_id(self, bm, U, W_all_mask, r_extra=0):
        """Given arbitrary (bm, U, W_all_mask) where W_all_mask is a subset of [N],
        plus r_extra inactive files guaranteed disjoint from A(bm) and W_all_mask,
        compute closure and return class_id."""
        # Decode files from (U, bm)
        du = self.dec_user[bm]
        uu = U
        dec = 0
        while uu:
            lsb = uu & -uu
            dec |= du[lsb.bit_length() - 1]
            uu ^= lsb
        W_full = W_all_mask | dec
        am = self.Amask_of_B[bm]
        W_act = W_full & am
        r = (W_full & ~am).bit_count() + r_extra
        return self.canonical_id(bm, U, W_act, r)

    def _canonical_tuple_key(self, c_i, c_j, c_ij, c_s):
        """Canonicalize c_i + c_j - c_ij - c_s >= 0 into a hashable key of
        sorted (class_id, coeff) pairs, or None if tautological (0 >= 0)."""
        d = {}
        if c_i >= 0:
            d[c_i] = d.get(c_i, 0) + 1
        if c_j >= 0:
            d[c_j] = d.get(c_j, 0) + 1
        if c_ij >= 0:
            d[c_ij] = d.get(c_ij, 0) - 1
        if c_s >= 0:
            d[c_s] = d.get(c_s, 0) - 1
        items = tuple(sorted((k, v) for k, v in d.items() if v != 0))
        if not items:
            return None
        return items

    def _build_all(self):
        N, K, m = self.N, self.K, self.m_dem
        ineq_dict = {}  # canonical_key -> representative meta tuple for certificate export

        # Monotonicity H(V) - H(V \ {v}) >= 0 (only when full_bm is in valid_bms)
        full_bm = (1 << m) - 1
        full_U = (1 << K) - 1
        full_W = (1 << N) - 1
        if self.max_B == m:
            for w in range(N):
                c_rest = self._close_and_id(full_bm, full_U, full_W ^ (1 << w))
                key = self._canonical_tuple_key(self._full_id, -1, c_rest, -1)
                if key and key not in ineq_dict:
                    ineq_dict[key] = ("H", ("W", w), (full_bm, full_U, full_W ^ (1 << w)))
            for k in range(K):
                c_rest = self._close_and_id(full_bm, full_U ^ (1 << k), full_W)
                key = self._canonical_tuple_key(self._full_id, -1, c_rest, -1)
                if key and key not in ineq_dict:
                    ineq_dict[key] = ("H", ("Z", k), (full_bm, full_U ^ (1 << k), full_W))
            for j in range(m):
                c_rest = self._close_and_id(full_bm ^ (1 << j), full_U, full_W)
                key = self._canonical_tuple_key(self._full_id, -1, c_rest, -1)
                if key and key not in ineq_dict:
                    ineq_dict[key] = ("H", ("X", j), (full_bm ^ (1 << j), full_U, full_W))
        else:
            # Also include H(V) - H(S) >= 0 implicitly via monotonicity on maximal valid_bms
            for bm in self.valid_bms:
                if bm.bit_count() == self.max_B:
                    for w in range(N):
                        c_rest = self._close_and_id(bm, full_U, full_W ^ (1 << w))
                        key = self._canonical_tuple_key(self._full_id, -1, c_rest, -1)
                        if key and key not in ineq_dict:
                            ineq_dict[key] = ("Hsub", None, (bm, full_U, full_W ^ (1 << w)))

        # Now iterate over all closed states S = (bm, U, W_act, r)
        # Wait: for bm == 0, U can be canonicalized? CAREFUL!
        # If bm == 0, we may add i = X_d1, j = X_d2, which break user symmetry!
        # Wait: for bm == 0, two U of the same size are equivalent ONLY if we don't care which users they are,
        # which is FALSE when adding X_d1, X_d2! So we MUST iterate over ALL U in [0, 2^K),
        # and for a given (bm, U), we iterate over subsets W_act of A(bm) \ D(U, bm), and r in 0..N-|A(bm)|.
        # WAIT: When bm == 0 and we add X_d1, X_d2, DOES the identity of the r files in S matter?!
        # YES!! If S contains some files W_S and we add i = X_d1, then W_S might overlap A({d1})!
        # WHOA!! GOOD CATCH!! Let's check that carefully!!
        # Suppose S = {W_1} (bm = 0, U = 0, r = 1) and i = X_d1, j = Z_1!
        # - If W_1 is the file requested by Z_1 in d1, then cl(S u {X_d1, Z_1}) = {W_1, X_d1, Z_1} (W_1 was ALREADY in S)!
        # - If W_1 is NOT requested by Z_1 in d1, then cl(S u {X_d1, Z_1}) = {W_1, W_{d1(1)}, X_d1, Z_1} (2 files)!
        # THANK GOODNESS I CAUGHT THAT BEFORE RUNNING!!
        #
        # Let's analyze EXACTLY when inactive files outside A(bm) can differ when adding i and j!
        # When we form I(i; j | S):
        # The union S u {i, j} has broadcast set bm_ij = bm | bm(i) | bm(j)!
        # Only files in A(bm_ij) can be distinguished!
        # Files OUTSIDE A(bm_ij) are genuinely inactive throughout ALL FOUR terms S, S u {i}, S u {j}, S u {i,j}!
        #
        # SO INSTEAD OF ITERATING OVER S FIRST AND THEN (i, j):
        # ITERATE OVER THE TARGET BROADCAST SET bm_tot = bm | bm(i) | bm(j) FIRST!!
        # Look how clean and 100% EXACT that is:
        # For a fixed pair of additions (i, j) with broadcast-additions B_add subset [m] (|B_add| <= 2)
        # and base broadcast set bm (disjoint from B_add), let bm_tot = bm | B_add!
        # Let A_tot = A(bm_tot), and F_tot = [N] \ A_tot (files NOT appearing in ANY demand of bm_tot).
        # Then ALL files in F_tot are 100% indistinguishable in ALL FOUR terms of I(i; j | S)!!
        #
        # Even better: we ONLY need to iterate over S's intersection with A_tot (modulo decoded files D(U, bm)),
        # and an integer r_tot in {0, ..., |F_tot|} counting how many files of F_tot are in S!
        #
        # LET'S DOUBLE CHECK THIS!
        # Is that 100% EXACT (zero missed elemental inequalities)?
        # PROOF: Take ANY elemental inequality I(i; j | S) on the full 2^n boolean lattice.
        # Let bm = broadcasts in S, bm_tot = broadcasts in S u {i, j}.
        # Replace S by cl(S) (does not change any of the 4 entropies).
        # Partition the files in cl(S) into:
        #   - W_in = cl(S) cap A(bm_tot) (must contain D(U, bm), since cl(S) is closed under bm),
        #   - W_out = cl(S) cap F_tot, of size r_tot = |W_out|.
        # Because no file in F_tot appears in ANY demand of bm_tot, any permutation of F_tot fixing A(bm_tot)
        # pointwise stabilizes EVERY demand in bm_tot, so all subsets W_out of F_tot of size r_tot give
        # identical class IDs for all four terms (S, S u {i}, S u {j}, S u {i,j})!
        # Similarly, if i (resp. j) is a file in F_tot, ALL files in F_tot \ W_out are interchangeable!
        # So taking the first r_tot elements of F_tot as W_out, the (r_tot)-th as i (if i in F_tot),
        # and the (r_tot+1)-th as j (if j in F_tot) covers EVERY POSSIBLE elemental inequality up to
        # exact symmetry!!

        # Even better: we can ALSO mod out bm_tot by orbits of subsets of D!
        # Wait: if two broadcast subsets bm_tot and bm_tot' are equivalent under some g in S_N x S_K
        # (i.e. maps_of_B[bm_tot] contains a map to bm_tot'), then EVERY elemental inequality whose
        # total broadcast set is bm_tot' is mapped by g^{-1} to an elemental inequality whose total
        # broadcast set is bm_tot!
        # PROOF: g maps bm_tot onto bm_tot' bijectively, so g maps every subset of bm_tot inside bm_tot'
        # and hence inside D! Thus g(S), g(S u {i}), g(S u {j}), g(S u {i,j}) ALL lie inside V, so the
        # entire inequality I(i; j | S) has the EXACT SAME reduced row as I(g(i); g(j) | g(S))!

        # Find orbit representatives of broadcast subsets bm_tot in valid_bms
        bm_reps = [0]
        seen_bm = {0}
        for bm in self.valid_bms:
            if bm in seen_bm:
                continue
            bm_reps.append(bm)
            for dst_bm, _, _ in self._compiled_maps[bm]:
                seen_bm.add(dst_bm)

        if self.verbose:
            print(f"  Broadcast subset orbits: {len(bm_reps)} / {1 << m}", flush=True)

        # For each orbit rep bm_tot, enumerate all (bm, i_spec, j_spec) with bm | bm(i) | bm(j) == bm_tot
        # Where bm subset bm_tot and |bm_tot \ bm| <= 2.
        for bm_tot in bm_reps:
            A_tot = self.A_of_B[bm_tot] if bm_tot > 0 else []
            Amask_tot = self.Amask_of_B[bm_tot]
            F_tot = self.free_of_B[bm_tot]
            nF = len(F_tot)

            # Subsets bm of bm_tot with popcount(bm_tot ^ bm) <= 2
            tot_list = [j for j in range(m) if (bm_tot >> j) & 1]
            sub_bms = [bm_tot]
            for j in tot_list:
                sub_bms.append(bm_tot ^ (1 << j))
            for j1, j2 in combinations(tot_list, 2):
                sub_bms.append(bm_tot ^ (1 << j1) ^ (1 << j2))

            # Stabilizer of bm_tot (maps bm_tot -> bm_tot, preserving bm_tot setwise)
            # We also track which demand-index permutation each map induces on tot_list
            # so we can filter to G_fix(bm, bm_tot) and quotient sub_bms by Stab(bm_tot)!
            if bm_tot > 0:
                stab_tot = []
                for dst_bm, sigma, pi_fwd in self.maps_of_B[bm_tot]:
                    if dst_bm != bm_tot:
                        continue
                    # Determine induced permutation on tot_list
                    d_perm = {}
                    for j in tot_list:
                        dj = self.D[j]
                        img_d = [None] * K
                        for k in range(K):
                            img_d[sigma[k]] = pi_fwd[dj[k]]
                        img_d = tuple(img_d)
                        for j2 in tot_list:
                            if self.D[j2] == img_d:
                                d_perm[j] = j2
                                break
                    u_bits = [1 << sigma[k] for k in range(K)]
                    f_bits = [0] * N
                    for sf, df in pi_fwd.items():
                        f_bits[sf] = 1 << df
                    stab_tot.append((d_perm, u_bits, f_bits))

                # Quotient sub_bms by stab_tot!
                sub_bm_reps = []
                seen_sub = set()
                for bm in sub_bms:
                    if bm in seen_sub:
                        continue
                    sub_bm_reps.append(bm)
                    for d_perm, _, _ in stab_tot:
                        bm2 = 0
                        for j in tot_list:
                            if (bm >> j) & 1:
                                bm2 |= (1 << d_perm[j])
                        seen_sub.add(bm2)
                sub_bms = sub_bm_reps

            # For bm_tot == 0, S has no broadcasts and i,j are in Z or F_tot.
            # Every (|U|, r_tot) suffices! Handle bm_tot == 0 directly.
            if bm_tot == 0:
                for u_cnt in range(K + 1):
                    U = (1 << u_cnt) - 1
                    for r in range(N + 1):
                        if r == N:
                            continue
                        W_mask = (1 << r) - 1
                        c_s = self.canonical_id(0, U, 0, r)
                        # (1) two caches
                        if u_cnt + 2 <= K:
                            c_i = self.canonical_id(0, U | (1 << u_cnt), 0, r)
                            c_ij = self.canonical_id(0, U | (1 << u_cnt) | (1 << (u_cnt + 1)), 0, r)
                            key = self._canonical_tuple_key(c_i, c_i, c_ij, c_s)
                            if key and key not in ineq_dict:
                                ineq_dict[key] = ("I", ("Z", u_cnt), ("Z", u_cnt + 1), (0, U, W_mask))
                        # (2) two files
                        if r + 2 <= N:
                            c_i = self.canonical_id(0, U, 0, r + 1)
                            c_ij = self.canonical_id(0, U, 0, r + 2)
                            key = self._canonical_tuple_key(c_i, c_i, c_ij, c_s)
                            if key and key not in ineq_dict:
                                ineq_dict[key] = ("I", ("W", r), ("W", r + 1), (0, U, W_mask))
                        # (3) one cache, one file
                        if u_cnt + 1 <= K and r + 1 <= N:
                            c_i = self.canonical_id(0, U | (1 << u_cnt), 0, r)
                            c_j = self.canonical_id(0, U, 0, r + 1)
                            c_ij = self.canonical_id(0, U | (1 << u_cnt), 0, r + 1)
                            key = self._canonical_tuple_key(c_i, c_j, c_ij, c_s)
                            if key and key not in ineq_dict:
                                ineq_dict[key] = ("I", ("Z", u_cnt), ("W", r), (0, U, W_mask))
                continue

            # Now bm_tot > 0.
            for bm in sub_bms:
                diff_b = [j for j in range(m) if ((bm_tot ^ bm) >> j) & 1]
                ndiff = len(diff_b)
                du_bm = self.dec_user[bm]

                # Subgroup G_fix of stab_tot that preserves bm setwise
                g_fix = []
                for d_perm, u_bits, f_bits in stab_tot:
                    bm2 = 0
                    for j in tot_list:
                        if (bm >> j) & 1:
                            bm2 |= (1 << d_perm[j])
                    if bm2 == bm:
                        g_fix.append((u_bits, f_bits))

                # First quotient U by g_fix (keep one U per g_fix orbit, plus its U-stabilizer)
                seen_U = set()
                U_orbits = []
                for U in range(1 << K):
                    if U in seen_U:
                        continue
                    u_stab = []
                    for u_bits, f_bits in g_fix:
                        u2 = 0
                        uu = U
                        while uu:
                            lsb = uu & -uu
                            u2 |= u_bits[lsb.bit_length() - 1]
                            uu ^= lsb
                        seen_U.add(u2)
                        if u2 == U:
                            u_stab.append(f_bits)
                    U_orbits.append((U, u_stab))

                for U, u_stab in U_orbits:
                    # Decoded files under (U, bm)
                    dec = 0
                    uu = U
                    while uu:
                        lsb = uu & -uu
                        dec |= du_bm[lsb.bit_length() - 1]
                        uu ^= lsb
                    # Undecoded files in A_tot
                    free_A = [f for f in A_tot if not ((dec >> f) & 1)]
                    nA_free = len(free_A)

                    # Quotient W_in subsets by u_stab (when |u_stab| > 1 and nA_free >= 4)
                    use_w_quot = (len(u_stab) > 1 and nA_free >= 4)
                    seen_W = set() if use_w_quot else None

                    # Iterate over all subsets of free_A
                    for sub_a in range(1 << nA_free):
                        W_in = dec
                        sa = sub_a
                        while sa:
                            lsb = sa & -sa
                            W_in |= (1 << free_A[lsb.bit_length() - 1])
                            sa ^= lsb
                        if use_w_quot:
                            if W_in in seen_W:
                                continue
                            for f_bits in u_stab:
                                w2 = 0
                                ww = W_in
                                while ww:
                                    lsb = ww & -ww
                                    w2 |= f_bits[lsb.bit_length() - 1]
                                    ww ^= lsb
                                seen_W.add(w2)
                        # Remaining active files outside W_in
                        rem_A = [free_A[idx] for idx in range(nA_free) if not ((sub_a >> idx) & 1)]
                        rem_U = [k for k in range(K) if not ((U >> k) & 1)]

                        # Now iterate over r in 0..nF
                        for r in range(nF + 1):
                            if W_in.bit_count() + r == N:
                                continue  # S is already full
                            c_s = self._close_and_id(bm, U, W_in, r)

                            # Helper to build concrete W_mask for meta (using first r elements of F_tot)
                            def make_W_meta(r_cnt):
                                wm = W_in
                                for idx in range(r_cnt):
                                    wm |= (1 << F_tot[idx])
                                return wm

                            if ndiff == 2:
                                # i = X_{diff_b[0]}, j = X_{diff_b[1]}
                                j0, j1 = diff_b[0], diff_b[1]
                                c_i = self._close_and_id(bm | (1 << j0), U, W_in, r)
                                c_j = self._close_and_id(bm | (1 << j1), U, W_in, r)
                                c_ij = self._close_and_id(bm_tot, U, W_in, r)
                                key = self._canonical_tuple_key(c_i, c_j, c_ij, c_s)
                                if key and key not in ineq_dict:
                                    ineq_dict[key] = ("I", ("X", j0), ("X", j1), (bm, U, make_W_meta(r)))

                            elif ndiff == 1:
                                # i = X_{diff_b[0]}, j in rem_U, rem_A, or F_tot[r] (if r < nF)
                                j0 = diff_b[0]
                                c_i = self._close_and_id(bm_tot, U, W_in, r)
                                # j in rem_U
                                for k in rem_U:
                                    c_j = self._close_and_id(bm, U | (1 << k), W_in, r)
                                    c_ij = self._close_and_id(bm_tot, U | (1 << k), W_in, r)
                                    key = self._canonical_tuple_key(c_i, c_j, c_ij, c_s)
                                    if key and key not in ineq_dict:
                                        ineq_dict[key] = ("I", ("X", j0), ("Z", k), (bm, U, make_W_meta(r)))
                                # j in rem_A
                                for f in rem_A:
                                    c_j = self._close_and_id(bm, U, W_in | (1 << f), r)
                                    c_ij = self._close_and_id(bm_tot, U, W_in | (1 << f), r)
                                    key = self._canonical_tuple_key(c_i, c_j, c_ij, c_s)
                                    if key and key not in ineq_dict:
                                        ineq_dict[key] = ("I", ("X", j0), ("W", f), (bm, U, make_W_meta(r)))
                                # j = free file outside A_tot
                                if r < nF:
                                    c_j = self._close_and_id(bm, U, W_in, r + 1)
                                    c_ij = self._close_and_id(bm_tot, U, W_in, r + 1)
                                    key = self._canonical_tuple_key(c_i, c_j, c_ij, c_s)
                                    if key and key not in ineq_dict:
                                        ineq_dict[key] = ("I", ("X", j0), ("W", F_tot[r]), (bm, U, make_W_meta(r)))

                            else:
                                # ndiff == 0: bm == bm_tot, both i, j are non-broadcasts
                                # Precompute single-item closures for rem_U, rem_A, and F_tot
                                c_U = [self._close_and_id(bm, U | (1 << k), W_in, r) for k in rem_U]
                                c_A = [self._close_and_id(bm, U, W_in | (1 << f), r) for f in rem_A]
                                c_F1 = self._close_and_id(bm, U, W_in, r + 1) if r < nF else -2
                                # (Z, Z)
                                for a_idx in range(len(rem_U)):
                                    k1 = rem_U[a_idx]
                                    c1 = c_U[a_idx]
                                    for b_idx in range(a_idx + 1, len(rem_U)):
                                        k2 = rem_U[b_idx]
                                        c2 = c_U[b_idx]
                                        c12 = self._close_and_id(bm, U | (1 << k1) | (1 << k2), W_in, r)
                                        key = self._canonical_tuple_key(c1, c2, c12, c_s)
                                        if key and key not in ineq_dict:
                                            ineq_dict[key] = ("I", ("Z", k1), ("Z", k2), (bm, U, make_W_meta(r)))
                                # (Z, W_act)
                                for a_idx, k1 in enumerate(rem_U):
                                    c1 = c_U[a_idx]
                                    for b_idx, f2 in enumerate(rem_A):
                                        c2 = c_A[b_idx]
                                        c12 = self._close_and_id(bm, U | (1 << k1), W_in | (1 << f2), r)
                                        key = self._canonical_tuple_key(c1, c2, c12, c_s)
                                        if key and key not in ineq_dict:
                                            ineq_dict[key] = ("I", ("Z", k1), ("W", f2), (bm, U, make_W_meta(r)))
                                # (Z, F)
                                if r < nF:
                                    for a_idx, k1 in enumerate(rem_U):
                                        c1 = c_U[a_idx]
                                        c12 = self._close_and_id(bm, U | (1 << k1), W_in, r + 1)
                                        key = self._canonical_tuple_key(c1, c_F1, c12, c_s)
                                        if key and key not in ineq_dict:
                                            ineq_dict[key] = ("I", ("Z", k1), ("W", F_tot[r]), (bm, U, make_W_meta(r)))
                                # (W_act, W_act)
                                for a_idx in range(len(rem_A)):
                                    f1 = rem_A[a_idx]
                                    c1 = c_A[a_idx]
                                    for b_idx in range(a_idx + 1, len(rem_A)):
                                        f2 = rem_A[b_idx]
                                        c2 = c_A[b_idx]
                                        c12 = self._close_and_id(bm, U, W_in | (1 << f1) | (1 << f2), r)
                                        key = self._canonical_tuple_key(c1, c2, c12, c_s)
                                        if key and key not in ineq_dict:
                                            ineq_dict[key] = ("I", ("W", f1), ("W", f2), (bm, U, make_W_meta(r)))
                                # (W_act, F)
                                if r < nF:
                                    for a_idx, f1 in enumerate(rem_A):
                                        c1 = c_A[a_idx]
                                        c12 = self._close_and_id(bm, U, W_in | (1 << f1), r + 1)
                                        key = self._canonical_tuple_key(c1, c_F1, c12, c_s)
                                        if key and key not in ineq_dict:
                                            ineq_dict[key] = ("I", ("W", f1), ("W", F_tot[r]), (bm, U, make_W_meta(r)))
                                # (F, F)
                                if r + 1 < nF:
                                    c12 = self._close_and_id(bm, U, W_in, r + 2)
                                    key = self._canonical_tuple_key(c_F1, c_F1, c12, c_s)
                                    if key and key not in ineq_dict:
                                        ineq_dict[key] = ("I", ("W", F_tot[r]), ("W", F_tot[r + 1]), (bm, U, make_W_meta(r)))

        self.num_classes = len(self.id_to_class_key)
        self.ineq_keys = list(ineq_dict.keys())
        self.ineq_meta = [ineq_dict[k] for k in self.ineq_keys]
        self.ineq_ids = self.ineq_keys  # alias

    def solve(self, M, method="highs-ipm", options=None):
        m = self.num_classes
        nv = m + 1
        Rv = m
        rows, cols, vals = [], [], []
        for r_idx, key in enumerate(self.ineq_keys):
            for cid, coef in key:
                rows.append(r_idx)
                cols.append(cid)
                vals.append(-float(coef))
        nI = len(self.ineq_keys)
        A1 = sp.coo_matrix((vals, (rows, cols)), shape=(nI, nv)).tocsr()

        # Cache constraint: H(Z_0) <= M (all Z_k share class ("WZ", 0, 1))
        c_Z = self.canonical_id(0, 1, 0, 0)
        # Rate constraints: H(X_d) <= R for each demand d
        c_Xs = sorted({self.canonical_id(1 << j, 0, 0, 0) for j in range(self.m_dem)})

        extra_r, extra_c, extra_v, extra_b = [], [], [], []
        # cache row
        extra_r.append(0); extra_c.append(c_Z); extra_v.append(1.0); extra_b.append(float(M))
        ub_labels = [("elem", i) for i in range(nI)] + [("cache", 0)]
        for idx, cx in enumerate(c_Xs):
            extra_r.append(idx + 1); extra_c.append(cx); extra_v.append(1.0)
            extra_r.append(idx + 1); extra_c.append(Rv); extra_v.append(-1.0)
            extra_b.append(0.0)
            ub_labels.append(("rate_cls", cx))
        A2 = sp.coo_matrix((extra_v, (extra_r, extra_c)), shape=(1 + len(c_Xs), nv)).tocsr()
        A_ub = sp.vstack([A1, A2]).tocsr()
        b_ub = np.concatenate([np.zeros(nI), np.array(extra_b)])

        # File-entropy equalities: H(W_[f]) = f for f = 1..N
        eq_r, eq_c, eq_v, eq_b = [], [], [], []
        eq_labels = []
        for f in range(1, self.N + 1):
            cf = self.canonical_id(0, 0, 0, f)
            eq_r.append(f - 1); eq_c.append(cf); eq_v.append(1.0); eq_b.append(float(f))
            eq_labels.append((cf, f))
        A_eq = sp.coo_matrix((eq_v, (eq_r, eq_c)), shape=(self.N, nv)).tocsr()
        b_eq = np.array(eq_b)

        cvec = np.zeros(nv); cvec[Rv] = 1.0
        res = linprog(cvec, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq,
                      bounds=[(0, None)] * nv, method=method, options=options)
        self.A_ub, self.b_ub, self.A_eq, self.b_eq = A_ub, b_ub, A_eq, b_eq
        self.ub_labels, self.eq_labels = ub_labels, eq_labels
        return res.fun if res.status == 0 else None, res

    def _build_matrices(self, M):
        m = self.num_classes
        nv = m + 1
        Rv = m
        rows, cols, vals = [], [], []
        for r_idx, key in enumerate(self.ineq_keys):
            for cid, coef in key:
                rows.append(r_idx)
                cols.append(cid)
                vals.append(-float(coef))
        nI = len(self.ineq_keys)
        A1 = sp.coo_matrix((vals, (rows, cols)), shape=(nI, nv)).tocsr()

        c_Z = self.canonical_id(0, 1, 0, 0)
        c_Xs = sorted({self.canonical_id(1 << j, 0, 0, 0) for j in range(self.m_dem)})

        extra_r, extra_c, extra_v, extra_b = [], [], [], []
        extra_r.append(0); extra_c.append(c_Z); extra_v.append(1.0); extra_b.append(float(M))
        extra_labels = [("cache", 0)]
        for idx, cx in enumerate(c_Xs):
            extra_r.append(idx + 1); extra_c.append(cx); extra_v.append(1.0)
            extra_r.append(idx + 1); extra_c.append(Rv); extra_v.append(-1.0)
            extra_b.append(0.0)
            extra_labels.append(("rate_cls", cx))
        A2 = sp.coo_matrix((extra_v, (extra_r, extra_c)), shape=(1 + len(c_Xs), nv)).tocsr()
        b2 = np.array(extra_b)

        eq_r, eq_c, eq_v, eq_b = [], [], [], []
        eq_labels = []
        for f in range(1, self.N + 1):
            cf = self.canonical_id(0, 0, 0, f)
            eq_r.append(f - 1); eq_c.append(cf); eq_v.append(1.0); eq_b.append(float(f))
            eq_labels.append((cf, f))
        A_eq = sp.coo_matrix((eq_v, (eq_r, eq_c)), shape=(self.N, nv)).tocsr()
        b_eq = np.array(eq_b)
        return A1, A2, b2, A_eq, b_eq, extra_labels, eq_labels

    def solve_cutting_plane(self, M, init_rows=6000, batch=6000, max_active=28000,
                            tol=1e-7, max_iter=40, method="highs-ipm",
                            verbose=True, stop_at=None, use_upper_bound=True):
        """Delayed row-generation (cutting-plane) exact LP solver with slack-row
        pruning and optional valid entropy upper bound 0 <= h(S) <= N.
        """
        t0 = time.time()
        A1, A2, b2, A_eq, b_eq, extra_labels, eq_labels = self._build_matrices(M)
        nI, nv = A1.shape
        m = nv - 1
        cvec = np.zeros(nv); cvec[-1] = 1.0
        bounds = ([(0, float(self.N))] * m + [(0, None)]) if use_upper_bound else [(0, None)] * nv

        if nI <= init_rows:
            active_mask = np.ones(nI, dtype=bool)
        else:
            active_mask = np.zeros(nI, dtype=bool)
            # Seed with all 2- and 3-variable rows (monotonicity + boundary) plus stride
            row_nnz = np.diff(A1.indptr)
            small = np.flatnonzero(row_nnz <= 3)
            if len(small) <= init_rows // 2:
                active_mask[small] = True
            step = max(1, nI // init_rows)
            active_mask[::step] = True

        res = None
        for it in range(max_iter):
            active_idx = np.flatnonzero(active_mask)
            n_act = len(active_idx)
            A_ub = sp.vstack([A1[active_idx], A2]).tocsr()
            b_ub = np.concatenate([np.zeros(n_act), b2])
            ts = time.time()
            res = linprog(cvec, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq,
                          bounds=bounds, method=method)
            assert res.status == 0, res.message
            val = res.fun
            viol = A1 @ res.x
            max_v = float(viol.max()) if nI > 0 else 0.0
            n_viol = int((viol > tol).sum())
            if verbose:
                print(
                    f"  [cp it={it}] active={n_act}/{nI} val={val:.9f} "
                    f"max_viol={max_v:.2e} n_viol={n_viol} ({time.time()-ts:.1f}s)",
                    flush=True,
                )
            if stop_at is not None and val >= stop_at:
                break
            if max_v <= tol:
                break
            # Prune strictly inactive rows ONLY if val > 0 and active set is large
            if val > 1e-6 and n_act > max_active:
                marg = -res.ineqlin.marginals[:n_act]
                act_viol = viol[active_idx]
                drop = (marg < 1e-11) & (act_viol < -1e-4)
                if drop.any():
                    active_mask[active_idx[drop]] = False
            # Add top `batch` violated inequalities not yet active
            cand = np.flatnonzero((viol > tol) & (~active_mask))
            if len(cand) == 0:
                break
            if len(cand) > batch:
                sub_v = viol[cand]
                top_local = np.argpartition(sub_v, -batch)[-batch:]
                cand = cand[top_local]
            active_mask[cand] = True

        active_idx = np.flatnonzero(active_mask)
        self.active_idx = active_idx
        self.A_ub = sp.vstack([A1[active_idx], A2]).tocsr()
        self.b_ub = np.concatenate([np.zeros(len(active_idx)), b2])
        self.A_eq, self.b_eq = A_eq, b_eq
        self.ub_labels = [("elem", int(i)) for i in active_idx] + extra_labels
        self.eq_labels = eq_labels
        if verbose:
            print(f"  [cp done] total={time.time()-t0:.1f}s val={res.fun:.10f}", flush=True)
        return res.fun, res


if __name__ == "__main__":
    # Sanity cross-check against N=6, 8, 9 K=6 t=2
    for N, K, D_str, target in [
        (6, 6, ["112345", "111326"], 4 / 3),
        (8, 6, ["112345", "111678"], 4 / 3),
        (9, 6, ["112345", "111678", "116789"], 4 / 3),
    ]:
        D = [tuple(int(c) - 1 for c in s) for s in D_str]
        lp = FastCachingLP(N, K, D, verbose=True)
        val, res = lp.solve(2 * N / K)
        print(f"  => R* >= {val:.10f} (target {target:.10f}, diff {val - target:.2e})", flush=True)
