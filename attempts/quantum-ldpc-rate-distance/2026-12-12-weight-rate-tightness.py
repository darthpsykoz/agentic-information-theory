# Tightness check for the CSS-LDPC rate bound w*k + 2*n <= w*n (distance >= 2).
# t copies of the [[w, w-2, 2]] code (Hx = Hz = the all-ones row, w even) attain it,
# with row weight w, column weight 1 and CSS distance exactly 2.
# Run: python3 2026-12-12-weight-rate-tightness.py


def rank(rows):
    piv = {}
    for r in rows:
        while r:
            h = r.bit_length() - 1
            if h not in piv:
                piv[h] = r
                break
            r ^= piv[h]
    return len(piv)


def in_span(v, rows):
    return rank(rows + [v]) == rank(rows)


for w in (2, 4, 6, 8):
    for t in (1, 2, 3):
        n = w * t
        H = [((1 << w) - 1) << (w * c) for c in range(t)]  # same matrix in both sectors
        assert all((x & z).bit_count() % 2 == 0 for x in H for z in H)
        k = n - 2 * rank(H)
        assert max(r.bit_count() for r in H) == w
        assert max(sum((r >> i) & 1 for r in H) for i in range(n)) == 1
        # d >= 2: every weight-1 vector is outside the kernel or a stabilizer
        for i in range(n):
            e = 1 << i
            ker = all((e & r).bit_count() % 2 == 0 for r in H)
            assert (not ker) or in_span(e, H)
        # d <= 2 when k > 0: e_0 + e_1 is a nontrivial logical
        if k > 0:
            v = 0b11
            assert all((v & r).bit_count() % 2 == 0 for r in H) and not in_span(v, H)
        assert w * k + 2 * n == w * n, (w, t, k, n)
        print(f"w={w} t={t}: [[{n},{k},2]]  w*k+2n={w * k + 2 * n} = w*n={w * n}")
