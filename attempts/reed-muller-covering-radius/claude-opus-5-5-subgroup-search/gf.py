# GF(2^11) with primitive polynomial x^11 + x^2 + 1.
# Gauss-period matrices for Boolean functions invariant under the
# multiplicative subgroup H of GF(2^11)^* of order d (d | 2047 = 23 * 89).
#
# For f constant on the cosets C_j = { g^(j + c k) : 0 <= k < d }, c = 2047/d,
# with signs s_j = (-1)^{f(C_j)} and s_0' = (-1)^{f(0)}, the Walsh transform
#   W(a) = sum_x (-1)^{f(x) + Tr(a x)}
# is constant on cosets as well:
#   W(a in C_i) = s_0' + sum_j s_j S[i][j],   W(0) = s_0' + d sum_j s_j,
#   S[i][j] = sum_{x in C_j} (-1)^{Tr(g^i x)}.
# nl(f) = 1024 - max_a |W(a)| / 2.
# Usage: python3 gf.py d   -> writes S_d<d>.txt (c x c integer matrix)
import sys
import numpy as np

N = 11
Q = 1 << N
POLY = (1 << 11) | (1 << 2) | 1
ORD = Q - 1

EXP = [0] * ORD
_x = 1
for _i in range(ORD):
    EXP[_i] = _x
    _x <<= 1
    if _x & Q:
        _x ^= POLY
assert len(set(EXP)) == ORD, "polynomial not primitive"
LOG = {v: i for i, v in enumerate(EXP)}


def mul(a, b):
    if a == 0 or b == 0:
        return 0
    return EXP[(LOG[a] + LOG[b]) % ORD]


def _tr(a):
    s, y = 0, a
    for _ in range(N):
        s ^= y
        y = mul(y, y)
    assert s in (0, 1)
    return s


TR = [_tr(a) for a in range(Q)]


def gauss_matrix(d):
    c = ORD // d
    S = np.zeros((c, c), dtype=np.int64)
    for i in range(c):
        a = EXP[i]
        for j in range(c):
            S[i, j] = sum(1 - 2 * TR[mul(a, EXP[(j + c * k) % ORD])] for k in range(d))
    return S


def truth_table(d, coset_bits, f0):
    """Full truth table (index = field element as 11-bit integer)."""
    c = ORD // d
    tt = [0] * Q
    tt[0] = f0
    for e in range(ORD):
        tt[EXP[e]] = coset_bits[e % c]
    return tt


def nl_direct(tt):
    """Nonlinearity by fast Walsh-Hadamard transform (independent check)."""
    w = np.array([1 - 2 * b for b in tt], dtype=np.int64)
    h = 1
    while h < len(w):
        w = w.reshape(-1, 2, h)
        w = np.stack([w[:, 0] + w[:, 1], w[:, 0] - w[:, 1]], axis=1).reshape(-1)
        h *= 2
    return (len(tt) - int(np.abs(w).max())) // 2


if __name__ == "__main__":
    d = int(sys.argv[1])
    S = gauss_matrix(d)
    c = S.shape[0]
    assert all(S[i].sum() == -1 for i in range(c))
    np.savetxt(f"S_d{d}.txt", S, fmt="%d")
    print("d", d, "cosets", c, "entries", sorted(set(S.flatten().tolist())))
