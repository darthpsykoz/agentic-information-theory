"""Check of the explicit eps=0 code in Claim 1 of attempts/.../2026-12-12-gemini.md (5-block index coding
instance, 2 copies, 5 binary transmissions) and of a replacement code found by random search.
Per copy c in {0,1}, symbol order: 0:A0, 1:A12, 2:A13, 3:A2, 4:A3 (index 5c+i).
Rx0 wants A0 knows A12,A13,A2,A3; Rx1 wants A12,A13 knows A0,A2,A3; Rx2 wants A2 knows A12,A3;
Rx3 wants A3 knows A13,A2."""
import numpy as np
want = {'Rx0': [0], 'Rx1': [1, 2], 'Rx2': [3], 'Rx3': [4]}
know = {'Rx0': [1, 2, 3, 4], 'Rx1': [0, 3, 4], 'Rx2': [1, 4], 'Rx3': [2, 3]}


def rank2(M):
    M = M.copy() % 2; r = 0
    for c in range(M.shape[1]):
        p = [i for i in range(r, M.shape[0]) if M[i, c]]
        if not p: continue
        M[[r, p[0]]] = M[[p[0], r]]
        for i in range(M.shape[0]):
            if i != r and M[i, c]: M[i] ^= M[r]
        r += 1
        if r == M.shape[0]: break
    return r


def decodable(T):
    I = np.eye(10, dtype=np.uint8)
    for rx in want:
        base = np.array(list(T) + [I[k + 5 * c] for c in (0, 1) for k in know[rx]], dtype=np.uint8)
        rb = rank2(base)
        for c in (0, 1):
            for w in want[rx]:
                if rank2(np.vstack([base, I[w + 5 * c]])) != rb:
                    return False, (rx, 'copy', c, 'symbol', w)
    return True, None


def vec(*idx):
    v = np.zeros(10, dtype=np.uint8)
    for i in idx: v[i] ^= 1
    return v


a = lambda k: k; b = lambda k: k + 5
gemini = [vec(a(0), a(1), a(2)), vec(a(3), a(2)), vec(b(0), b(1), b(2)), vec(b(4), b(1)), vec(a(3), b(4))]
print('gemini code decodable?', decodable(gemini), '(note: b(3)=copy-2 A2 appears in no transmission)')
found = np.array([[1, 0, 1, 1, 0, 1, 0, 0, 1, 0],
                  [0, 0, 1, 0, 0, 1, 1, 1, 0, 0],
                  [1, 0, 1, 0, 0, 0, 1, 0, 0, 1],
                  [0, 1, 0, 0, 1, 1, 0, 0, 0, 1],
                  [0, 0, 0, 0, 1, 0, 0, 0, 1, 1]], dtype=np.uint8)
print('replacement F2 code (rows = transmissions) decodable?', decodable(found))
