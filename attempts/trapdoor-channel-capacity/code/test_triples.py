"""Check the gap kernel against direct trapdoor coin histories and local inversion."""
from collections import Counter
from itertools import product
from verify_triples import kernel, S


def brute(i, j, n):
    hits = Counter()
    for coins in product((0, 1), repeat=n):
        ball = 0
        ones = []
        for t, swap in enumerate(coins):
            x = int(t in (0, i, i+j))
            if swap:
                ball, x = x, ball
            if x:
                ones.append(t)
        if not ball:
            a, b, c = ones
            hits[b-a, c-b] += 1
    return hits


def main():
    n, d = 12, 3
    # The last output arrives by i+j+u+v. Truncation cannot affect
    # the entries being compared, even if the first one is delayed.
    pairs = list(product(range(1, d+1), repeat=2))
    table = {p: brute(*p, n) for p in pairs}
    for u, v in pairs:
        a = kernel(lambda i, j: S*int((i, j) == (u, v)), d)
        for i, j in pairs:
            count = table[i, j][u, v]
            assert count == table[v, u][j, i]
            assert a[i][j] == count*(S >> n)
    print(f"{len(pairs)**2} kernel and reversal tests passed")

    def w(i, j):
        return (17*i+31*j+i*j) % 47 if max(i, j) <= 16 else 0

    q = kernel(lambda i, j: S*w(j, i), 34)

    def g(i, j):
        return 2*q[j][i]-q[j-1][i]

    def e(i, j):
        return 2*g(i, j)-g(i-1, j+1)

    # For this finite support E(i,1) is zero for i>32 by conservation of the sum of gaps.
    first = {33: 0}
    for i in range(32, 2, -1):
        first[i] = 2*g(i+1, 1)-first[i+1]
    for i in range(3, 17):
        for j in range(2, 17):
            assert 2*e(i, j)-e(i+1, j) == S*w(i, j)
        assert 2*(first[i]-g(i-1, 2))-(first[i+1]-g(i, 2)) == S*w(i, 1)
    print("224 local inverse tests passed")


if __name__ == "__main__":
    main()
