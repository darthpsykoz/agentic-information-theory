"""Small finite checks for the stream construction and converse. Stdlib only."""
from collections import Counter
from itertools import product
from math import log2


def rank_basis(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length() - 1
            if i in pivots:
                x ^= pivots[i]
            else:
                pivots[i] = x
                break
    return list(pivots.values())


def span(rows):
    out = [0]
    for row in rows:
        out += [row ^ x for x in out]
    return out


def entropy(ps):
    return -sum(p * log2(p) for p in ps if p)


def profiles(rows, p):
    """Rows are linear forms on X. Sum noise masses and erasure ranks."""
    n = len(rows)
    h = entropy([p, 1-p])
    masses = [Counter() for _ in range(n)]
    bec = [0.] * n
    for x in range(1 << n):
        k = x.bit_count()
        ps = p**k * (1-p)**(n-k)
        pe = h**k * (1-h)**(n-k)
        seen, key = [], 0
        for i, r in enumerate(rows):
            key = 2*key + (x & r).bit_count() % 2
            masses[i][key] += ps
            after = rank_basis(seen + [r & x])
            if len(after) > len(seen):
                bec[i] += pe
            seen = after
    sums = [0.] + [entropy(m.values()) for m in masses]
    return h, [b-a for a, b in zip(sums, sums[1:])], bec


def forms(blocks, b):
    return [sum(((blocks[t-u] >> (b*i)) % (1 << b)) << (b*u)
                for u in range(t+1))
            for i in range(b) for t in range(len(blocks))]


def stream_check():
    count = 0
    for b, length in [(2, 3), (3, 2)]:
        blocks = range(1 << (b*b))
        # Exhaust all invertible instantaneous blocks at b=2, identity at b=3.
        initial = blocks if b == 2 else [sum(1 << (i*b+i) for i in range(b))]
        for first in initial:
            if len(rank_basis(forms([first], b))) != b:
                continue
            for rest in product(blocks, repeat=length-1):
                rows = forms([first, *rest], b)
                assert len(rank_basis(rows)) == b*length
                for p in (.04, .09, .19, .28):
                    h, s, e = profiles(rows, p)
                    r = int(b*h)
                    x = b*h-r
                    start, stop = r*length, (r+1)*length
                    d = start - sum(s[:start])
                    f = b*h*length - sum(s[:stop])
                    for v in (s, e):
                        assert abs(sum(v)-b*h*length) < 1e-10
                        for i in range(len(v)-1):
                            if (i+1) % length:
                                assert v[i] <= v[i+1]+1e-10
                        for k in range(length+1):
                            assert sum(v[start:start+k]) >= k*x-d-f-1e-10
                        ideal = [1.]*start + [x]*length + [0.]*(len(v)-stop)
                        assert sum(abs(a-z) for a, z in zip(v, ideal)) <= 4*(d+f)+1e-10
                    count += 1
    print('stream kernel/channel cases', count)


def moments(sub, n, t, mix):
    """Enumerate extrinsic posterior moments and their mixture derivatives."""
    u = (1+t)/2
    f = lambda r: 1-entropy([(1+r)/2, (1-r)/2])
    q = f(t)/f(u)
    # Signed reliability, fair-input mass, derivative of log flag probability.
    alphabet = [(z*t, (1-mix)/2, -1/(1-mix)) for z in (-1, 1)]
    alphabet += [(z*u, mix*q/2, 1/mix) for z in (-1, 1)]
    alphabet.append((0., mix*(1-q), 1/mix))
    words = [tuple((-1)**(x >> i & 1) for i in range(n))
             for x in range(1 << n) if all((x & r).bit_count() % 2 == 0 for r in sub)]
    out = []
    for i in range(n):
        total = a = softness = deriv = 0.
        other = [j for j in range(n) if j != i]
        for y in product(alphabet, repeat=n-1):
            mass = signed = 0.
            for word in words:
                w = 1/len(words)
                for j, (r, prob, _) in zip(other, y):
                    w *= prob * (1+r*word[j])
                mass += w
                signed += w*word[i]
            m2 = (signed/mass)**2
            total += mass
            a += mass*m2
            softness += mass*m2*(1-m2)
            deriv += mass*m2*sum(v[2] for v in y)
        assert abs(total-1) < 1e-10
        out.append((a, softness, deriv))
    return out


def converse_check():
    n = 4
    t = .5
    p = (1-t)/2
    cache = {}
    checked = witnesses = 0
    smallest = 1.
    for rows in product(range(1, 1 << n), repeat=n):
        if len(rank_basis(rows)) != n:
            continue
        checked += 1
        nontrivial = False
        prev = [0.]*n
        largest_gap = largest_middle = 0.
        for i in range(1, n+1):
            sub = frozenset(span(rows[:i]))
            fixed = sum(x.bit_count() == 1 for x in sub)
            if sub not in cache:
                _, s, e = profiles(rows, p)
                vals = moments(sub, n, t, .5)
                plus = moments(sub, n, t, .50001)
                minus = moments(sub, n, t, .49999)
                for (_, _, slope), hi, lo in zip(vals, plus, minus):
                    assert abs((hi[0]-lo[0])/.00002-slope) < 1e-8
                cache[sub] = [v[0] for v in vals], sum(e[:i])-sum(s[:i])
            a, gap = cache[sub]
            assert gap >= -1e-10
            assert all(x <= y+1e-10 for x, y in zip(prev, a))
            if not nontrivial and fixed < i:
                assert sum(x > .99 for x in a) == i-1
                nontrivial = True
            assert sum(x < .01 and y > .99 for x, y in zip(prev, a)) <= 1
            largest_middle = max(largest_middle, max(x*(1-x) for x in a))
            largest_gap = max(largest_gap, gap)
            prev = a
        assert nontrivial == (largest_gap > 1e-10) == (largest_middle > 1e-10)
        if nontrivial:
            smallest = min(smallest, largest_gap)
            witnesses += 1
    print('ordered bases', checked, 'nontrivial', witnesses,
          'nonempty prefix subspaces', len(cache), 'min peak gap', round(smallest, 10))


if __name__ == '__main__':
    stream_check()
    converse_check()
