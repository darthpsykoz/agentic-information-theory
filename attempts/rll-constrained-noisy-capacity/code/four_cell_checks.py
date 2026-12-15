"""Exact finite tests for the four-cell construction. Python 3, no packages."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product


def cycles(L, h, tagged):
    for b, c in product((0, 1), repeat=2):
        for noise in product(range(-h, h + 1), repeat=4):
            pos = [0]
            for i, v in enumerate(noise, 1):
                tag = 3 if i == 4 else int(i == 1 and b or i == 3 and c)
                pos.append(pos[-1] + L + 4*v + tagged*tag)
            yield [(0, 'A')] + ([(pos[1], 'B')] if b else []) + (
                [(pos[3], 'C')] if c else []) + [(pos[4], 'A')]


def memory(L, h):
    # Recover the next-gap law at every internal defect, grouped by its
    # exact preceding gap. Count occurrences at a renewal with equal weight.
    outgoing = defaultdict(Counter)
    arrivals = defaultdict(set)
    cases = 0
    for points in cycles(L, h, True):
        word = []
        for j, ((a, state), (b, dest)) in enumerate(zip(points, points[1:])):
            g = b-a
            assert g % 2 == 1
            word.extend(i % 2 for i in range(g))
            arrivals[g].add(dest)
            previous = a-points[j-1][0] if j else None
            outgoing[state, previous][g] += 1
        assert len(word) == points[-1][0]
        edges = list(zip(word, word[1:] + [0]))
        assert (1, 1) not in edges
        assert [i+1 for i, pair in enumerate(edges) if pair == (0, 0)] == [
            x for x, _ in points[1:]]
        cases += 1

    law = {}
    for (state, previous), counts in outgoing.items():
        pmf = {g: Fraction(n, sum(counts.values())) for g, n in counts.items()}
        assert law.setdefault(state, pmf) == pmf
    assert set(law) == set('ABC')
    m = 4*L + 16*h + 8
    prediction = {}
    for prev, possible in arrivals.items():
        assert len(possible) == 1
        state, = possible
        pmf = law[state]
        remaining = 1
        for age in range(max(pmf)):
            assert age+2 <= m  # last 00 is visible
            seen = prev if prev+age+2 <= m else None
            assert seen or state == 'A'
            hazard = pmf.get(age+1, 0) / remaining
            assert prediction.setdefault((age, seen), hazard) == hazard
            remaining -= pmf.get(age+1, 0)
        assert remaining == 0
    return cases, len(prediction)


def correlations(L, h, tagged):
    # Exact renewal recursion for expected parity in (0,k], first at A,
    # then under the length-biased law. No stationarity simulation.
    records = list(cycles(L, h, tagged))
    records = [tuple(i for i, _ in rec[1:]) for rec in records]
    n = len(records)
    total = sum(p[-1] for p in records)
    assert total == n*(4*L + 4*tagged)
    assert sum(map(len, records)) == 2*n
    total_delay = Counter()
    prefix = Counter()
    residual = Counter()
    internal = Counter()
    for p in records:
        T = p[-1]
        total_delay[T] += (-1)**len(p)
        signs = [(-1)**sum(x <= i for x in p) for i in range(T+1)]
        for a in range(T):
            prefix[a] += signs[a]
            residual[T-a] += signs[a]*signs[-1]
            for j in range(a, T):
                internal[j-a] += signs[a]*signs[j]
    fresh, stationary = [], []
    for k in range(24*L+1):
        fresh.append((Fraction(prefix[k]) + sum(
            c*fresh[k-j] for j, c in total_delay.items() if j <= k))/n)
        r = (Fraction(internal[k]) + sum(
            c*fresh[k-j] for j, c in residual.items() if j <= k))/total
        if k <= L-4*h:
            assert r == 1-Fraction(k, L+tagged)
        if not tagged:
            assert r == Fraction(sum(max(0, L+4*v-k) for v in range(-h, h+1)),
                                 (2*h+1)*L)
        stationary.append(r)
    return stationary


def converse():
    cases = 0
    for n in range(2, 13):
        for word in product((0, 1), repeat=n):
            if any(a*b for a, b in zip(word, word[1:]+word[:1])):
                continue
            z = [(-1)**i for i in word]
            defects = [i for i in range(n) if word[i-1] == word[i] == 0]
            r = [(-1)**k*sum(z[i]*z[(i+k) % n] for i in range(n))
                 for k in range(2*n+2)]
            signed = Counter()
            for i in defects:
                sign = 1
                for k in range(1, 2*n+1):
                    if (i+k) % n in defects:
                        signed[k] += sign
                        sign *= -1
            for k in range(1, 2*n+1):
                assert r[k-1]-2*r[k]+r[k+1] == 4*signed[k]
                cases += 1
    for v in product((-1, 1), repeat=5):
        for j in (0, 1):
            a, b, c, d = v[j:j+4]
            assert 8*(a == b == c == d) == 1+a*b+a*c+a*d+b*c+b*d+c*d+a*b*c*d
        assert v[0]*v[4] == (v[0]*v[1]*v[2]*v[3])*(v[1]*v[2]*v[3]*v[4])
    return cases


if __name__ == '__main__':
    counts = [memory(L, h) for L, h in ((32, 1), (64, 2), (96, 3))]
    print(sum(i for i, _ in counts), 'cycles,', sum(j for _, j in counts),
          'prediction contexts')
    ideal = correlations(32, 1, False)
    actual = correlations(32, 1, True)
    assert max(abs(x-y) for x, y in zip(ideal, actual)) < Fraction(1, 8)
    print(len(ideal), 'lags for each renewal law')
    print(converse(), 'second differences and 32 sign patterns')
