"""Outward interval certificate for the singleton, pair and triple potential."""
from functools import lru_cache
from itertools import combinations_with_replacement

from verify_pair_bound import I, S, g, interval, rat, slope


@lru_cache(maxsize=None)
def local_rows(n, pool, old, negative, positive):
    """Counts by Hamming weight for each local support and its two children."""
    words = range(1 << n)
    reference_words = [x for x in words if x & 7]
    bit_weights = [x.bit_count() for x in words]
    fibres = {
        (mark, x): sum(
            1 << ((x & ~mark) | y)
            for y in words
            if (y & ~mark) == 0 and (y or mark.bit_count() == 1)
        )
        for mark in set(old + negative + positive)
        for x in words
    }

    def counts(xs):
        out = [0] * (n + 1)
        for x in xs:
            out[bit_weights[x]] += 1
        return tuple(out)

    rows = set()
    for mask in range(1, 1 << len(reference_words)):
        whole = [x for i, x in enumerate(reference_words) if (mask >> i) & 1]
        support = sum(1 << x for x in whole)
        if any(((support >> (x | (1 << i))) & 1) == 0 for x in whole for i in range(n)):
            continue
        no = [x for x in whole if (x & pool) == 0]
        yes = [x for x in whole if x & pool]
        row = [counts(whole), counts(no)]
        effects = [[0] * (n + 1) for _ in range(6)]
        for xs, marks, sign in ((whole, old, -1), (no, negative, 1), (yes, positive, 1)):
            allowed = sum(1 << x for x in xs)
            for mark in marks:
                index = 2 * (mark.bit_count() - 1)
                for x in xs:
                    weight = bit_weights[x]
                    effects[index][weight] += sign
                    if fibres[mark, x] & ~allowed:
                        effects[index + 1][weight] -= sign
        row.extend(tuple(effect) for effect in effects)
        rows.add(tuple(row))
    return sorted(rows)


# Masks use items 0, 1 and 2 for the triple, and item 3 when present.
LOCAL_CASES = (
    (3, 1, (7,), (6,), ()),
    (3, 3, (7,), (), ()),
    (4, 9, (7, 8), (6,), ()),
    (4, 9, (7,), (6,), (9,)),
)


def local_checks(p, t, bonuses, tangents):
    q = 1 - p
    for (n, pool, old, negative, positive), tangent in zip(LOCAL_CASES, tangents):
        r = rat(tangent, 100000)
        k = pool.bit_count()
        weights = [
            (p**j if j else 1) * (q**(n-j) if j < n else 1) for j in range(n + 1)
        ]
        coefficients = (g(r) - slope(r) * r, slope(r) + k * t, *bonuses)
        # Combine polynomial coefficients before evaluating. This retains
        # the cancellations between the parent and the two children.
        rows = local_rows(n, pool, old, negative, positive)
        columns = {column for row in rows for column in zip(*row)}
        by_weight = {
            column: sum(value * count for value, count in zip(coefficients, column) if count)
            for column in columns
        }
        for row in rows:
            bound = sum(by_weight[column] * weight for column, weight in zip(zip(*row), weights))
            yield f"local support with pool {pool}, old marks {old}", bound


def discard_patterns(k):
    """Patterns (block size, intersection size) for the discard rule."""
    types = ((1, 1), (2, 1), (3, 1), (3, 2))
    for length in range(1, k + 1):
        for pattern in combinations_with_replacement(types, length):
            if sum(j for _, j in pattern) > k:
                continue
            if k == 2 and pattern in (
                ((1, 1),), ((1, 1), (1, 1)), ((3, 1),), ((3, 2),), ((1, 1), (3, 1))
            ):
                continue
            if k == 3 and all(s == 1 for s, _ in pattern):
                continue
            yield pattern


def checks(p, lower_range):
    q = 1 - p
    if lower_range:
        t, M, C, O = (rat(value, 100000) for value in (2975, 37259, 3637, 19573))
        N = rat(23685, 100000) + rat(65, 100) * (p - rat(2645, 10000))
        tangents = (50741, 31523, 41354, 41319)
    else:
        t, M, C, O = (rat(value, 100000) for value in (3036, 37108, 3667, 20895))
        N = rat(23698, 100000) + rat(65, 100) * (p - rat(265))
        tangents = (54100, 29151, 41240, 40900)
    c = (2 - q*q) / (1 + q)
    u = q / (1 + q)
    B = c - 1 + g(q) + t*q
    D = g(u) + t*u + (1-u)*B
    b = {1: B, 2: D, 3: C}
    m = {1: M, 2: N, 3: O}

    def budget(k, y):
        return g(y) + k*t*y

    yield "singleton positive", B
    yield "pair positive", D
    yield "pair penalty above base", N-D
    yield "strict entropy gap", B-t*q

    # Singletons and pairs, using the preceding attempt's rules.
    r = rat(57, 100)
    yield "one singleton's tangent slope", M-q*(slope(r)+t)
    yield "one singleton's tangent value", g(r)+slope(r)*(q-r)+t*q-B
    L = B-t-slope(u)
    yield "one pair endpoint, slope", L
    yield "one pair endpoint, partner forced", N-(q-u)*L-p*M
    yield "one pair endpoint, both forced", N+u*L-M
    A = q*q*(D-2*t-slope(q*q))
    yield "two singletons, prior pair", A+2*u*M
    yield "two singletons, prior forced item", A+M-N
    x = q*q*(N-D)/(N-D*q*q)
    yield "one marked singleton and one unmarked, left slope", -slope(x)-2*t
    yield "one marked singleton and one unmarked, right slope", slope(x)+2*t+N/(q*q)-D
    yield "one marked singleton and one unmarked, value", budget(2,x)-B

    # A three-item query with singleton marks only creates a triple.
    yield "new triple, slope", -slope(q**3)-3*t+C-O/q**3
    yield "new triple, value", budget(3,q**3)+(1-q**3)*C-3*B
    yield from local_checks(p, t, (B, M, D, N, C, O), tangents)

    for k in range(2, 5):
        for pattern in discard_patterns(k):
            total = sum(b[s] for s, _ in pattern)
            # Use whichever one of the cone and individual mark bounds suffices.
            candidates = []
            if (slope(q**k)+k*t).hi <= 0:
                candidates.append(budget(k,q**k)-total)
            for s, j in set(pattern):
                if s == 1:
                    continue
                q_outside = q**(k-j) if k > j else interval(1)
                a = (q**j-q**s)/(1-q**s)
                w0 = q_outside*a
                w1 = q_outside*(q**j-a)
                derivative = slope(w0)+k*t
                if derivative.hi <= 0:
                    excess = -derivative*w1-m[s]
                    lower = budget(k,w0)-total
                    if excess.hi > 0:
                        lower -= I(0, excess.hi)*b[s]/m[s]
                    candidates.append(lower)
            if pattern == ((3, 1), (3, 1)) and k == 2:
                a = (q-q**3)/(1-q**3)
                w0 = a*a
                weight = (q-a)*(1+a)/2
                derivative = slope(w0)+2*t
                if derivative.hi <= 0:
                    excess = -derivative*weight-O
                    lower = budget(2,w0)-2*C
                    if excess.hi > 0:
                        lower -= 2*I(0, excess.hi)*C/O
                    candidates.append(lower)
            bound = max(candidates, key=lambda candidate: candidate.lo, default=I(-S, -S))
            yield f"discard {k}, {pattern}", bound

    for k in range(5, 11):
        yield f"large discard slope {k}", -slope(q**k)-k*t
        for s in b:
            yield f"large discard {k}, mark size {s}", budget(k,q**k)-k*b[s]

    # At k=11 and above use monotonicity of k*Q**(k-1).
    Q = rat(7355, 10000)
    yield "large tail monotonicity", 1-12*Q/11
    for s in b:
        for size in m:
            penalty = m[size]/q if size == 3 else m[size]
            yield f"large tail, base {s}, penalty {size}", g(Q**11) - 11 * (b[s] * Q**11 + penalty * Q**10)


def certify(a, b, evaluator):
    stack = [(a.lo, b.hi)]
    count = 0
    while stack:
        lo, hi = stack.pop()
        for name, result in evaluator(I(lo, hi)):
            if result.lo <= 0:
                midpoint = (lo + hi) // 2
                if lo == midpoint:
                    raise ArithmeticError((name, lo, hi, result.lo, result.hi))
                stack.append((midpoint, hi))
                stack.append((lo, midpoint))
                break
        else:
            count += 1
    return count


if __name__ == "__main__":
    for n, pool, old, negative, positive in LOCAL_CASES:
        print(f"pool {pool}, old marks {old}: {len(local_rows(n, pool, old, negative, positive))} rows")
    count_low = certify(rat(2645, 10000), rat(266), lambda p: checks(p, lower_range=True))
    count_high = certify(rat(266), rat(280), lambda p: checks(p, lower_range=False))
    print("closed boxes covering [0.2645, 0.266] and [0.266, 0.28]:", count_low, count_high)
