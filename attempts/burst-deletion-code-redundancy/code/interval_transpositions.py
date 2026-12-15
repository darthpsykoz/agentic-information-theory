"""Exhaustive checks for the exact-b construction. Run with Python 3, no packages."""
from itertools import product


def statistics(word):
    # Virtual prefix 1,0 followed by word and a fixed tail. Positions start at 1.
    prev, last = 1, 0
    runs = turns = value = 0
    for pos, letter in enumerate(word + (0, 1, 2), 1):
        if letter != last:
            runs += 1
            turn = int(letter != prev)
            turns += turn
            value += 2 * pos + runs * turn
            prev, last = last, letter
    return turns % 3, value


def syndrome(word, capacity):
    turns, value = statistics(word)
    return turns, value % (6 * (capacity + 3) + 1)


def check_ternary(limit):
    pairs = 0
    for size in range(1, limit + 1):
        colors = {w: syndrome(w, size) for w in product(range(3), repeat=size)}
        for word, color in colors.items():
            for fixed in range(3):
                # All intervals trimmed to moved letters on both ends.
                active = [i for i, a in enumerate(word) if a != fixed]
                for start in range(len(active)):
                    other = list(word)
                    for i in active[start:]:
                        other[i] = 3 - fixed - word[i]
                        pairs += 1
                        if colors[tuple(other)] == color:
                            raise AssertionError((word, tuple(other), color))
    return pairs


def admissible_columns(height, guard):
    if guard:
        return [tuple(i % 2 for i in range(height))]
    return [c for c in product(range(2), repeat=height) if sum(c) % 2 == 0]


def words(n, b):
    guard = min(n - 2 * b, b) - 1
    choices = [admissible_columns(len(range(i, n, b)), i == guard) for i in range(b)]
    for cols in product(*choices):
        labels = []
        for c in cols[:guard]:
            if len(set(c)) > 1:
                labels.append(c.index(0 if len(c) == 3 else c[3]))
        yield tuple(cols[i % b][i // b] for i in range(n)), syndrome(tuple(labels), guard)


def check_binary(limit):
    cases = total = 0
    for b in range(1, limit + 1):
        for n in range(2 * b + 1, 4 * b + 1):
            seen = {}
            counts = {}
            for word, color in words(n, b):
                counts[color] = counts.get(color, 0) + 1
                total += 1
                for p in range(n - b + 1):
                    y = word[:p] + word[p + b:]
                    if seen.setdefault((y, color), word) != word:
                        raise AssertionError((n, b, word, seen[y, color], color))
            m = min(b, n - 2 * b)
            guard_cost = 2 if n < 4 * b else 3
            if sum(counts.values()) != 2 ** (n - b - guard_cost):
                raise AssertionError((n, b, counts))
            if max(counts.values()) * 3 * (6 * (m + 2) + 1) < sum(counts.values()):
                raise AssertionError((n, b, counts))
            cases += 1
    return cases, total


def check_bound(q, limit):
    # Use literal output sets for both lengths, independent of the ball formula.
    tested = 0
    for n in range(3, limit + 1):
        for b in range(2, n):
            for x in product(range(q), repeat=n):
                balls = [{x[:p] + x[p+s:] for p in range(n-s+1)}
                         for s in (b, b-1)]
                budget = sum(map(len, balls))
                for ball in balls:
                    for y in ball:
                        runs = 1 + sum(u != v for u, v in zip(y, y[1:]))
                        if runs > budget:
                            raise AssertionError((q, n, b, x, y))
                tested += 1
    return tested


if __name__ == "__main__":
    print("ternary interval tests:", check_ternary(10))
    print("binary (parameter pairs, input words):", check_binary(7))
    print("two-length tests:", check_bound(2, 13), check_bound(3, 9))
