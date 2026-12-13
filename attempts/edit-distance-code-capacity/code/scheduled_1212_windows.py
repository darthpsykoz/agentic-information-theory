"""Exact local checks for the sliding-window deletion converse (Python 3)."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product


def constants():
    for j in range(2, 101):
        if j == 2:
            m, t, d, r = Q(11, 32), Q(7, 25), Q(7, 50), Q(133, 50000)
        else:
            m = Q(1, 2 ** j.bit_length())
            t = Q(1, 2) - m
            d = t / (j * j * (j - 1))
            r = m / (j - 1) * ((1 - Q(1, j)) * t / (j * j)) ** j
        lam = (j - 1) * d / (t * (2 if j == 2 else 1))
        c = Q(1, j) - lam
        k = lam / c
        assert 0 < k <= 1 and k * (1 - d) >= d
        assert t + m * d <= (1 - m) / 2
        margin = m * d - (2 * m + 2 + 1 / c) * r
        assert margin > 0 and margin ** j > (m * k) ** (j - 1) * r
        assert r / 2 > Q(1, 256 * j * (j - 1)) ** j / 16
        if j == 2:
            assert Q(1, 2) - r / 2 == Q(49867, 100000)
            print("binary squared margin", margin ** 2 - m * k * r)


def arrays(n, mass):
    # Place n dividers among mass indistinguishable tokens with a slack bin.
    for cuts in combinations_with_replacement(range(mass + 1), n):
        yield tuple(b - a for a, b in zip((0,) + cuts, cuts))


def window_checks():
    count = 0
    for n in (4, 8):
        for a in arrays(n, n):
            for v in range(1, n + 1):
                sums = [sum(a[i:i + v]) for i in range(n - v + 1)]
                deficit = sum(max(0, v - z) for z in sums)
                for width in (1, 2, 4):
                    fine = sum(max(0, width - sum(a[i:i + width]))
                               for i in range(0, n, width))
                    assert deficit <= fine * v + 2 * width * n
                # Count unmatched units using every translated partition.
                unmatched = 0
                for shift in range(v):
                    for i in range(shift - v, n, v):
                        length = min(n, i + v) - max(0, i)
                        zeros = sum(a[max(0, i):i + v])
                        unmatched += max(0, length - zeros)
                assert deficit <= unmatched <= deficit + 2 * v * v
                # Exact phase accounting, including a nonintegral cap.
                k = Q(1, 2)
                light = sum(min(k * v, max(0, z - v)) for z in sums)
                heavy = [sum(max(0, z - (1 + k) * v) for z in sums[u::v])
                         for u in range(v)]
                assert sum(heavy) + light == sum(max(0, z - v) for z in sums)
                assert sum(heavy) >= deficit + v * (sum(a[v - 1:n - v + 1]) - n) - light
                count += 1
    return count


def subsequence(y, x):
    it = iter(x)
    return all(bit in it for bit in y)


def clock_checks(j):
    # Six blocks, a change of leader, two different reservation lengths,
    # and a truncated last event per block. Each word has a different phase.
    b, t, cap = 48, 5, 6
    words = []
    for i in range(j):
        g = []
        for block in range(6):
            a = [0 if (p + i + block) % 4 == 0 else 1 for p in range(b)]
            a[13 + i], a[26 + i] = 5, 12
            g.extend(a)
        words.append(g)
    raw = [''.join('1' + '0' * z for z in g) for g in words]
    shifts = ([(0, s) if s >= 0 else (-s, 0) for s in range(-t, t + 1)]
              if j == 2 else list(product(range(t + 1), repeat=j)))
    total_loss = 0
    for s in shifts:
        saved = [0] * j
        clock = loss = 0
        result = ''
        for block in range(6):
            leader = saved.index(min(saved))
            left = cap
            for pos in (13, 26):
                x = block * b + pos + leader
                v = 2
                gain = min(left, sum(words[leader][x:x + v]) - v)
                left -= gain
                h = v + gain
                start = x - s[leader] + saved[leader]
                assert start >= clock
                result += '1' * (start - clock)
                zeros = h
                for i in range(j):
                    y = start + s[i] - saved[i]
                    width = v if i == leader else h
                    assert block * b <= y and y + width <= (block + 1) * b
                    zeros = min(zeros, sum(words[i][y:y + width]))
                result += '0' * zeros
                loss += h - zeros
                saved[leader] += gain
                clock = start + h
            assert left == 0 and max(saved) - min(saved) <= cap
        end = min(len(g) - shift + a for g, shift, a in zip(words, s, saved))
        assert end >= clock
        result += '1' * (end - clock)
        assert len(result) == end - loss
        assert all(subsequence(result, x) for x in raw)
        total_loss += loss
    # Directly bound expected loss with the sum over all possible starts.
    numerator = 0
    for block in range(6):
        leader = block % j
        for i in range(j):
            if i != leader:
                g = words[i][block * b:(block + 1) * b]
                a = words[leader][block * b:(block + 1) * b]
                first = sum(a[13 + leader:15 + leader])
                for h in (first, 2 + cap - (first - 2)):
                    numerator += sum(max(0, h - sum(g[x:x + h])) for x in range(b - h + 1))
    assert total_loss * (2 * t + 1 if j == 2 else t + 1) <= numerator * len(shifts)
    return len(shifts), total_loss


if __name__ == "__main__":
    constants()
    print("window cases", window_checks())
    for size in (2, 3, 4):
        print("words, shift tuples, total shortfall", size, *clock_checks(size))
