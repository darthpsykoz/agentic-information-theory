"""Exact finite checks for the bounded fixed-code extension obstructions."""
from fractions import Fraction
from itertools import combinations, product


def words(alphabet, length):
    return ("".join(letters) for letters in product(alphabet, repeat=length))


def accepts(word, old):
    return all(not word.startswith(v) and not word.endswith(v) for v in old)


def marker_starts(window, markers, width):
    return {
        start
        for start in range(len(window) - width + 1)
        if window[start : start + width] in markers
    }


def check_markers():
    cases = 0
    for alphabet, window_length, starts in [("01", 6, 2), ("01", 6, 3), ("012", 5, 2)]:
        width = window_length - starts + 1
        for gap in range(1, starts + 1):
            marker_list = ["1" + "0" * (starts - 1) + tail
                           for tail in words(alphabet, width - starts)]
            for count in range(1, len(marker_list) + 1):
                markers = set(marker_list[:count])
                accepted = lone = 0
                for word in words(alphabet, window_length + gap):
                    first = marker_starts(word[:window_length], markers, width)
                    second = marker_starts(word[gap:], markers, width)
                    assert len(first) <= 1 and len(second) <= 1
                    accepted += bool(first)
                    lone += bool(first and not second)
                total = len(alphabet) ** (window_length + gap)
                assert Fraction(accepted, total) == Fraction(starts * count, len(alphabet) ** width)
                assert Fraction(lone, total) <= Fraction(gap * count, len(alphabet) ** width)
                cases += 1
    return cases


def check_guard_loss(alphabet, old, gap, window_length, markers, width):
    m = max(map(len, old))
    k = 2 * m + 2 * gap + window_length
    q = len(alphabet)
    allowed_left = {v for v in words(alphabet, m) if not any(v.startswith(c) for c in old)}
    allowed_right = {v for v in words(alphabet, m) if not any(v.endswith(c) for c in old)}
    u = Fraction(len(allowed_left), q**m)
    assert u == Fraction(len(allowed_right), q**m)
    guard_words = list(words(alphabet, m + gap))
    left = Fraction(sum(v[:m] in allowed_left and v[-m:] in allowed_left
                        for v in guard_words), len(guard_words))
    right = Fraction(sum(v[:m] in allowed_right and v[-m:] in allowed_right
                         for v in guard_words), len(guard_words))
    delta = (u - left) * (u - right)
    j = (m + gap - 1) // gap
    assert delta >= (u * (1 - u) / j) ** 2

    def select(v):
        window = v[m + gap : m + gap + window_length]
        return bool(marker_starts(window, markers, width))

    chosen = {v for v in words(alphabet, k) if accepts(v, old) and select(v)}
    loss = lone = 0
    for v in words(alphabet, k + gap):
        first, second = v[:k], v[gap:]
        lone += select(first) and not select(second)
        loss += accepts(v, old) and (first in chosen or second in chosen)
    total = q ** (k + gap)
    selection_probability = Fraction(len(chosen), q**k) / u**2
    assert Fraction(loss, total) == (u**2 - delta) * selection_probability + left * right * Fraction(lone, total)


def shadow_count_from_state(alphabet, old, gap, chosen):
    """Stream the tuple and evaluate the finite-state shadow formula."""
    m = max(map(len, old))
    r = len(chosen)
    different = [[False] * r for _ in range(r)]
    broken_overlap = [[False] * r for _ in range(r)]
    first_columns = []
    recent = []
    for column in zip(*chosen):
        if len(first_columns) < m:
            first_columns.append(column)
        for i in range(r):
            for j in range(r):
                different[i][j] |= column[i] != column[j]
                if len(recent) >= gap:
                    broken_overlap[i][j] |= column[i] != recent[-gap][j]
        recent.append(column)
        recent = recent[-max(m, gap):]
    assert all(different[i][j] for i in range(r) for j in range(i))
    first_blocks = ["".join(row) for row in zip(*first_columns)]
    last_blocks = ["".join(row) for row in zip(*recent[-m:])]
    assert all(not x.startswith(v) for x in first_blocks for v in old)
    assert all(not y.endswith(v) for y in last_blocks for v in old)
    prepends = sum(not any((z + x).startswith(v) for v in old)
                   for x in first_blocks for z in words(alphabet, gap))
    appends = sum(not any((y + z).endswith(v) for v in old)
                  for y in last_blocks for z in words(alphabet, gap))
    return prepends + appends - sum(not failed for row in broken_overlap for failed in row)


def check_shadow_states():
    cases = 0
    for old, k, gap in [(("0",), 5, 1), (("00", "11"), 5, 2),
                        (("00", "101", "111"), 7, 1)]:
        eligible = [v for v in words("01", k) if accepts(v, old)]
        longest = [v for v in words("01", k + gap) if accepts(v, old)]
        for size in (1, 2, 3):
            for choice in combinations(eligible, size):
                chosen = set(choice)
                direct = sum(v[:k] in chosen or v[-k:] in chosen for v in longest)
                assert shadow_count_from_state("01", old, gap, choice) == direct
                cases += 1
    return cases


def check_singleton_obstruction():
    allowed = {f"{i:03b}{j:03b}" for i in range(6) for j in range(6)
               if i != j or i >= 4}
    old = set(words("01", 6)) - allowed
    assert len(old) == 32
    for k in range(12, 15):
        minimum = min(shadow_count_from_state("01", old, 3, (v,))
                      for v in words("01", k) if v[:6] in allowed and v[-6:] in allowed)
        assert minimum == 10 > 2**3
    return 3


def main():
    marker_cases = check_markers()
    check_guard_loss("01", ("0",), 1, 5, {"1000", "1001"}, 4)
    check_guard_loss("01", ("00", "11"), 2, 4, {"100", "101"}, 3)
    state_cases = check_shadow_states()
    obstruction_cases = check_singleton_obstruction()
    print(f"{marker_cases} marker cases, 2 exact guard calculations, "
          f"{state_cases} streamed shadow counts, {obstruction_cases} singleton obstructions passed.")


if __name__ == "__main__":
    main()
