"""Verify the patterns in the attempt using only Python's standard library."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path


def separated(x, y):
    return any(a != "*" and b != "*" and (int(a) - int(b)) % 7 in (1, 6)
               for a, b in zip(x, y))


def check(words, width):
    for w in words:
        if len(w) != width or not set(w) <= set("0123456"):
            raise ValueError(w)
    for x, y in combinations(words, 2):
        if not separated(x, y):
            raise ValueError((x, y))


def encode(pattern, word):
    letters = iter(word)
    head = "".join(next(letters) if c == "*" else c for c in pattern)
    return head + "".join(letters)


def polynomial(x):
    return x**5 - x**2 - 9*x - 14


def main():
    note = Path(__file__).resolve().parents[1] / "2026-12-14-codex-scheduled.md"
    rows = note.read_text(encoding="utf-8").split("```text\n")[1].split("```")[0].split()
    if Counter(w.count("*") for w in rows) != {0: 14, 1: 9, 2: 1}:
        raise ValueError("Incorrect pattern counts")
    for w in rows:
        if len(w) != 5 or not set(w) <= set("0123456*"):
            raise ValueError(w)
    for x, y in combinations(rows, 2):
        if not separated(x, y):
            raise ValueError((x, y))
    print("276 pattern pairs separated by fixed symbols")

    # Expand all codes through length 10. The seed at length 4 uses Zhu's
    # side vector (3, 4, 3, 4) with levels 7 and 8 folded to 5 and 6.
    codes = [["".join(w) for w in product("01", repeat=n)] for n in range(4)]
    def children(x):
        return (x, 2*x), (x+2, 2*x-1)

    def fold(x):
        return str(x if x <= 6 else x-2)

    codes.append(["0000"] + ["".join(map(fold, u+v))
                 for x in (1, 2) for a, b in children(x)
                 for u in children(a) for v in children(b)])
    for n in range(5, 11):
        codes.append([encode(p, w) for p in rows for w in codes[n-5+p.count("*")]])
    for n, (code, size) in enumerate(zip(codes, (1, 2, 4, 8, 17, 36, 72, 145, 301, 634, 1297))):
        if len(code) != size:
            raise ValueError((n, len(code)))
        check(code, n)
        print(f"length {n}: {size} words, {size*(size-1)//2} pairs")

    lo, hi = map(Fraction, ("2.055909902827", "2.055909902828"))
    if not (polynomial(lo) < 0 < polynomial(hi) and 634**5 > 36**9):
        raise ValueError("Rate comparison failed")
    print("Exact root bracket and ninth-power comparison passed")


if __name__ == "__main__":
    main()
