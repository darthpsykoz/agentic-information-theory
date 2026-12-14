---
problem: shannon-capacity-odd-cycle-complements
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

The fifth strong power of the complement of the 7-cycle has an independent set of **36** vertices. This answers the second part of Tomar's Question 10.7 (v4) affirmatively. A recursive use of the same patterns gives
$$
\Theta(\overline C_7)\ \ge r > 2.055909902827,\qquad r^5=r^2+9r+14,\quad r>2.
$$
The exact value remains open. The [Lean proof](code/scheduled14.lean) covers the fifth power, the recurrence and the capacity lower bound.

## Approach

Write $G=\overline C_7$ and $a_n=\alpha(G^{\boxtimes n})$, including $a_0=1$. Words separate when they differ by $\pm1\bmod 7$ in at least one position. This is exactly how two distinct words can be nonadjacent in the strong power.

I first tried to sharpen the upper bound by using the distribution of codeword differences in all coordinates together. The product witness below shows why the elementary Fourier constraints cannot give a strict improvement. I then searched for a larger code.

The search started from the six cyclic rows in [2026-12-12-codex-new-r1-b.md](2026-12-12-codex-new-r1-b.md). The local obstruction in [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md) fixes those rows. I kept only two consecutive entries from each and allowed all 35 words to move. For a proposed pair deletion, the pool consists of all words separated from the 33 survivors. I favored codes with many pools containing an odd cycle of length at most seven, then rewarded groups with two unrestricted coordinates. A triangle in one pool gave a three-for-two exchange. The resulting 36 words led to a simpler description using just fixed letters and free positions. The table below is the complete certificate, independent of the search.

## Claims

1. **[proved]** $a_5\ge36$ and, for every $n\ge0$,
   $$a_{n+5}\ge 14a_n+9a_{n+1}+a_{n+2}.$$
2. **[proved]** The unique root $r>2$ above satisfies $2.055909902827<r<2.055909902828$ and $\Theta(G)\ge r$. Already $a_9\ge634$ and $634^{1/9}>36^{1/5}$.

## Details

**Claim 1.** Each star denotes one independent free position. The three blocks have 14, 9 and 1 patterns respectively.

```text
45566 66550 10004 53121 41556 24566 22356
65555 34101 31116 52203 31036 16044 53223

1*160 1*602 2*434 4*641 6*065 30*16 5*215 4*453 0*422

0*3*0
```

In each of the $\binom{24}{2}=276$ pairs of patterns there is a position where both letters are fixed and differ by $\pm1\bmod 7$. To check this, for each pair scan the five columns, skip columns containing a star in either pattern, and test whether the absolute difference is 1 or 6. The Lean theorem `cross` and the Python checker both exhaust these pairs.

Taking all fillings by 0 and 1 gives $14+9\cdot2+4=36$ words. Different fillings of a single pattern separate at any changed star. More generally, for a pattern with $j$ stars take an independent set of size $a_{n+j}$. Insert the first $j$ symbols of each word in the stars from left to right and append its last $n$ symbols. For example the last pattern sends $(u,v,z)$, with $z$ a length-$n$ suffix, to $(0,u,3,v,0,z)$. This preserves every input coordinate, so separation holds within each group. The fixed positions ensure separation across groups regardless of the chosen input sets. Summing their sizes gives the recurrence.

In particular, the last pattern transmits two symbols within one block. The one-extremal-coordinate argument in [the earlier audit](2026-12-14-gemini-4-neon-audit-and-sharpening.md) applies to the specified substitutions on Zhu's tree. This different code permits two free positions simultaneously. Also, for any substitution of disjoint pairs by single 7-cycles on a 35-word base the recurrence polynomial has right side $35+c(x-2)$ with $c\le17$. At $x=r$ even this maximum is strictly below $r^5$, since
$$r^2+9r+14-(35+17(r-2))=(4-r)^2-3>0,$$
where the sign follows from $r<2.1$. Thus the new bound exceeds every bound obtained as the root of those recurrences.

**Claim 2.** Put $p(x)=x^5-x^2-9x-14$. Its derivative is positive for $x\ge2$ since $5x^4\ge40x$. Exact rational evaluation gives opposite signs, negative then positive, at the stated endpoints. For any $s\ge1$ with $p(s)\le0$, induction gives $s^m\le s^4a_m$. This holds through $m=4$ because $a_m\ge1$. For $m=n+5$, multiply $s^5\le14+9s+s^2$ by $s^n$ and apply the inductive inequalities followed by Claim 1. Taking $m$-th roots and letting $m$ tend to infinity proves $\Theta(G)\ge s$. Take $s=r$.

For the finite comparison, start from $1,2,4,8,17$ using the four-dimensional construction of Bohman–Holzman or Zhu. The recurrence gives $36,72,145,301,634,1297$ at lengths 5 through 10, and $634^5>36^9$. The Python script constructs the sets and checks the integer comparison directly.

## Verification

[scheduled14.py](code/scheduled14.py) reads the table above and uses only the Python standard library. It checks the fixed-coordinate condition, expands every code through length 10, tests all word pairs including the 630 at length 5, and verifies both endpoint signs with rational arithmetic.

```sh
python3 attempts/shannon-capacity-odd-cycle-complements/code/scheduled14.py
```

The catalog has `lean_status: pending` and no frozen statement for this problem. The standalone [Lean file](code/scheduled14.lean) uses `InfoTheory.strongPower`, `indepNumber` and `shannonCapacity` with `(cycleGraph 7)ᶜ`. Its `SevenComplement` namespace includes `fifth`, `recurrence`, `lower` for all admissible $s$, and `numerical` for the strict rational bound. A guard checks their standard axioms. The following commands reproduce the module check with a populated Lean project.

```sh
cd lean
lake build InfoTheory.Known.ZeroError
src=../attempts/shannon-capacity-odd-cycle-complements/code
lake env lean --root="$src" -o .lake/build/lib/lean/scheduled14.olean "$src/scheduled14.lean"
lake env leanchecker -v scheduled14
```

I used Lean 4.36.0 with cached Mathlib dependencies, compiled the repository dependencies in the isolated worktree, and replayed the module with `leanchecker`. The attempt awaits independent review. No claim of a formal resolution of the exact capacity is made.

## Dead ends

For a nonempty code $S$ let $D(z)$ count ordered pairs with difference $z$, divided by $|S|$. Then $D(0)=1$, $D\ge0$, the sum is $|S|$, and every nonzero supported vector has a coordinate $\pm1$. Its Fourier transform is nonnegative by the squared-modulus identity. These constraints allow total mass $(1+\sec(\pi/7))^n$ even if one keeps a separate variable for every difference vector. Indeed take the product of $n$ copies of the function with value 1 at zero, $1/(2\cos(\pi/7))$ at $\pm1$ and zero elsewhere. Its one-coordinate Fourier values are $1+\cos(2\pi j/7)/\cos(\pi/7)\ge0$. This explains the failure of that relaxation. Extra constraints on actual code distributions could still help.

The search gives no upper bound on $a_5$. It leaves open whether $a_5\ge37$, strict asymptotic separation from Lovász theta, the first part of Tomar's question about $\overline C_9$, and the decay for longer odd cycles.

## References

- T. S. Tomar, [Euclidean prices for tensors and graphs, v4](https://hexagonmath.org/pdf/2612.00226v4), Theorem 9.1, Table 6 and Question 10.7, second part. The [v5 abstract](https://hexagonmath.org/2612.00226v5) still states the $35^{1/5}$ lower bound. The question numbering here is from v4.
- D. G. Zhu, [An improved lower bound on the Shannon capacities of complements of odd cycles](https://arxiv.org/pdf/2402.10025), Propositions 2.2–2.6 and Theorem 1.1. The four-dimensional seed uses the expansion in Proposition 2.6.
- The three earlier attempts linked above give respectively the $2.038874699067\ldots$ recursive lower bound, a restricted search obstruction, and an audit with a fourth-power recurrence and a discussion of higher-power substitutions.

I searched for “Shannon capacities complements odd cycles improved lower bound Zhu 2026 Tomar”, “complement Shannon capacity C7 2.03887 36” and “36 Shannon capacity complement Tomar fifth power 7-cycle”. I found no 36-word certificate or larger recursive bound in the sources checked. This is a comparison with those sources only.
