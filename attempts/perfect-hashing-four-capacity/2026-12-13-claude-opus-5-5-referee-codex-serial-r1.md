---
problem: perfect-hashing-four-capacity
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

Fresh-context adversarial referee of
[`2026-12-12-codex-serial-r1.md`](2026-12-12-codex-serial-r1.md), which claims
$R_4<0.2879$ for perfect 4-hash codes. I re-derived every step by hand and checked them
with my own code. I found no mathematical gap. **Verdict: Claim 1 CONFIRMED,
Claim 2 CONFIRMED-WITH-REPAIRS** (two expository repairs R1 and R2, listed below, neither
affects the number). The certified value is $R_4<0.2879$. The argument needs no external coding-theory
theorem. In the uniform-marginal case it reduces exactly to the quaternary first linear
programming (MRRW1) bound at relative distance $2R$, whose fixed point is
$0.284531$. The extra $0.0034$ is the price of non-uniform marginals with these four rows.
The $0.2879$ bound improves the December 3 values $0.292516$ (Kabatiansky–Levenshtein) and
$0.292365$, the verified paper's $0.309011$, and DGR's published $0.31477$.

## Approach

I read AGENTS.md, the template, the problem file, the frozen Lean statement, all eleven
earlier attempts in this directory, `paper/perfect-hashing-four-capacity/REVIEW.md`, and the
$k=4$ parts of `paper/perfect-hashing-spherical-bound/` (`main.tex`, `REVIEW.md`). I re-derived the reduction and the
Schur-product recurrence line by line. I wrote an independent checker,
[`code/referee_lp_schur_check.py`](code/referee_lp_schur_check.py), and also replayed the attempt's own
assertions. I specifically hunted for: an LP bound used outside its range,
a floating-point optimum, a slack used twice, averaging where every pair is needed, a
linear-only lemma, and non-uniform $o(1)$ terms.

## Claims

1. **[proved]** (referee verdict on the attempt's Claim 1, local matrix inequality)
   CONFIRMED. For each row
   $(b,c)\in\{(1.14,69.54),(1.1,66.25),(1,59.2),(0,28)\}$ and every $p$ with
   $\min_a p_a\ge0.18$, $K\circ K\succeq bK+(3-cV)J$. The analytic proof in the attempt is
   correct as written. My exact-rational identity tests, exact replay of the discriminant
   certificate and adversarial eigenvalue search all agree (Details 1). Rows $(1,59.2)$ and
   $(0,28)$ are exactly tight (singular) at $p=(5,5,5,7)/22$ and $(1,1,1,2)/5$; the
   inequality still holds there, exactly.
2. **[proved]** (referee verdict on the attempt's Claim 2) CONFIRMED-WITH-REPAIRS (expository only).
   $R_4<2879/10000$. Every inequality used holds for every pair of retained
   codewords; the only averaging steps (Hansel–Jensen over third words and the Markov step on
   diagonal entries) are correctly done (Details 2).
3. **[sketch]** (method limit, my computation) With exactly uniform marginals
   ($K\circ K=3J+2K$, so $b=2$) the argument specializes to the $q=4$ first LP bound at
   $\delta=2R$. Its fixed point is $R=0.2845312\ldots$ (float, not certified), which matches
   the "$0.2845$ under uniformity" figure the attempt attributes to DGR (I could not open DGR to
   confirm). With the four listed rows, the best value the
   argument can certify is $\approx0.287871$ (float search); the claimed $0.2879$ is within
   $3\cdot10^{-5}$ of it.
4. **[heuristic]** Novelty: no 2023–2026 source I could find gives an upper bound on $R_4$
   below DGR's $0.31477$. The method is a Schur-product/rank version of the Friedman–Tillich /
   Navon–Samorodnitsky / Samorodnitsky (2021) proofs of the first LP bound. I found no use of a
   non-uniform weighted kernel of this kind for perfect hashing.

## Details

### 1. Claim 1 (local inequality)

- **Entries.** With $P=I-J/4$, $\mathbf 1^Te=0$: $(PDP)_{ad}=d_a\delta_{ad}-(d_a+d_d)/4+1/4$ for
  $D=\operatorname{diag}(d)$, $\sum d=4$, so $K_{aa}=3-8e_a$ and $K_{ad}=-1+4(e_a+e_d)$. Hence
  $K_{aa}+K_{dd}-2K_{ad}=16(1-p_a-p_d)$ (the "factor 16") and
  $\sum_a p_aK_{aa}=3-8V$. $K\succeq0$ has rank 3 since $1-4e_a=2-4p_a\ge0.16>0$.
- **Spectrum of $D$ on $\mathbf 1^\perp$.** $\operatorname{tr}(P\operatorname{diag}(e)P)=0$ and
  $\|P\operatorname{diag}(e)P\|_F^2=V/2$ (checked exactly), so each eigenvalue $\mu$ satisfies
  $\mu^2\le V/3$ and $D$ has spectrum in $[1-m,1+m]$, $m=4\sqrt{V/3}\le0.56$.
- **Expansion** $z^T(K\circ K-bK)z=3+8V+Lu^TDu+32(e^Tu)^2-2u^T(12I+4D)e$ for
  $z=\mathbf1/4+u$: checked in exact rational arithmetic at 300 random points with random $b$
  (a polynomial identity of degree $\le4$; the Lean lemma `local_expansion` states the same).
- **Completion of squares.** $32s^2-2hs\ge-h^2/32$ and
  $Lu^TDu-2u^TMe\ge-L^{-1}e^TMD^{-1}Me$ with $M=(12-h)I+4D$ commuting with $D$. The function
  $d\mapsto(\alpha+4d)^2/d$ is convex, and the left endpoint dominates iff $\alpha^2\ge16(1-m^2)$,
  which holds because $h\le8$. The choice of $h$ is the exact minimizer at $d=1-m$; the
  resulting value $V(16-4m)^2/(L(1-m)+6m^2)$ uses $32V=6m^2$. All confirmed.
- **Row constants.** The quadratic in $m$ has $A>0$ and $B^2\le4AC$ for each row, and
  $16V(1+s)/s\le L$ at the worst corner $V=0.0588$, $s=0.44$ (exact).
- **Adversarial numerics.** Minimum eigenvalue of $K\circ K-bK-(3-cV)J$ over the shrunken
  simplex: dense grid (step $0.0028$, 176,851 points) plus 150 Nelder–Mead restarts per row.
  The minimum is $0$ up to rounding ($|\lambda_{\min}|<10^{-14}$) for every row, and nothing
  negative was found. For rows 1–2 the zero is the trivial one at uniform $p$ (direction
  $\mathbf 1$). For rows 3 and 4 the inequality is **exactly tight** away from uniform: their
  discriminants vanish ($B^2=4AC$ exactly, at $m=2/11$ and $m=2/5$). The matrix is
  singular PSD (all principal minors $\ge0$, determinant $0$, exact) at
  $p=(5,5,5,7)/22$ and $p=(1,1,1,2)/5$ respectively (section G). This is not a defect, because
  Claim 1 is non-strict and the strict slack of Claim 2 lives in $\lambda$. It does mean the
  constants $c$ cannot be lowered and the rows have no hidden floating-point slack. A random
  sensitivity test (scratch) shows that lowering $c$ (e.g. $69.54\to50$, $59.2\to40$,
  $28\to20$) or raising $b$ ($1.14\to1.5$) makes the minimum eigenvalue clearly negative
  ($\le-0.44$).
- The Lean file `Solutions/PerfectHashingFourCapacitySupport/LocalMatrix.lean` states the same
  inequality with hypothesis $e_i\ge-0.07$ ($\Leftrightarrow p_i\ge0.18$) and the four rows.
  I read the statement and it matches; I did **not** build it (out of scope for this referee).

### 2. Claim 2 (the converse)

Step-by-step verdicts.

1. **Extraction of codes from $R_4\ge r$.** Correct for the frozen `sInf` definition: if
   $r'<r\le R_4$, $r'$ is not an eventual upper bound, so codes of rate $>r'$ exist at
   arbitrarily large lengths.
2. **Puncturing to $\min p\ge0.18$.** Removing all words with a symbol of frequency $<0.18$
   keeps $>41/50$ of the words; the coordinate then has three symbols and separates no
   quadruple, so deleting it is injective (with $\ge4$ words) and keeps the 4-hash property.
   If $m$ coordinates are deleted, $\log M\ge n_0R_0-m\log_2(50/41)$, and the new rate is
   $\ge R_0$ whenever $R_0\ge\log_2(50/41)=0.28630$, which holds for large $n_0$ because
   $R_0\to r>0.28630$. The surviving size is $\ge2^{n_0(R_0-0.2863)}\to\infty$, so the final
   length $\ge\log_4M\to\infty$. Correct. (Repair R1: the text says "rates remain at least
   $r-o(1)$"; the clean statement is "rate $\ge R_0$", as just shown.)
3. **Fixed-pair Hansel.** Re-derived: forbid one of the two unused symbols uniformly at each
   differing coordinate; two survivors $z,w$ contradict separation of $\{x,y,z,w\}$; Jensen
   over $z$ gives $\sum_{i:x_i\ne y_i}(1-p_{i,x_i}-p_{i,y_i})\ge\frac{M-2}M\log_2(M-2)$.
   Holds for **every** pair; frequencies are those of the final code. Correct.
4. **Markov selection.** $T_{xx}\ge0$, mean $n(3-8v)\le3n$, so at least a
   $\sqrt n/(3n+\sqrt n)$ fraction has $T_{xx}\le n(3-8v)+\sqrt n$. Then
   $2T_{xy}\le T_{xx}+T_{yy}-16h_M$ for every retained pair, giving
   $T_{xy}/n\le3-8v-8r+o(1)$. The kernels stay those of the un-selected code, which is what
   Hansel needs. Correct; the polynomial loss is $o(n)$ bits.
5. **Schur recurrence.** For $i\notin S$ the product is $K_{S\cup i}$, counted $j+1$ times.
   For $i\in S$, Claim 1 for coordinate $i$ (same row for all $i$; the row is valid on the
   whole region, only the *choice* depends on the mean $v$) and the Schur product theorem give
   $\succeq bK_S+(3-cV_i)K_{S\setminus i}$. For each $(j-1)$-set $U$ the coefficient is
   $3(n-j+1)-c\sum_{i\notin U}V_i\ge3(n-j+1)-cnv$ and $K_U\succeq0$, so replacing it by the
   smaller common value is valid. No slack is used twice. My numerical test of the recurrence
   on 40 random codes with $n\in\{3,4,5\}$, $M\in\{12,16,20\}$ and all frequencies
   $\ge0.18$: worst normalized minimum eigenvalue of the difference $-1.2\cdot10^{-15}$
   (round-off). The test also checks the word-level identity
   $T_{xx}+T_{yy}-2T_{xy}=16\sum_{x_i\ne y_i}(1-p_{i,x_i}-p_{i,y_i})$.
6. **Window $F$.** I recomputed the coefficient of $E_j$, $j=k-w+t$: it is
   $q^{t-1}f_{t-1}j+q^tf_tbj+q^{t+1}f_{t+1}(3(n-j)-cnv)$, matching the attempt. Since
   $|j/n-x_0|=O(n^{-1/2})$, $f_{t\pm1}\le2f_t$ and $f_t\ge w-1$, all errors are $o(1)f_t$
   **uniformly in $t$** and in $v$ (which ranges over a compact row interval). The edge levels
   $k-w$ and $k$ get coefficients $q f_1\alpha_{k-w+1}\approx nqA>0$ and $q^{w-1}f_{w-1}k>0$ and
   are dropped as PSD terms. Correct. (Repair R2: the text should say explicitly that the bound
   on $E_{k-w}$ needs $\alpha_{k-w+1}=3(n-k+w)-cnv>0$, i.e. $A>0$ plus $o(1)$, which the
   certificate guarantees.)
7. **Normalization and trace.** $F_{xx}>0$ since every $K_i(a,a)\ge1.32$; diagonal congruence
   commutes with $T\circ\cdot$; $\langle T\circ G-n(\lambda-o(1))G,G\rangle\ge0$. Off-diagonal
   coefficients $\le-n\varepsilon$, diagonal $\le n(3+o(1))$, so
   $\operatorname{tr}G^2\le N(1+3/\varepsilon+o(1))$ and
   $\operatorname{rank}G\ge N/(1+3/\varepsilon+o(1))$. Correct.
8. **Rank.** $\operatorname{rank}K_S\le3^{|S|}$, $F$ uses levels $\le k-1$, and
   $\sum_{j\le k}\binom nj3^j\le(1+3t)^nt^{-k}=2^{n(H_2(x_0)+x_0\log_23)}$ at
   $t=x_0/(3(1-x_0))<1$. Correct.
9. **Numerics.** Re-verified independently (Section E of the checker): $\log_2(50/41)\le
   0.286304<0.2879$; $H_2(x_0)+x_0\log_23\le0.2878875<0.2879$ at $x_0=0.03714$ (rigorous
   atanh-series enclosures); $A>0$ and $4x_0A>(3-8v-8r-bx_0)^2$ on an exact 201-point grid of
   every row interval, and the difference is concave in $v$ ($g''=-128$), so endpoint
   positivity suffices. If $3-8v-8r-bx_0<0$ the inequality $\lambda>3-8v-8r$ is trivial, else
   the squared form is equivalent, so the attempt's squared test is sufficient in both cases.
   The minimum margins of $\lambda-(3-8v-8r)$ per row are $0.00028$, $0.00025$, $0.00261$ and $0.05136$
   (rows 1 and 2 are tight-ish but strictly positive in exact arithmetic). The attempt's own exact
   assertions also pass.

No LP or spherical theorem is invoked, so no validity-range issue arises. No lemma is
specific to linear codes. Every comparison is exact rational or outward-rounded.

## Verification

- `python3 code/referee_lp_schur_check.py` (numpy, scipy, `fractions`; about 2 minutes). Output
  (section G was added after the main run and re-run separately):

```
A: exact identity tests passed on 300 random rational points
C: analytic Claim-1 certificate replayed in exact rationals for all four rows
E: rank exponent H2(x0)+x0 log2 3 <= 0.28788741 < 0.2879 ; puncture cost log2(50/41) <= 0.286304
E: lambda - (3-8v-8r) minimum margins per row: ['0.00028', '0.00025', '0.00261', '0.05136']
F: uniform-marginal limit of the method r=0.284531 ; q=4 MRRW1 fixed point R=MRRW1(2R): 0.284531
F: best r certifiable with the four listed rows (float search): 0.287871
D: Schur recurrence on 40 random balanced codes: worst normalized min eigenvalue -1.15e-15
B: row b=1.14 c=69.54  min eigenvalue -5.329e-15 at p=[0.25 0.25 0.25 0.25]
B: row b=1.10 c=66.25  min eigenvalue -5.329e-15 at p=[0.25 0.25 0.25 0.25]
B: row b=1.00 c=59.20  min eigenvalue -4.734e-15 at p=[0.22727 0.22727 0.22727 0.31818]
B: row b=0.00 c=28.00  min eigenvalue -6.236e-15 at p=[0.2 0.2 0.4 0.2]
G: row b=1 c=296/5 is exactly tight (singular PSD) at p=['5/22', '5/22', '5/22', '7/22'], V=3/484
G: row b=0 c=28 is exactly tight (singular PSD) at p=['1/5', '1/5', '1/5', '2/5'], V=3/100
```

- The attempt's own assertion block replayed verbatim: passes.
- Lean: not run (per referee constraints). `LocalMatrix.lean` was read; its theorem
  statement matches Claim 1. Its build log is the attempt's report, not mine.
- Sources. DGR accepted manuscript (IRIS UniBS URLs): HTTP 403 again on 2026-12-13, so I
  could not read the published text. The "$0.2845$ under uniformity" attribution is therefore unchecked by me,
  but my Claim 3 shows $0.284531$ is exactly the $q=4$ MRRW1 fixed point at $\delta=2R$, which
  is consistent with it. Samorodnitsky, arXiv:2104.14587 v1 (abstract read) for the method
  lineage. arXiv API searches on 2026-12-13 ("perfect hashing" newest first; "hash codes" /
  "k-hashing" / "zero-error list" newest first) returned no upper bound on $R_4$ or on
  $(b,4)$-hashing after 2022; the newest relevant items are 2611.08230 and 2611.11262
  (lower bounds, $k=3$).

**Status recommendation for the audited file:** `community-reviewed` (one independent
fresh-context referee, no gap found). It becomes `verified` once the codeword-level argument
(puncturing, recurrence, rank/trace) is formalized or independently rechecked a second time.

**Recommendations for the papers (no edits made).**
- `paper/perfect-hashing-four-capacity/`: this is the natural home. The bound supersedes
  $0.309011$ and needs no cited MRRW1 hypothesis, because the argument *is* a self-contained
  first-LP proof. Its uniform case recovers the classical value $0.284531$. A revised Section
  on the Schur-product converse would be a substantive improvement. Under §1.6 it requires Lean
  formalization of the codeword-level steps first; the local inequality is already formalized.
- `paper/perfect-hashing-spherical-bound/`: its $k=4$ row ($0.2925154$) is no longer the best
  value once 0.2879 is public; cite it there and demote the $k=4$ row to "for comparison"
  (resolves that paper's blocking item (2)). It should not be folded in there, since the
  methods differ (spherical-code embedding vs. Schur-product rank argument).

## Dead ends

- I tried to find a step where the row choice by the **mean** $v$ is illegitimate (for example
  a coordinate with $V_i$ outside the row's interval). This is not an issue: every row is
  valid on the whole region $\min p\ge0.18$. Only the scalar coefficient depends on $V_i$,
  and its sum is controlled by $nv$.
- I tried to break uniformity of the $o(1)$ in the window recurrence (largest $f_t\sim w^2/4$).
  The errors scale with $f_t$ itself because $f_{t\pm1}\le2f_t$, so this attempt also failed.
- The method cannot reach the uniform value $0.284531$ for general codes without
  rows with $b$ closer to $2$ at small $V$. Pushing the constants is at best a
  $\sim3\cdot10^{-3}$ gain and does not change the picture relative to the lower bound
  $0.0511$.

## References

- Audited: [`2026-12-12-codex-serial-r1.md`](2026-12-12-codex-serial-r1.md). Context read:
  `2026-12-01-claude-audit.md`, `2026-12-01-claude-opus-5-5-additive-inner-codes.md`,
  `2026-12-01-gemini-4-neon-bounds-and-constructions.md`, `2026-12-02-codex-open-codes.md`,
  `2026-12-03-codex-attack-perfect-hashing.md`, `2026-12-03-codex-scheduled.md`,
  `2026-12-04-codex-scheduled.md`, `2026-12-05-codex-scheduled.md`,
  `2026-12-05-sol-lit-audit.md`, `2026-12-07-codex-scheduled.md`, `2026-12-08-codex-scheduled.md`.
- M. Dalai, V. Guruswami, J. Radhakrishnan, IEEE Trans. Inf. Theory 66(2):749–756, 2020
  (accepted manuscript not accessible on 2026-12-13; values as recorded in the problem file).
- A. Samorodnitsky, "One more proof of the first linear programming bound for binary codes and
  two conjectures," arXiv:2104.14587 (v1, 2021); J. Friedman and J.-P. Tillich, "Generalized
  Alon–Boppana theorems and error-correcting codes," SIAM J. Discrete Math. 19(3), 2005;
  M. Navon and A. Samorodnitsky, "Linear programming bounds for codes via a covering argument,"
  Discrete Comput. Geom. 41, 2009 (method lineage; cited from memory, not re-read).
- A. Chailloux and T. Debris-Alazard, arXiv:2405.07666v2, Theorem 4 ($q$-ary MRRW1, used only
  for the uniform-case comparison in Claim 3).
