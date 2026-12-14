---
problem: asymmetric-error-code-redundancy
date: 2026-12-14
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on
[2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md), the "target". I also read
[2026-12-12-codex-new-r1-f.md](2026-12-12-codex-new-r1-f.md), [2026-12-12-gemini.md](2026-12-12-gemini.md)
and `code/check_syndrome_fibers.py`. Every step of the target's three claims checks out: the
largest-class Fourier bound, the energy identity, the cyclic and odd-order sharp coefficient 1, the
inverse (equidistribution) theorem, and the reduction to the minimum group order $m_n$. My own
exact-arithmetic code confirms every finite statement I could test. I found no mathematical errors.
There are three scope caveats. The setting covers only label sets for which *every* class corrects
two errors. The underlying technique is standard Halász/Tao–Vu. The results bound one family of
constructions, not $A_a(n,3)$.

**Sharpening (S1) [proved].** Combining the target's Claim 2 with the Gemini group-order inequality
gives a uniform bound. For admissible labels generating $K$, the largest class is at most
$(1+1/|2K|+o(1))\,2^n/n^2$. So a coefficient above $3/2$ is possible only for binary *linear*
double-error-correcting codes, that is, Sidon sets in $\mathbb F_2^r$. A coefficient above $4/3$
forces $|2K|=2$. I also computed $m_n$ exactly for $n\le 8$.

**Recommendation: Hold/archive as a standalone manuscript** (Novelty 2, Significance 2). The proved
statements listed at the end may go into a broader manuscript as a lemma or section.

## Setting audited

- Problem: $A_a(n,3)$, the largest binary code with every pair at asymmetric distance $\ge 3$. These
  codes correct $t=2$ errors of type $1\to0$. The problem asks for the constant $c_2$ in
  $A_a(n,3)\sim 2^n/(c_2n^2)$.
- Target's family: labels $a_1,\dots,a_n$ in a finite abelian group $G$, with classes
  $C_s=\{x:\sum x_ia_i=s\}$. The quantity studied is the *largest class*,
  $P_*2^n=\max_s|C_s|$, which is the best code that the partition yields. **Admissible** means that
  the $1+n+\binom n2$ sums over subsets of size $\le2$ are distinct. This is Varshamov's 1970
  condition ("sums of $f$ over every set of at most $t$ positions are nonzero and pairwise distinct
  mod $m$"). I checked it against the SovietRxiv translation of the 1970 Doklady note cited by the
  target. Varshamov's double-error instance uses Singer sets with $m=n^2+n+1$. So the family is
  exactly the cyclic Varshamov construction together with its abelian generalization.
- **Scope caveat (not an error).** Admissibility makes *every* class 2-AEC. A Constantin–Rao-style
  code needs only the one class used to be 2-AEC, and that wider family is not covered.
  `code/referee_single_class.py` shows that the difference is real at finite length. With $n=6$ and
  the non-admissible labels $(1,1,3,3,3,7)$ in $\mathbb Z_9$, one class is a 2-AEC code of size 4,
  which equals the upper bound $A_a(6,3)\le4$ stated in the Gemini attempt. Admissible labels need
  $|G|\ge 28$ at $n=6$ (table below). Whether single classes can beat coefficient 2 asymptotically
  is open `[conjectural: no]`.

## Per-claim verdicts

**Claim 1 ($P_*\le L+(3/4)^{n/2}$ for $n\ge40$; $N\le E\le N+I+4n$; coefficient 1 for cyclic and
odd order, $\le2$ in general; coset concentration). Verdict: PASS.**
- Equivalence "admissible $\Leftrightarrow$ all classes 2-AEC": correct. Two words in the same class
  give disjoint directed differences of size $\le2$ with equal sums. Conversely, a collision with the
  common indices deleted gives two such words. I verified this by brute force over **5,743** label
  multisets, with zero and repeated labels allowed, in 14 small groups (section A).
- Energy identity: the arcs of $E_d$ form paths and cycles with no two vertex-disjoint arcs. When
  $2d=0$, arcs come in reverse pairs, so $r(d)\in\{0,2\}$ and $r(r-1)=r$, which sums to exactly $I$.
  When $2d\ne0$, the possible shapes are an arc, a 2-path or a 3-cycle, and
  $r(r-1)=2\cdot\#\{\text{directed 2-paths}\}$. A middle vertex $v$ has at most one pair $\{u,w\}$
  with $a_u+a_w=2a_v$. That pair cannot be involutive, because that would force $a_u=a_w$. Hence
  $P\le2n$. I verified $E=N+I+2P$, $P\le2n$ and Gemini's $|G|+T_2(G)\ge n^2-3n+2$ on **446** random
  admissible sets in 13 groups, including $\mathbb Z_4\times\mathbb F_2^4$, $\mathbb Z_4^3$ and
  $\mathbb F_2^6$ (section B).
- Fourier step: $|\widehat\mu|\le((1+u)/2)^{n/2}$ follows from AM–GM. $F\ge(nu^2-1)/(n-1)$ comes
  from $|S|\ge\operatorname{Re}S$. The comparison of log-derivatives is correct: the left side is
  $\ge n/8$, and the right side decreases in $u$ with value $n/(n/4-1)$ at $u=1/2$. Parseval gives
  $|G|^{-1}\sum F^2=E/N^2$ because $F$ is real. **Minor:** the derivative argument already works for
  $n\ge36$, not just $n\ge40$. A rational grid scan suggests the pointwise inequality holds from
  $n\ge22$, but that is grid evidence only (section E).
- Coefficient 1: odd order gives $I=0$; cyclic gives $I\le2$. Lower bounds come from the parabola
  $(i,i^2)\in\mathbb F_q^2$ and from $(i,g^i-1)\in\mathbb Z_{q-1}\times\mathbb Z_q$, with
  $q\sim n$ prime. I checked both admissibility arguments by hand. The second is a Bose–Chowla/Ruzsa
  Sidon set. Varshamov's Singer modulus $n^2+n+1$ gives the cyclic lower bound classically.
- Coset statement: $I=\sum_jb_j(b_j-1)\le n(\max b_j-1)$. Correct.
- Exact large-$n$ distributions (section C), all satisfying $P_*\le L+(3/4)^{n/2}$ in exact
  rationals:

  | family | $n$ | $\lvert G\rvert$ | $n^2P_*$ | $n^2L$ |
  |---|---|---|---|---|
  | parabola $\mathbb F_{41}^2,\mathbb F_{43}^2,\mathbb F_{47}^2$ | 40, 42, 46 | $q^2$ | 0.952, 0.954, 0.958 | 1.026, 1.024, 1.022 |
  | cyclic $\mathbb Z_{42}\times\mathbb Z_{43}$, $\mathbb Z_{46}\times\mathbb Z_{47}$ | 41, 45 | 1806, 2162 | 0.931, 0.937 | 1.025, 1.023 |
  | random admissible $\mathbb Z_{60000}$, $\mathbb Z_{100003}$ | 40 | — | 0.027, 0.016 | 1.026 |
  | random admissible $\mathbb Z_4\times\mathbb F_2^{11}$, $\mathbb Z_4\times\mathbb F_2^{12}$ | 40 | 8192, 16384 | 0.195, 0.098 | 1.573, 1.537 |
  | Gold set $\{(x,x^3)\}\subset\mathbb F_{64}^2$ (linear) | 63 | 4096 | 0.969 | 2.032 |

  The last row shows that $L$ can sit at about twice the truth when 2-torsion is present. The
  coefficient-2 bound is therefore lossy in that regime. S1 below repairs this.

**Claim 2 (inverse theorem). Verdict: PASS.**
- $|\widehat\mu|\le e^{-D/4}$ uses $(1+\cos\theta)/2\le e^{-(1-\cos\theta)/2}$.
- $\sqrt{2D}$ is the $\ell^2$ norm of $(1-\chi(a_i))$ and is subadditive by
  $1-\chi\psi=(1-\chi)+\chi(1-\psi)$. This gives $D\le16t$ on $4B$. Since $16t<n$, we get
  $F\ge1-2D/(n-1)$.
- $|4B|\le\beta L|G|$ and $|B|\ge(P_*-e^{-t/4})|G|$ give $|4B|<2|B|$, hence $3B=2B$ and
  $H=2B$ is a subgroup. That is the standard small-doubling lemma, and I re-derived it.
- Restricted inversion over $H$ is averaging over $K_0=H^\perp$, with error $\le e^{-t/4}$.
- If some label lies outside $K_0$, toggling it shows every $K_0$-coset has mass $\le1/2$, which
  contradicts the hypothesis. Then $K\subseteq K_0$ and $K^\perp\subseteq B\subseteq H$, so $K_0=K$.
  All steps are correct.
- Sharpness example: the peak halves exactly and coordinate value 2 carries mass 0, so the total
  variation distance from uniform is $\ge1/3$. I verified this exactly at $q=11$ (section D).
- The "$P_*\ge(1/2+\delta)L$" corollary is correct with $t=c_\delta(n-1)$ and $L\ge1/N$.

**Claim 3 ($M_{\rm ab}(n)=(1+o(1))2^n/m_n$, $(1/2-o(1))n^2\le m_n\le(1+o(1))n^2$). Verdict:
PASS.** Take $t=16\log n$.
- If Claim 2 applies, $P_*\le1/|K|+n^{-4}\le1/m_n+n^{-4}$.
- Otherwise, $P_*\le\beta(N+I+4n)/(2N^2)+n^{-4}\le(1+O(\log n/n))/n^2$, using $I\le N$.
- Both bounds are uniform in $G$.

**Dead-ends section.** The four-support example is correct. The statement about punctured
Preparata codes (normalized size $\to2$ on $n=4^k-1$) agrees with the earlier attempts.

**Exposition defects (minor):**
- The admissible-labels restriction is stated as a definition but is never flagged as narrower than
  single-class group codes.
- The Varshamov–Singer cyclic construction ($m=n^2+n+1$) is not credited as the classical source of
  the cyclic lower bound.
- The $n\ge40$ threshold is not optimized.

## Independent verification (my code, exact integer/rational arithmetic)

- `code/referee_syndrome_audit.py`, sections A–E above. Runtime is about 16 min, dominated by
  computing the generated subgroup in $\mathbb Z_{100003}$. All assertions pass.
- `code/referee_min_group_order.py 8`: complete backtracking over **all** abelian groups of each order:

  | $n$ | $1+n+\binom n2$ | $m_n$ | groups attaining $m_n$ | $m_n^{\rm cyc}$ | $m_n$ (not exponent 2) | $n^2/m_n$ |
  |---|---|---|---|---|---|---|
  | 2 | 4 | 4 | $\mathbb Z_4$, $\mathbb Z_2^2$ | 4 | 4 | 1.000 |
  | 3 | 7 | 7 | $\mathbb Z_7$ | 7 | 7 | 1.286 |
  | 4 | 11 | 12 | $\mathbb Z_{12}$, $\mathbb Z_2^2\times\mathbb Z_3$ | 12 | 12 | 1.333 |
  | 5 | 16 | 16 | $\mathbb Z_4\times\mathbb Z_2^2$, $\mathbb Z_2^4$ | 20 | 16 | 1.563 |
  | 6 | 22 | 28 | $\mathbb Z_2^2\times\mathbb Z_7$ | 30 | 28 | 1.286 |
  | 7 | 29 | 43 | $\mathbb Z_{43}$ | 43 | 43 | 1.140 |
  | 8 | 37 | 56 | $\mathbb Z_{56}$, $\mathbb Z_4\times\mathbb Z_2\times\mathbb Z_7$, $\mathbb Z_2^3\times\mathbb Z_7$ | 56 | 56 | 1.143 |

  The cyclic values for $n\le5$ match Gemini's 4, 7, 12, 20. Every hit satisfies
  $|G|(1+1/|2G|)\ge n^2-3n+2$.
- `code/referee_single_class.py`: the scope probe described above.
- These computations check finite instances only. The asymptotic statements rest on the proofs.

## Sharpening

**S1 [proved].** There are $n_0$ and $C$ such that the following holds for all $n\ge n_0$, every
finite abelian $G$, and admissible labels generating $K$:
$$
\frac{\max_s|C_s|}{2^n}\le\max\Big\{\frac{1+C\log n/n}{n^2},\ \frac{1+1/|2K|}{n^2-3n+2}+n^{-4}\Big\}.
$$
*Proof.*
1. Run the target's Claim 3 argument with $t=16\log n$.
2. In the non-Claim-2 case the first term bounds $P_*$, using $I\le N$.
3. In the Claim-2 case, $P_*\le1/|K|+n^{-4}$. The labels are admissible inside $K$, so Gemini's
   inequality (re-verified above) gives $|K|+T_2(K)\ge n^2-3n+2$.
4. The doubling map $K\to K$ has kernel $K[2]$ and image $2K$, so $T_2(K)=|K|/|2K|$. Hence
   $|K|\ge(n^2-3n+2)/(1+1/|2K|)$. $\square$

Consequences [proved]:
- A coefficient $1+\varepsilon$ forces $|2K|\le1/\varepsilon+o(1)$. The labels then lie in at most
  $1/\varepsilon$ cosets of $K[2]$, which recovers and strengthens the target's coset statement.
- Cyclic and odd-order $K$ have $|2K|\ge|K|/2\to\infty$, which recovers coefficient 1.
- A coefficient $>3/2+o(1)$ forces $K=\mathbb F_2^r$. Then $P_*=2^{-r}$ exactly, and admissibility
  is equivalent to $\{0\}\cup\{a_i\}$ being a Sidon set in $\mathbb F_2^r$, that is, a binary linear
  $[n,n-r,\ge5]$ code.
- A coefficient $>4/3+o(1)$ forces $|2K|\le2$, so $K\cong\mathbb Z_4\times\mathbb F_2^k$ or
  $\mathbb F_2^r$.

Therefore $\limsup n^2M_{\rm ab}(n)/2^n\in[1,2]$, and any value above $3/2$ would require Sidon sets
in $\mathbb F_2^r$ of size $\ge(\sqrt{3/2}-o(1))2^{r/2}$ along a subsequence. Nagy's survey
(arXiv:2212.05887v2, §1) says no upper bound significantly better than $\sqrt{2|A|}$ is known, while
constructions in even dimension reach only $\sqrt{|A|}+O(1)$. Czerwinski–Pott (arXiv:2411.12911v3)
give 192 points in $\mathbb F_2^{15}$, a finite-length coefficient of $191^2/2^{15}\approx1.11$. So the
even-order constant is tied to a well-known open problem, and the target's "$m_n$ undetermined" is
the honest status. **What remains open:** whether $\limsup n^2/m_n>1$. The small-$n$ values in the
table are finite-size effects.

**S2 [proved, trivial].** Claim 1 holds for $n\ge36$.

## Primary-source log

| source | version read | used for |
|---|---|---|
| R. R. Varshamov, Doklady 1970 note (English translation on SovietRxiv, item ru-197001.03512) | web translation, summary level, formulas partly garbled | admissibility = Varshamov condition; Singer modulus $n^2+n+1$ for $t=2$ |
| R. R. Varshamov, IEEE T-IT 19(1):92–95, 1973 | **not read** (paywalled); bibliographic data only | — |
| G. P. Nagy, arXiv:2212.05887v2 (Dec 2022) | PDF, §1 and §3 | Sidon sets in $\mathbb F_2^t$ status |
| I. Czerwinski, A. Pott, arXiv:2411.12911v3 (Jan 2026) | abstract page | 192-point Sidon set in $\mathbb F_2^{15}$ |
| Grassl–Shor–Smith–Smolin–Zeng, arXiv:1310.7536v1 = IEEE T-IT 61(4):1879–1886, 2015 | abstract page | single-error only; no $t\ge2$ group codes |
| Juškevičius–Šemetulskis, arXiv:1707.01085; Rao–Yehudayoff (via search) | abstracts | Littlewood–Offord in groups: no sharp-constant Sidon statement found |
| Constantin–Rao 1979; Delsarte–Piret 1981; Kløve 1981 report; McEliece–Rodemich 1980 | **not read** (unavailable via legitimate routes in this session) | — |

Novelty search: queries on two-asymmetric-error Sidon/syndrome class sizes, Halász with sharp
constants in finite abelian groups, and recent (2023–2026) $t$-asymmetric-error bounds. I found no
statement of the largest-class bound with coefficient 1 or of S1. The Fourier/Halász technique and
the $|4B|<2|B|$ subgroup lemma are standard (Tao–Vu §7.2 and Ch. 2), so the novelty is in the
application and the constant, not the method. I could not read the Kløve survey or Delsarte–Piret,
which are the most likely places for a group-code class-size discussion. That is a residual novelty
risk.

## 4-axis IEEE T-IT triage (for a standalone manuscript on Claims 1–3 + S1)

- **Correctness 4/5.** Every step checks, and I found no gap. The score is capped at 4 because no
  Lean formalization exists.
- **Novelty 2/5.**
  - The techniques are Halász/Tao–Vu Fourier anticoncentration plus a standard small-doubling lemma.
  - The group-order barrier is already in the Gemini attempt.
  - Odd-order and cyclic Sidon bounds are classical (Babai–Sós; Erdős–Turán).
  - The new content is the max-class (not average-class) bound with constant exactly 1, and the
    inverse threshold.
- **Significance 2/5.**
  - This is a barrier for one construction family and leaves both bounds on $c_2$ unchanged.
  - Preparata codes already show that the family is suboptimal (coefficient 2 versus $\le1$
    cyclic/odd).
  - The even-order case reduces to the open Sidon problem in $\mathbb F_2^r$ without progress on it.
  - Single-class group codes are not covered.
- **Exposition 3/5.** The text is dense but complete. It needs the scope caveat and the
  Varshamov–Singer credit.

## Strongest case for rejection

The paper proves that a specific additive construction cannot beat a coefficient that the literature
already beats by other means (punctured Preparata, coefficient 2 on a subsequence). The main
inequality is a routine Halász-type Fourier estimate whose only new feature is tracking the constant.
The inverse theorem is a textbook small-doubling argument. The asymptotic optimization over abelian
groups ends by reducing to the minimum group order, whose even-order behavior is the open problem of
large Sidon sets in $\mathbb F_2^r$. The restriction to label sets valid for all classes excludes the
natural Constantin–Rao single-class generalization, which is strictly stronger at $n=6$. The problem's
constant $c_2$ is untouched in both directions.

## Recommendation

**Hold/archive** as a standalone Note or Full Paper, since Novelty and Significance are both below 3.
If a broader manuscript on structural barriers for two-asymmetric-error codes is drafted (for example,
combined with the SDP barrier of the Gemini attempt), it may include:
1. the admissibility equivalence and the energy identity $E=N+I+2P$, $P\le2n$;
2. Claim 1 (with $n\ge36$) and the sharp coefficient 1 for cyclic and odd-order partitions;
3. Claim 2 (inverse theorem) and its sharpness example;
4. Claim 3 and S1 ($n^2P_*\le1+1/|2K|+o(1)$, with coefficients above $3/2$ only from linear codes);
5. the exact $m_n$ table for $n\le8$, labelled as a finite computation.

It must not claim any change to $\underline c_2$ or $\overline c_2$, nor coverage of single-class group
codes. Lean formalization would be required before any manuscript, under the repository's Lean gate.
