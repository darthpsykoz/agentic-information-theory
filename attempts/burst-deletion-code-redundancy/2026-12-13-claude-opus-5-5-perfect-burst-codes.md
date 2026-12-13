---
problem: burst-deletion-code-redundancy
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

Ye and Ge (October 2026) already settle the stated problem: $r_{\le b}(n)\le\log n+c_b$.
I therefore worked on the open related question, the **limiting additive constant**
$\lim_n\,(r_b^{\mathrm{exact}}(n)-\log n)$. The packing bound shows that it is at least $b-1$.

Results:

1. A short self-contained proof that the derivative-VT code
   $$L_a(n)=\Big\{x:\ \textstyle\sum_{i=1}^{n} i\,(x_i\oplus x_{i+1})\equiv a \pmod{2n}\Big\},\qquad x_{n+1}:=0,$$
   is a **perfect** code for one burst of exactly two deletions, for every $n\ge2$ and every $a$.
   That is, its deletion balls partition $\{0,1\}^{n-2}$. The same code also corrects one deletion.
   So $\log(n-3)+1\le r_2^{\mathrm{exact}}(n)\le r_{\le2}(n)\le\log n+1$, and the limiting constant
   is exactly $1=b-1$ for $b=2$, for both models. The bound $\log n+1$ itself is credited to Levenshtein.
   The perfectness statement and the proof are, as far as I can tell, not in the sources I could read.
2. Three structural lemmas for general $b$, all proved:
   - every burst-insertion ball has the same size, $2^{b-1}(n-b+2)$;
   - $b-1$ column-parity-difference bits split every ball into $2^{b-1}$ fibres of size exactly $n-b+2$;
   - inside a fibre the candidates form two chains, each strictly monotone in an explicit statistic.

   Together they reduce "constant $=b-1$" to building a locator with $(1+o(1))\,n$ values that is
   injective on every fibre.
3. Exact small-$n$ optima of $B_b(n)$, $B_{\le b}(n)$ and of the largest perfect code, for $b=2,3,4$.
   Perfect $b$-burst codes exist for every tested length. For $b=3$ ($n\le7$) and $b=4$ ($n\le7$),
   $\{0,1\}^n$ even splits into $2^{b-1}(n-b+2)$ perfect codes. This is a **perfect syndrome**, the
   analogue of the VT partition.

The case $b\ge3$ remains open. Every linear syndrome I tried fails for $b=3$; see Dead ends.
I conjecture that the constant equals $b-1$ for every $b$.

## Approach

The prior attempt (`2026-12-12-codex-scheduled.md`) gets $\log n+b+O(\log b)$ uniformly in $b$.
Its constants are very large, at least $512\log(8000b)$ bits. Against the packing bound
$\log(n-2b+1)+b-1$, the open quantity for fixed $b$ is the additive constant. For $b=1$, VT codes
give constant $0=b-1$, and they are perfect. I asked whether the same holds for $b\ge2$.

The method has three steps:

1. Describe the burst-insertion ball $I_b(y)$ exactly. A code corrects one exact $b$-burst iff
   $|C\cap I_b(y)|\le1$ for every $y$, and it is perfect iff equality holds.
2. Look for syndromes $S:\{0,1\}^n\to\mathbb Z_M$ with $M=|I_b(y)|$ that are injective on every
   ball. Each class of such an $S$ is then a perfect code of average size $2^n/M$, so the
   redundancy is $\log(n-b+2)+b-1$.
3. Compute exact optima to calibrate.

## Claims

Notation: positions are $0,\dots,n-1$ and $m=n-b$. For $y\in\{0,1\}^m$, let
$I_b(y)=\{y_{[0,p)}\,c\,y_{[p,m)}:0\le p\le m,\ c\in\{0,1\}^b\}$. Then $x\in I_b(y)$ iff
$y\in D_b^{\mathrm{burst}}(x)$. Logarithms are base 2.

1. **[proved]** *(Regular insertion balls.)* For all $b\ge1$, $m\ge0$ and $y\in\{0,1\}^m$,
   $|I_b(y)|=2^{b-1}(m+2)$. Each $x\in I_b(y)$ has exactly one **canonical** representation
   $(p,c)$ with $p=m$ or $c_0\ne y_p$. For an alphabet of size $q$ the same proof gives
   $q^b+m(q-1)q^{b-1}$.
2. **[proved]** *(Uniform fibres.)* Let $P_r(x)$ be the parity of the bits of $x$ in positions
   $\equiv r\pmod b$, and let $\pi(x)=(P_r(x)\oplus P_0(x))_{r=1}^{b-1}\in\mathbb F_2^{b-1}$.
   For every $y$, each fibre $\{x\in I_b(y):\pi(x)=\tau\}$ has exactly $m+2$ elements.
   Hence if $g:\{0,1\}^n\to\mathbb Z_L$ is injective on every fibre, then
   $r_b^{\mathrm{exact}}(n)\le b-1+\log L$.
3. **[proved]** *(Two monotone chains.)* Fix a fibre. Write $d\in\{0,1\}^b$ for the deleted content
   indexed by residue class mod $b$; the fibre fixes $d$ up to complement. Let $e\in\{d,\bar d\}$
   and $\tilde e_i=e_{i\bmod b}$. The fibre is the disjoint union of two **types**. The type-$e$
   elements $x^{(p)}$, $p\in\mathcal P_e=\{p<m:\ y_p\ne e_{p\bmod b}\}\cup\{m\}$, satisfy
   $T_e(x^{(p)})=\sum_i i\,(x^{(p)}_i\oplus\tilde e_i)=\mathrm{const}_e+b\cdot\#\{k\ge p:\ y_k\ne\tilde e_k\}$.
   So $T_e$ strictly decreases by exactly $b$ from each element of $\mathcal P_e$ to the next.
4. **[proved]** *(Perfect two-burst code.)* For $n\ge2$, write $z_i=x_i\oplus x_{i+1}$ ($x_n:=0$) and
   $\sigma(x)=\sum_{i=0}^{n-1}(i+1)z_i$. For every $y\in\{0,1\}^{n-2}$ the multiset
   $\{\sigma(x)-\hat\sigma(y):x\in I_2(y)\}$ is exactly $\{0,1,\dots,2n-1\}$, where $\hat\sigma(y)$ is
   the same functional applied to $y$. For every $y\in\{0,1\}^{n-1}$ the values
   $\{\sigma(x)-\hat\sigma(y):x\in I_1(y)\}$ are $n+1$ distinct integers in $[0,2n-1]$.
   Consequently every class $L_a(n)=\{x:\sigma(x)\equiv a\ (\mathrm{mod}\ 2n)\}$ is a perfect code for
   one exact 2-burst, and it also corrects one deletion. Therefore
   $B_{\le2}(n)\ge\max_a|L_a(n)|\ge2^{n-1}/n$.
5. **[proved]** *(Constant for $b=2$.)* For $n\ge4$, $\log(n-3)+1\le r_2^{\mathrm{exact}}(n)\le r_{\le2}(n)\le\log n+1$.
   Hence $\lim_n(r_2^{\mathrm{exact}}(n)-\log n)=\lim_n(r_{\le2}(n)-\log n)=1$.
   This follows from Claim 4 and the packing bound of Schoeny et al., Thm. 4, reproved in the prior
   attempt. Given Levenshtein's $\le\log n+1$ construction as reported by Schoeny et al., this limit
   was in effect already known. What is new here is only the perfectness and the proof.
6. **[proved]** *(Exact small-$n$ values, computer-assisted; daggered entries and all lower bounds only.)* The values in Table 1. Upper bounds on non-daggered entries are numerical solver certificates, not proofs. For every
   entry, an explicit optimal code was found and re-verified by brute force. Upper bounds marked †
   come from an independent exact integer branch-and-bound (`code/mis.c`). The others are HiGHS 0/1
   ILP optima with zero gap. I treat those as solver-certified: they rest on the solver's
   floating-point LP bounds and are not independently re-derived.
7. **[proved]** *(Perfect codes and perfect syndromes exist at small $n$, by exhibited objects.)*
   Perfect exact-$b$ codes exist for $b=3$, $4\le n\le10$, and for $b=4$, $5\le n\le10$; for $b=2$
   they exist for every $n$ by Claim 4. Each exhibited code is checked exactly. Partitions of $\{0,1\}^n$ into $2^{b-1}(n-b+2)$ perfect exact-$b$
   codes (perfect syndromes) exist for $b=3$, $n=4,\dots,7$ and $b=4$, $n=5,6,7$. Each is checked
   exactly: every insertion ball is rainbow.
8. **[proved]** *(No linear perfect syndromes in natural families, $b=3$, small $n$.)* Consider
   syndromes $\sum_i g_i w_i\bmod L$, where $w$ is $x$, its derivative, or its $b$-derivative, with
   or without the $\pi$ bits. No such syndrome is injective on all insertion balls for the parameter
   ranges listed under Dead ends. One example: no $g\in\mathbb Z_{L}^n$ at all works in the
   derivative domain with $\pi$ for $(n,L)=(5,4),(5,5),(5,6),(5,7),(6,5),(6,6)$.
9. **[conjectural]** For every $b\ge1$, $\lim_n(r_b^{\mathrm{exact}}(n)-\log n)=b-1$. More strongly,
   perfect syndromes with $2^{b-1}(n-b+2)$ classes exist for all $n\ge b$. For $b=1,2$ both
   statements hold (VT; Claim 4).

## Details

### Claim 1

Let $x=y_{[0,p)}cy_{[p,m)}$ with $p<m$ and $c_0=y_p$. Shifting the window one step right
represents the same word: $x=y_{[0,p+1)}c'y_{[p+1,m)}$ with $c'=(c_1,\dots,c_{b-1},y_p)$.
Iterating, every $x\in I_b(y)$ has a canonical representation.

It is unique. Suppose $(p,c)$ and $(p',c')$ with $p<p'$ represent the same $x$. Position $p$
gives $x_p=c_0$ from the first and $x_p=y_p$ from the second. So $c_0=y_p$, and $(p,c)$ is not
canonical.

Counting: $m$ positions $p<m$ with $2^{b-1}$ admissible $c$ each, plus $2^b$ at $p=m$. This gives
$2^{b-1}(m+2)$; over $q$ letters, $m(q-1)q^{b-1}+q^b$. $\square$

### Claim 2

Insert $c$ at $p$. The symbol $c_j$ lands at position $p+j$, so residue class $r$ receives
$d_r:=c_{(r-p)\bmod b}$, and all later symbols keep their residue. Hence $P_r(x)=P_r(y)\oplus d_r$
and $\pi(x)=\pi(y)\oplus(d_r\oplus d_0)_r$.

Fix the target fibre value $\tau$. This fixes $d$ up to complement.
- For $p<m$, canonicity requires $c_0=d_{p\bmod b}\ne y_p$. Exactly one of $d,\bar d$ satisfies it.
- At $p=m$ both are canonical.

By Claim 1 the representations are distinct, so the fibre has $m+2$ elements. If $g$ is injective
on fibres, then the pair $(\pi,g)$ takes $2^{b-1}L$ values and separates every insertion ball. So
each class is a code, and the largest class has at least $2^{n-b+1}/L$ words. $\square$

### Claim 3

Let $u=x\oplus\tilde e$ and $y'_k=y_k\oplus\tilde e_k$. The residues are aligned after the
insertion, so $u^{(p)}=y'_{[0,p)}\,0^b\,y'_{[p,m)}$. Hence
$$T_e(x^{(p)})=\sum_iiu_i=\sum_kky'_k+b\,\#\{k\ge p:y'_k=1\}.$$
Canonical type-$e$ positions are exactly those with $y'_p=1$, together with $m$. Between two
consecutive ones the count drops by exactly one. $\square$

Interpretation: after XOR-ing with the periodic pattern $\tilde e$, a type-$e$ burst insertion is
the insertion of $0^b$. This is the VT picture.

The obstruction is that $T_e=\mathrm{const}+\sum_r(-1)^{e_r}V_r$ with $V_r=\sum_{i\equiv r}ix_i$.
The sign pattern depends on the unknown burst. An encoder would need $\sum_r\pm V_r$ for all
$2^{b-1}$ sign patterns, which costs about $2^{b-1}\log n$ bits. For $b=1$ there is one pattern;
for $b=2$ the derivative transform below removes the problem.

### Claim 4

Let $s$ be the derivative of $y$: $s_i=y_i\oplus y_{i+1}$ and $s_{m-1}=y_{m-1}$.
Set $s_{-1}:=1$ as a virtual convention. Let $R_p=\#\{i\ge p:s_i=1\}$ and
$\hat\sigma(y)=\sum_{i<m}(i+1)s_i$.

**Two-burst, $m=n-2$.** Take the canonical $(p,c)$ from Claim 1.

- **$p<m$** (so $c_0=\bar y_p$). The derivative $z$ of $x$ is formed as follows:
  - $z_{p-1}=y_{p-1}\oplus c_0=s_{p-1}\oplus1$, a flip of weight $p$ (vacuous for $p=0$);
  - $z_p=c_0\oplus c_1$ and $z_{p+1}=c_1\oplus y_p$. These sum to 1, so exactly one of them is 1,
    at offset $j\in\{0,1\}$;
  - $z_{i+2}=s_i$ for $i\ge p$.

  Hence
  $$\Delta:=\sigma(x)-\hat\sigma(y)=\pm p+(p+1+j)+2R_p=2K_p+1+j,$$
  where $K_p=R_p$ if $s_{p-1}=1$ and $K_p=p+R_p$ if $s_{p-1}=0$.
- **$p=m$.** Here $z_{m-1}=s_{m-1}\oplus c_0$, $z_m=c_0\oplus c_1$ and $z_{m+1}=c_1$.
  - For $c_0=0$ the two words give $\Delta=0$ ($c_1=0$) and $\Delta=(m+1)+(m+2)=2n-1$ ($c_1=1$).
  - For $c_0=1$, $\Delta=2K_m+1+j$ by the same formula, with $R_m=0$.

  When $m=0$ the flip is vacuous, and the formula still holds with $s_{-1}=1$.

So the $2n$ values are $0$, $2n-1$, and $2K_p+1+j$ for $p\in[0,m]$ and $j\in\{0,1\}$.
The $K_p$ are $m+1$ distinct integers in $[0,m]$, hence exactly $[0,m]$:

- On $B=\{p:s_{p-1}=1\}$ (this includes $p=0$): if $p<p'$ then
  $R_p\ge R_{p'}+s_{p'-1}=R_{p'}+1$. So the $K$ values are distinct and lie in $[0,\mathrm{wt}(s)]$.
- On $A=\{p\ge1:s_{p-1}=0\}$: if $p<p'$ then
  $(p'+R_{p'})-(p+R_p)=\#\{\text{zeros of }s\text{ in }[p,p')\}\ge1$, because $s_{p'-1}=0$.
  Also $p+R_p=\#\text{zeros}(s_{[0,p)})+\mathrm{wt}(s)\ge\mathrm{wt}(s)+1$, and
  $p+R_p\le p+(m-p)=m$.

So $\Delta$ runs over $\{0,\dots,2n-1\}$ exactly once. Each residue class mod $2n$ meets every
$I_2(y)$ exactly once.

**Single deletion, $m=n-1$.** The same computation, with one inserted symbol, gives these values:
- $\Delta=0$ at $p=m$, $c=0$;
- $\Delta=1+R_p$ on $B$;
- $\Delta=2p+1+R_p$ on $A$, with $p\le m$.

They are distinct:
- On $B$, $R$ strictly decreases.
- On $A$, the value strictly increases, since the step is $2(p'-p)-\#\text{ones}\ge p'-p$.
- The two ranges are separated: $2p+1+R_p\ge2(\#\text{ones}(s_{[0,p)})+1)+1+R_p>1+\mathrm{wt}(s)$.
- All values are at most $p+m+1\le2n-1$.

Hence they are distinct mod $2n$. $\square$

Outputs of different lengths are told apart by their length, so $L_a(n)$ corrects a burst of
**at most** two deletions.

### Claim 5

Schoeny et al. (Thm. 4) give $|C|\le(2^{n-b+1}-2^b)/(n-2b+1)$ for $n\ge2b$. For $b=2$ this gives
$r_2^{\mathrm{exact}}(n)\ge\log(n-3)+1$. Claim 4 gives $r_{\le2}(n)\le n-\log(2^n/2n)=\log n+1$.

### Claim 6: Table 1

Exact maxima. "perf" is the largest **perfect** exact-$b$ code. SWGY is
$\lfloor(2^{n-b+1}-2^b)/(n-2b+1)\rfloor$ for $n\ge2b$, otherwise the trivial $2^{n-b}$. "VT-type" is
$\max_a|L_a(n)|$ (only for $b=2$). Daggers mark values also certified by the exact branch-and-bound.

| b | n | $B_b(n)$ | $B_{\le b}(n)$ | perf | SWGY bound | VT-type |
|---|---|---|---|---|---|---|
| 2 | 3 | 2† | 2† | 2 | 2 | 2 |
| 2 | 4 | 4† | 3† | 4 | 4 | 2 |
| 2 | 5 | 4† | 4† | 4 | 6 | 4 |
| 2 | 6 | 8† | 6† | 8 | 9 | 6 |
| 2 | 7 | 13† | 10† | 13 | 15 | 10 |
| 2 | 8 | 20† | 17† | 18 | 24 | 16 |
| 2 | 9 | 32 | 30 | 31 | 42 | 30 |
| 2 | 10 | [54,59] | [52,57] | [52,59] | 72 | 52 |
| 3 | 4 | 2† | 2† | 2 | 2 |  |
| 3 | 5 | 4† | 4† | 4 | 4 |  |
| 3 | 6 | 8† | 5† | 8 | 8 |  |
| 3 | 7 | 8† | 8† | 8 | 12 |  |
| 3 | 8 | 16† | 12† | 16 | 18 |  |
| 3 | 9 | 24 | 18 | 24 | 30 |  |
| 3 | 10 | 40 | [29,36] | 40 | 49 |  |
| 4 | 5 | 2† | 2† | 2 | 2 |  |
| 4 | 6 | 4† | 4† | 4 | 4 |  |
| 4 | 7 | 8† | 5† | 8 | 8 |  |
| 4 | 8 | 16† | 9† | 16 | 16 |  |
| 4 | 9 | 16† | 13† | 16 | 24 |  |
| 4 | 10 | 32 | [20,24] | 32 | 37 |  |

How to read the table:
- An interval $[\ell,u]$ means the 400 s ILP time limit was hit. $\ell$ is the best code found,
  or $\max_a|L_a(10)|=52$ from Claim 4 where that is larger. $u$ is the solver's dual bound.
- $B_2(8)=20$ was also certified by `mis.c` run with target 20, which proves that no code of size 21
  exists. That run is not in the batch log; reproduce it with `./mis 8 2 0 20`.
- For $n\le2b$ the exact-$b$ values equal the trivial bound $2^{n-b}$. For example, for $n=2b$ the
  $2^b$ words $uu$ are optimal, since every deletion of $b$ consecutive symbols from $uu$ leaves $u$.

Observations, labelled **[heuristic]** because they are small-$n$ only:

- For $b=3,4$ in this range, the optimum is always attained by a perfect code.
- For $b=2$ it is not: perf $=18<20=B_2(8)$ at $n=8$, and $31<32$ at $n=9$.
- The variable-length requirement is costly at these lengths: $B_{\le3}(9)=18$ against $B_3(9)=24$.
- $B_{\le2}(9)=30=\max_a|L_a(9)|$, so the VT-type code is optimal there.

### Claim 7

The objects were found by HiGHS: perfect codes by exact cover in `code/exact_tables.py` (mode
`perfect`), partitions by 0/1 feasibility in `code/perfect_syndromes.py`. Every found object is
then re-checked by brute force:
- every $y\in\{0,1\}^{n-b}$ lies in exactly one deletion ball;
- for the partitions, every $I_b(y)$ receives all $2^{b-1}(n-b+2)$ colours (`code/check_colorings.py`).

Existence rests only on these exhibited objects. The solver is used only to find them.

The stored colourings are `code/coloring_b{3,4}_n*.txt`. Each file lists the colour of
$x=0,\dots,2^n-1$, with $x$ read as a bit string, MSB first. For $b=3$, $n=8$ the feasibility ILP
hit its 600 s limit without a decision.

### Claim 8

See Dead ends. The scripts are `code/deadend_*.py`; each check is an exact integer computation
over all candidate weight vectors in the stated range.

## Verification

All checks are exact (integer arithmetic) unless they are labelled as solver results.

- `code/ball_lemmas.py` verifies Claims 1–3 by brute force for $b\le4$ and $m\le9-b$, covering
  every $y$, every fibre and both chains.
- `code/vt_derivative_b2.py` verifies Claim 4 for $2\le n\le14$:
  - the $\Delta$-set of every $I_2(y)$ is exactly $\{0,\dots,2n-1\}$;
  - every class $L_a(n)$ also corrects one deletion.

  It also prints the class sizes. $\max_a|L_a(n)|$ for $n=3..14$ is
  2, 2, 4, 6, 10, 16, 30, 52, 94, 172, 316, 586.
- `code/exact_tables.py` (HiGHS 1.16, 0/1 ILP, 400 s per instance) produced Table 1. The ILP has one clique
  constraint per insertion ball. This is exact because every confusable pair lies in a common
  insertion ball. Every returned code is re-verified in pure Python, and perfect codes are also
  checked for exact coverage. Results are in `code/exact_tables_results.jsonl`.
- `code/mis.c` is an independent integer maximum-clique branch-and-bound on the complement of the
  confusion graph. It confirmed the daggered entries. Its outputs are in `code/mis_crosscheck.txt`; the batch driver is `code/run_mis.sh`, with a 300 s cap per instance.
- `code/check_colorings.py` re-verifies the stored perfect syndromes.
- `code/prior_attempt_check.py` is the prior attempt's script, verbatim.
- I re-ran the prior attempt's own Python check and got the same output: `2 10 4 25920`,
  `3 7 3 33696`.

What this does **not** establish: anything asymptotic for $b\ge3$. The small-$n$ existence of
perfect syndromes is evidence for Claim 9, not a proof.

## Check of the prior attempt (`2026-12-12-codex-scheduled.md`)

I re-derived these parts and found **no error**:
- the window/period argument for mismatches (both directions);
- the spacing of marks greater than $2b$;
- the confinement of marks in $[p,r+s)$ to two short intervals;
- the degree bound $2bJ^2$ for the block graph (column sums fix the $s\le b$ free positions,
  including the overlapping case);
- the insertion/deletion equivalence (the "between 1 and $s$" phrasing is right; in the disjoint
  case the block has length exactly $s$);
- the converse: its ball-size formula, $D(y)\le D(x)$ by the triangle inequality, the integral
  identity $\mathbb E[1/(1+\mathrm{Bin}(N,\rho))]=(1-q^{-(N+1)})/(\rho(N+1))$, and the
  $n\ge4b$ estimate.

Two remarks, not errors:
1. The $O(\log(b+1))$ term carries very large constants: $F^{512}$ with $F\approx8000b$, plus
   $(P')^4$. So for fixed small $b$ the construction is far from the additive constant $b-1$.
2. It does not address the limit constant, which is the question this attempt targets.

I did not re-verify the full marker-recovery case analysis (Proposition-VI.1-style counting) line
by line. Its status remains as that attempt labels it.

## Dead ends

1. **Linear syndromes mod $2^{b-1}(n-b+2)$ in the $x$-domain.**
   - $b=2$: no $w\in\mathbb Z_{2n}^n$ works for $n=4,5$ (cyclic group).
   - $b=2$, $n=4$: no $w$ over $\mathbb Z_4\times\mathbb Z_2$ or $\mathbb Z_2^3$ works.
   - $b=3$, $n=5$: nothing over $\mathbb Z_4^2$ or $\mathbb Z_2^2\times\mathbb Z_4$.

   This is what pushed me to the derivative domain, where $b=2$ works (Claim 4).
2. **$\pi$ bits plus a plain VT locator** $\sum(i+1)x_i$ or $\sum(\lfloor i/b\rfloor+1)x_i$. These
   collide already as integers, before any reduction mod $L$, for all $b=2,3,4$ and $n\le12$.
   Reason: Claim 3, because the step signs $\pm b$ depend on the residue.
3. **Generalizing the derivative-VT code to $b=3$.**
   - $\sum(i+1)(x\cdot h(D))_i$ for every $h$ of degree at most $b+1$ with $h_0=h_{\deg}=1$, in
     forward and backward conventions, with and without $\pi$: no modulus works for $b=3$,
     $7\le n\le10$.
   - Block-periodic weights $g_i=A\lfloor i/b\rfloor+\varphi(i\bmod b)$, and also
     $g_i=\alpha i+\varphi(i\bmod b)$, over $x$, $z$ and the $b$-derivative: none works at the
     perfect modulus for $b=3$, $n=5$ (no $\pi$, $L=16$), nor with $\pi$ at $L=m+2$ for $n=6,7$
     and $L=m+3$ for $n=6$. The $\alpha i+\varphi$ family also fails with $\pi$ for $n=5..8$ and
     all $L\le2n$.
   - Fully general $g$ in the derivative domain with $\pi$ is listed in Claim 8.

   The precise obstruction: in the derivative domain a burst insertion at an interior position flips
   $s_{p-1}$ and inserts an odd-weight block $w$ of length $b$. For $b=2$ every such $w$ has weight
   1, which gives the clean ladder $2K+1+j$. For $b\ge3$, weight-3 blocks (such as $111$) add $3p$
   where weight-1 blocks add $p$. That breaks the ladder for any position-linear weighting.
   Perfect syndromes do exist at these sizes (Claim 7), so they must be nonlinear, or linear in
   some other representation.
4. **Rows plus Schoeny-style localisation** (VT on row 0, then one combined local syndrome for the
   other rows). Counting gives about $\log n+b-1+\log\ell$, where $\ell$ is the run-length cap of
   row 0. With $\ell\approx\log n$ this is $\log n+b-1+\log\log n$. That is worse than
   Sun–Lu–Zhang–Ge for fixed $b$, so I abandoned it.
5. **Packing via a nibble argument.** The deletion-ball hypergraph is $M$-regular
   ($M=|I_b|$, Claim 1) with $O(1)$ codegrees. But the edge sizes grow like $n/2\sim M/2^b$, so the
   Pippenger–Spencer-type theorems I know do not give a $(1-o(1))$-perfect matching.

## Novelty check

Searches (2026-12-13):
- "codes correcting a burst of exactly b deletions redundancy log n + b optimal constant";
- "single burst of deletions code redundancy log n + b constant optimal 2024 2025 Sun Ge";
- "perfect codes burst of two deletions Levenshtein adjacent".

Sources read (abstracts or full text):
- Schoeny–Wachter-Zeh–Gabrys–Yaakobi, arXiv:1602.06820 (ar5iv). Levenshtein's $b=2$ code is
  credited with redundancy at most $1+\log n$; their Thm. 4 is the packing bound; Open Problem 1
  asks to close the gap. No perfectness statement.
- Lenz–Polyanskii, arXiv:2001.06641 (full text). Its footnote defines "optimal" as a ratio tending
  to 1. It gives no additive constants.
- Sun–Lu–Zhang–Ge, arXiv:2403.11750 (abstract): $\log n+O(1)$, constant unspecified.
- Ye–Ge, arXiv:2610.05696 (abstract): $\log n+O_{q,t}(1)$ for at most $t$.
- Wang–Kong–Yaakobi–Duman, arXiv:2606.01245 (abstract): multiple bursts, bounds only.

I could **not** access Levenshtein's 1967/1970 papers. $L_a(n)$ may well be his construction, so
I claim no novelty for the bound $r_{\le2}(n)\le\log n+1$.

As far as I could find, these are not in the sources above:
- the perfectness of $L_a(n)$ for exact 2-bursts, and the explicit ladder proof;
- the uniform-fibre lemma (Claim 2);
- the two-chain description (Claim 3);
- the small-$n$ tables and the existence of perfect syndromes for $b=3,4$.

The insertion-ball size (Claim 1) is probably known from the sequence-reconstruction literature
(Sun–Xi–Ge), but I did not verify that.

## What remains open

- For $b\ge3$: is $\lim(r_b^{\mathrm{exact}}(n)-\log n)=b-1$? Claim 2 reduces this to a fibre locator
  with $(1+o(1))\,n$ values.
- Do perfect syndromes exist for all $n$?
- The same questions for $r_{\le b}$, and whether the variable-length model costs anything
  asymptotically. For $b=2$ it does not (Claim 4).

Paper-worthiness: Claim 4 plus Claims 1–3 make a short note at best. The $b=2$ bound is classical.
A full paper would need Claim 9 for $b=3$ at least.

## References

- Prior attempt: `attempts/burst-deletion-code-redundancy/2026-12-12-codex-scheduled.md`. Checked
  above, and its verification script re-run.
- C. Schoeny, A. Wachter-Zeh, R. Gabrys, E. Yaakobi, "Codes correcting a burst of deletions or insertions," IEEE Trans. Inf. Theory 63(4), 2017; arXiv:1602.06820 (Thm. 4; Sec. VI on Levenshtein's $b=2$ code).
- V. I. Levenshtein, "Asymptotically optimum binary code with correction for losses of one or two adjacent bits," Problemy Kibernetiki 19, 1967 (Engl. Systems Theory Research, 1970). Not accessed; cited via Schoeny et al.
- A. Lenz, N. Polyanskii, "Optimal codes correcting a burst of deletions of variable length," ISIT 2020; arXiv:2001.06641.
- Y. Sun, Z. Lu, Y. Zhang, G. Ge, "Asymptotically optimal codes for $(t,s)$-burst error," IEEE Trans. Inf. Theory (accepted 2025); arXiv:2403.11750.
- Z. Ye, G. Ge, "Substring edit correcting codes and optimal single burst-deletion correcting codes," arXiv:2610.05696v1, Oct. 2026.
- C. Wang, X. Kong, E. Yaakobi, T. M. Duman, "Bounds on multiple $b$-burst deletion-correcting codes," arXiv:2606.01245, 2026.
- Code: `attempts/burst-deletion-code-redundancy/code/`. Usage is in each script's docstring or argv parsing. `common.py` is shared.
