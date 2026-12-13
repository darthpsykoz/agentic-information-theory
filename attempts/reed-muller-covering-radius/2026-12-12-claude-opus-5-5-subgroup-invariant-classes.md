---
problem: reed-muller-covering-radius
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: dead-end
status: unverified
---

## Summary

I tested whether Patterson–Wiedemann-type symmetry can raise the lower bound
$\rho(1,11)\ge 996$. I looked at the classes of 11-variable functions that are
invariant under a multiplicative subgroup $H$ of $\mathbb F_{2^{11}}^*$
($2047=23\cdot 89$). Those invariant under the order-89 subgroup have
nonlinearity at most 980 (proved). Adding Frobenius invariance to the order-23
subgroup gives at most 981 (exhaustive). The order-23 class is Kavut's
$(89,23)$ class, which reaches 996 (Des. Codes Cryptogr. 2024). For that class
I reduce "nonlinearity $\ge 997$" to an exact 89-variable 0/1 feasibility
problem with explicit congruences. Equivalently, I need a $\pm1$ sequence of length 89 whose correlations with a fixed sparse ternary sequence all lie in $[-7,5]$. That decision problem is still open: HiGHS (MILP), CP-SAT, simulated annealing and tabu search all failed to settle it in my budget. Annealing and tabu search did not even rediscover the known 996 functions, so they give no evidence either way about 997. The obstruction is recorded precisely below.
The interval $996\le\rho(1,11)\le1000$ is unchanged.

## Approach

Patterson and Wiedemann beat the bent-concatenation bound at $n=15$ by
searching functions invariant under a large subgroup of $\mathbb F_{2^{15}}^*$
and under Frobenius. For prime $n=11$ the only proper nontrivial subgroups are
those of order 23 and 89, and there are no subfields. Invariance makes the
Walsh spectrum constant on cosets. The spectrum is then a small integer matrix
(Gauss periods) applied to a sign vector. Exact congruences on that matrix
leave a short list of possible nonlinearities, and the decisive one (997) can
be posed as a mixed-integer feasibility problem.

Notation: $g$ is a root of the primitive polynomial $x^{11}+x^2+1$, and
$W(a)=\sum_x(-1)^{f(x)+\mathrm{Tr}(ax)}$. The trace form is a nondegenerate
bilinear form, so $\mathrm{nl}(f)=1024-\max_a|W(a)|/2$. For $H$ of order $d$
and index $c=2047/d$, let $C_j=g^jH$ ($0\le j<c$), $s_j=(-1)^{f(C_j)}$,
$s_0'=(-1)^{f(0)}$, $\sigma=\sum_j s_j$, and
$\eta(i)=\sum_{x\in C_i}(-1)^{\mathrm{Tr}(x)}$ (Gauss periods).

## Claims

1. **[proved]** (W(0) obstruction.) Let $f$ on $\mathbb F_{2^n}$ be invariant
   under a subgroup $H\le\mathbb F_{2^n}^*$ of order $d$. Then
   $|W(0)|\ge d-1$, so $\mathrm{nl}(f)\le 2^{n-1}-(d-1)/2$. In particular, for
   $n=11$, $d=89$, every such $f$ has $\mathrm{nl}(f)\le 980<992$. This is
   essentially the "distance to the constants" bound used by
   Kavut–Maitra–Özbudak (2018) and Kavut (2024). I record it only because it
   disposes of the order-89 class immediately. Sanity check: for the
   Patterson–Wiedemann functions ($n=15$, $d=217$) it gives
   $\max|W|\ge216$, i.e. $\mathrm{nl}\le16276$, which is exactly their value.
2. **[proved]** (exhaustive, 1024 functions) Among functions invariant under
   the order-23 subgroup and under Frobenius $x\mapsto x^2$, the maximum
   nonlinearity is 981. Kavut (WCC 2022) reported only that these
   idempotents do not exceed 992.
3. **[proved]** (Spectral structure of the $(89,23)$ class.) Let $f$ be
   invariant under $H=\langle g^{89}\rangle$ ($d=23$, $c=89$). Then:
   (a) $W(0)=s_0'+23\sigma$ and $W(a)=s_0'+\sum_j s_j\eta(i+j)$ for
   $a\in C_i$. The Gauss periods take the values $\eta\in\{-9,-1,7\}$ with
   multiplicities $11,56,22$.
   (b) $W(a)\equiv s_0'-\sigma+8\pmod{16}$ for every $a\ne0$.
   (c) If $\mathrm{nl}(f)>992$, then after complementing $f$ so that
   $f(0)=0$, either $\sigma=1$ and $W(a)\in 8(2\mathbb Z+1)$ (so
   $\mathrm{nl}\in\{996\}$ among values $>992$), or $\sigma=-1$ and
   $W(a)\in 2+8(2\mathbb Z+1)$ (so $\mathrm{nl}\in\{995,997\}$ among values
   $>992$). Hence the only nonlinearities above the bent-concatenation bound
   that the class can have are 995, 996 and 997. Kavut (WCC 2022) states the
   same list without proof details.
   (d) Nonlinearity $\ge997$ holds iff the case $\sigma=-1$ has all
   $|W(a)|\le54$. Equivalently, there is a 0/1 vector $b\in\{0,1\}^{89}$ with
   $b_0=1$, $\sum b_j=45$, and
   $1+\sum_j(1-2b_j)\eta(i+j)\in\{-54,-38,-22,-6,10,26,42\}$ for all
   $i\in\mathbb Z/89$.
   (e) (Sparse form.) Write $\eta=-1+8t$, so $t\in\{-1,0,1\}^{89}$ with
   22 entries $+1$, 11 entries $-1$, $t_0=0$, and $t$ constant on the
   cosets of $\langle2\rangle\le(\mathbb Z/89)^*$ (cyclotomic classes of
   order 8). Put $R_i=\sum_j t_{i+j}s_j$, an odd sum of 33 signs. Then
   $W_i=1-\sigma+8R_i$, and
   $\sum_iR_i=-11$ in the case $\sigma=-1$ (from $\sum_aW(a)=2^{11}(-1)^{f(0)}$).
   Therefore: nonlinearity $\ge997$ in the class iff some $s\in\{\pm1\}^{89}$
   with $\sum s_j=-1$ has $R_i\in[-7,5]$ for all $i$; nonlinearity 996 with
   $\sigma=1$ iff some $s$ with $\sum s_j=1$ has all $R_i\in[-7,7]$. The
   symmetry group of the problem is $\{j\mapsto cj+e: c\in\langle2\rangle,
   e\in\mathbb Z/89\}$, of order 979. The sequence $t$ is in
   `t89.txt`.
4. **[proved]** (Check of the published examples.) The 13 truth tables that
   Kavut publishes for $n=11$ (GitHub `Selcuk-kripto/modifiedPW`,
   `TTs11.txt`) all have nonlinearity 996 by direct FWHT. All are invariant
   under $\langle g^{89}\rangle$ in the same field representation, and all
   lie in the case $\sigma=1$ of Claim 3(c), as that claim predicts.
5. **[proved]** (Structure of the known solutions.) Kavut's 13 vectors fall
   into 11 orbits under the order-979 symmetry group. None has a nontrivial
   stabiliser even in the full affine group $AGL(1,89)$. Their $R$-profiles
   are concentrated at the extremes: for the first three, the number of rows
   with $|R_i|=7$ is 42, 45 and 44 out of 89. So the 996 functions are
   "almost two-valued" at the boundary of the window. No sub-symmetry
   reduces the search.
6. **[heuristic]** Deciding 997 in the $(89,23)$ class (Claim 3(e)) needs an
   exact search that uses the cyclotomic structure of $t$. Generic MILP,
   CP-SAT and local search are too weak at this size (evidence in Dead
   ends). An argument from Parseval and moments alone cannot decide it
   (Dead ends).

## Details

**1.** Here $\mathbb F_{2^n}^*$ is the disjoint union of $c=(2^n-1)/d$ cosets,
and $f$ is constant on each. So $W(0)=s_0'+d\sigma$ with $\sigma$ a sum of $c$
signs. Since $c$ divides the odd number $2^n-1$, $c$ is odd, so $\sigma$ is odd
and $|W(0)|\ge d|\sigma|-1\ge d-1$. For $n=11$, $d=89$:
$\max|W|\ge88$, so $\mathrm{nl}\le1024-44=980$.

**2.** The coset $C_j$ maps to $C_{2j \bmod 89}$ under Frobenius. Since $2$
has order 11 modulo 89, the orbits on $\mathbb Z/89$ are $\{0\}$ and 8 orbits
of size 11. With $f(0)$ this gives 10 free bits. `frob23.py` enumerates all
1024 functions and evaluates the coset formula of Claim 3(a). The histogram of
$\max|W|$ starts at $86$ (46 functions), so the maximum nonlinearity is
$1024-43=981$.

**3.** (a) Replacing $x$ by $hx$ ($h\in H$) in $W(a)$ shows $W$ is constant on
cosets. Split the sum over $\{0\}$ and the cosets $C_j$. Then
$\sum_{x\in C_j}(-1)^{\mathrm{Tr}(g^ix)}=\eta(i+j)$, since
$g^iC_j=C_{i+j}$. The value list of $\eta$ is computed (`gf.py 23`).
(b) Write $\eta=-1+8t$ with $t\in\{-1,0,1\}$. Then $t\neq0$ at exactly
$11+22=33$ indices. So
$W(a)=s_0'-\sigma+8\sum_j t_{i+j}s_j$, and the last sum has 33 terms $\pm1$,
so it is odd.
(c) After complementing ($W\mapsto -W$) take $s_0'=1$. Then
$|W(0)|=|1+23\sigma|\le 62$ (needed for $\mathrm{nl}>992$) forces
$\sigma=\pm1$, since $\sigma$ is odd and $|1\pm69|>62$. Then $u:=1-\sigma\in\{0,2\}$, and (b)
gives $W(a)\in u+8+16\mathbb Z$. For $u=0$ the admissible $|W|$ below 64 are
$8,24,40,56$. Parseval excludes $\max|W|\le40$: the mean of $W^2$ over the
2047 nonzero $a$ is $(2^{22}-24^2)/2047>2048>40^2$. So $\max|W|=56$ and
$\mathrm{nl}=996$. For $u=2$ the admissible values with $|W|<64$ are
$-54,-38,-22,-6,10,26,42,58$. Parseval rules out $\max|W|\le42$ in the same
way, so $\max|W|\in\{54,58\}$ and $\mathrm{nl}\in\{997,995\}$.
(d) This restates (c) with $b_j=f(C_j)$. The normalization $b_0=1$ is without
loss of generality: replacing $f(x)$ by $f(g^kx)$ shifts coset indices by $k$
and only permutes the Walsh values. $\sum b_j=45$ is $\sigma=-1$.

**4.** `check_kavut.py` (output reproduced in Verification). It also confirms
that Kavut's `ADK11.txt` is the power table of $g$ for $x^{11}+x^2+1$, so the
field representations agree.

**3(e).** Substitute $\eta=-1+8t$ into 3(a): $W_i=s_0'-\sigma+8R_i$ with
$s_0'=1$. For $\sigma=-1$, $|W_i|\le54$ and $W_i=2+8R_i$ give
$R_i\in[-7,5]$. For $\sigma=1$, $|W_i|\le56$ gives $R_i\in[-7,7]$.
Next, $\sum_{a}W(a)=2^{11}(-1)^{f(0)}=2048$ and $W(0)=1+23\sigma$. Hence
$23\sum_iW_i=2048-W(0)$. For $\sigma=-1$ this gives $\sum W_i=90$, so
$\sum R_i=(90-178)/8=-11$. Multiplying $x$ by $g$ shifts indices. Frobenius
gives $s_j\mapsto s_{2j}$ and $R_i\mapsto R_{2i}$, because $t_{2x}=t_x$.
Both are checked in `sparse_model.py` (the Hankel identity
$S_{ij}=\eta(i+j)$ is asserted there). The operator
$H=(\eta(i+j))_{i,j}$ satisfies $H^2=2048I-23J$. This follows because the
nonzero Fourier coefficients of $\eta$ are Gauss sums of absolute value
$2^{11/2}$ and $\sum\eta=-1$. It is the inverse Walsh transform in this
class.

**5.** `kavut_structure.py`.

## Verification

- All code is in `attempts/reed-muller-covering-radius/claude-opus-5-5-subgroup-search/`:
  - `gf.py`: field arithmetic, Gauss-period matrices, FWHT.
  - `mkmat.py`: orbit Walsh matrices `A_sub23.txt` ($90\times90$),
    `A_sub23f.txt`, `A_rsbf.txt`. Each passes a Parseval check.
  - `frob23.py`: Claim 2.
  - `check_kavut.py`: Claim 4.
  - `milp2.py`, `cpsat.py`, `sparse_model.py`, `tabu.c`: the 997 decision
    attempts.
  - `kavut_structure.py`: Claim 5.
  - `sa.c`: the annealer of the dead end below.
  - `A_sub23.txt` is produced by `python3 mkmat.py sub23` and `t89.txt` from
    row 0 of `gauss_matrix(23)` via $t=(\eta+1)/8$. Run everything from that
    directory. The C files build with `cc -O2`.
- The congruence of Claim 3(b) was also checked on 20000 random sign vectors
  against the matrix `A_sub23.txt`.
- Claim 4 output (abridged): all 13 functions give `FWHT nl = 996 |
  H23-invariant: True | f(0) = 0 | sigma = 1 | u = 0`.
- Attempts at the 997 decision (all on this laptop, shared with other jobs;
  no solution found, no infeasibility proof):
  - `milp2.py u2 2400 -54 54` (HiGHS 1.x, dense rows with integer Walsh
    variables). Stopped by me after 300 s of solver time: 1.39M nodes, no
    incumbent, explored fraction reported as 0.00%.
  - Calibration on the feasible case: `milp2.py u0 100` explored 12.5% of the
    tree in 100 s without finding any of the known 996 solutions.
  - `cpsat.py u0 45 2` (dense) and `sparse_model.py cpsat u0 -7 7 50 2`
    (sparse; OR-tools 9.15) both returned UNKNOWN on the feasible 996 case
    within their limits.
  - `tabu.c` (`./tabu t89.txt 1 -7 7 20 20000 10 1`, swap moves preserving
    $\sigma$) found no 996 solution: best cost 8 over 20 restarts.
  So none of these generic methods can be trusted to report 997 if it
  exists.
- No Lean formalization: the catalog has no frozen statement for this problem
  (`lean_status: pending`). Claims 2 and 4 are finite computations that could
  be formalized, but they do not bear on the open interval.

## Dead ends

- **Simulated annealing is the wrong tool for this class.** My annealer
  (`sa.c`, cost $\sum_i\max(0,|W_i|-T)^2$, single flips, geometric cooling)
  found nonlinearity 990 in all 200 restarts of $2\cdot10^6$ steps on the
  90-bit class. It put $W(0)=\pm68$, i.e. $\sigma=\pm3$. When $W(0)$ was
  penalised heavily it found only 989. Yet the class contains 996 (Kavut's
  functions, Claim 4). So the 996 functions are needles that local search does
  not reach, and the annealer's "ceiling" of 990 is not evidence of anything.
  I record this so that nobody reads an annealing plateau in this class as a
  bound. The same annealer reached only 991 in the rotation-symmetric class
  (188 orbits), below the 994 dihedral-symmetric function of Kavut–Yücel. It
  is a weak baseline.
- **Tabu search on the sparse model** (swap moves preserving $\sigma$,
  tenure 10, 20 restarts of 20000 iterations): no 996 solution found, best
  cost 8. Local search fails to find the needles here too.
- **Exact solvers.** HiGHS MILP (dense and integer-Walsh formulations) and
  CP-SAT (dense and sparse formulations) did not resolve even the known
  feasible 996 case within 50–100 s. The 997 MILP showed no measurable tree
  progress after 300 s. The obstruction is search-space size: $2^{88}$ after
  normalisation, a symmetry group of only 979, and no extra symmetry in the
  known solutions (Claim 5). A dedicated exact method (for example,
  enumeration over the 8 cyclotomic classes with correlation bounds, or a
  SAT encoding with cardinality networks plus symmetry breaking) is the next
  step.
- **Order-89 and Frobenius-invariant subclasses** cannot help (Claims 1–2).
- **Moment arguments.** For the $\sigma=-1$, $\max|W|\le54$ case, Parseval
  (mean $W^2\approx2048.8$ with $W^2\le2916$) and the fourth-moment bound
  $\sum W^4\ge2^{33}$ are both compatible. Only the combinatorial structure of
  the Gauss-period Hankel matrix (whose square is $2048I-23J$ on
  $\mathbb R^{89}$) can decide it. I did not find a hand proof.

## References

- Prior attempt: `2026-12-12-codex-new-r1-c.md` (works on the upper bound
  1000/999 by 2-adic Walsh analysis; it does not overlap with this
  lower-bound/construction-side attempt).
- S. Kavut, "Modified Patterson–Wiedemann construction," *Des. Codes
  Cryptogr.* 92(3):653–666, 2024, doi:10.1007/s10623-023-01248-y. Abstract
  only: it reports 11-variable functions of nonlinearity 996 from
  $(89,23)$-interleaved sequences. Full text was paywalled. I read the WCC
  2022 extended abstract (Kavut, "A modified Patterson–Wiedemann
  construction having nonlinearity greater than bent concatenation bound,"
  WCC 2022, paper 44), which lists 995, 996, 997 as the possible
  nonlinearities above 992 for this class. I also used the authors' code and
  data at github.com/Selcuk-kripto/modifiedPW.
- S. Kavut, S. Maitra, F. Özbudak, "A super-set of Patterson–Wiedemann
  functions: upper bounds and possible nonlinearities," *SIAM J. Discrete
  Math.* 32(1):106–122, 2018. Not read in full; cited for the
  distance-to-constants bound.
- S. Kavut, M. D. Yücel, "9-variable Boolean functions with nonlinearity 242
  in the generalized rotation symmetric class," *Inf. Comput.* 208(4), 2010
  (arXiv:0808.0684, read). Gives the 11-variable DSBF with nonlinearity 994
  and the direct-sum value 996.
- N. J. Patterson, D. H. Wiedemann, *IEEE Trans. Inf. Theory* 29(3), 1983.
- Novelty check: I searched the web for 11-variable searches in
  multiplicative-subgroup-invariant classes, 998/997, and "Patterson–Wiedemann
  11 variables". Kavut (WCC 2022 / DCC 2024) is the only work on the
  $(89,23)$ class I found. Its abstract reports 996 and does not claim that
  997 is excluded. I could not read the journal full text, so it is possible
  that the journal version already settles 997 for this class. Claims 1–4 are
  either elementary or restate the WCC abstract's list with a proof. The
  claim that could be new is Claim 5.
