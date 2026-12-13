---
problem: ihara-constant-non-square
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

I did not resolve $A(2)$, and I did not show $A(2)<\sqrt2-1$. I audited the current record
$A(2)\ge0.317779\ldots$ of Ma–Xing–Xing (arXiv:2610.33649v2, unrefereed). For $q=2$ that bound does
not need their new Zassenhaus-filtration criterion. It follows from the *published* criterion of
Duursma–Mak (Compositio 2013, Thm 1.1) together with explicit data about one function field $k$.
I recomputed that data independently in pure Python: genus, conductors, and exact place counts up
to degree 16. The exact counts exceed the lower bounds quoted in the preprint. A new choice of
the ramification set then gives a marginally better bound,
$A(2)\ge 1572864/4949243=0.3177989\ldots$. That bound rests only on the refereed Duursma–Mak
theorem and a reproducible computation. A crude model of the method suggests it levels off
near $0.32$, well below $\sqrt2-1\approx0.4142$.

## Approach

The direct question (is $A(2)<\sqrt2-1$?) needs a constraint specific to Jacobians. The earlier
attempt `2026-12-12-codex-new-r1-e.md` shows that the virtual (zeta-function and
abelian-variety) constraints alone cannot give one. I found no such constraint (see Dead
ends). So I worked on the lower-bound side, where the record comes from an unrefereed preprint:

1. Read the published Duursma–Mak (DM) Theorem 1.1 and the Ma–Xing–Xing (MXX) Theorem 1.1 and §6
   side by side. Check whether, for $p=2$, the MXX bound uses anything beyond DM.
2. Verify the field data MXX use, which they state partly as lower bounds. This is the curve
   $H:\ y^2+(x^3+x+1)y=x^2+x$ over $\mathbb F_2$ and its elementary abelian extension $k/H$ of
   degree 32, $k=H(w_h:h\in V)$ with $w_h^2+w_h=Bh/A^2$, where
   $A=(x^4+x^3+x^2+x)y+(x^2+x+1)$, $B=x^2+x$ and $V=\langle1,x,x^2,x^3,y\rangle$.
3. Using exact place counts, re-optimize the ramification set $S$ in the DM criterion. Also
   scan all subfields $k_W$, $W\subseteq V$.

## Claims

1. **[proved]** For $p=2$ and all $\nu_{\mathfrak p}=2$, the MXX tower criterion (their (1.1)) and
   the DM criterion (DM (1.1)) are the same inequality $(N+1-t)^2>2\sum_{\mathfrak p\in S}f_{\mathfrak p}(f_{\mathfrak p}+3)$
   ($\ge$ in DM), where $N=\sum f_{\mathfrak p}$. In characteristic 2, $\nu_{\mathfrak p}=3$ gives
   the same local data as $\nu_{\mathfrak p}=2$ in MXX: $n_{\mathfrak p}=f_{\mathfrak p}$, and the
   same average-conductor cost $f_{\mathfrak p}(1-2^{-f_{\mathfrak p}})$. Their $\nu=3$ choice at
   one degree-6 place can therefore be replaced by $\nu=2$. Hence **the MXX bound
   $A(2)\ge0.3177795\ldots$ follows from the refereed DM Theorem 1.1** plus the data of Claim 2.
   (The Zassenhaus refinement matters for $A(3)$ and for $\nu\ge3$ with $p=2$, not here.)
2. **[proved]** (by reproducible computation, code below) For MXX's $k$:
   (a) $k/H$ ramifies only at $P_3=(x^3+x+1,\,y+x^2)$ and $P_7=(x^7+x^3+1,\,y+x^5+x^2)$. The
   conductor exponent is 2 at $P_7$ for all 31 nonzero $h$, and 2 at $P_3$ for 28 of them; the
   exceptions are $h\in\{y+x^3,\ 1+x+y,\ 1+x+x^3\}$. Hence $g(k)=334$.
   (b) All 6 rational places of $H$ (4 finite, 2 at infinity) split completely, so $a_1(k)=192$.
   (c) Exact counts:
   $(a_d(k))_{d=1}^{16}=(192,0,0,0,0,2,1,16,0,96,0,240,448,912,1888,4528)$.
   MXX quote $a_6\ge2$, $a_{10}\ge16$ and $a_{12}\ge16$.
3. **[proved]** (DM Thm 1.1 + Claim 2) Take $S$ to be the 2 places of degree 6, the place of
   degree 7, all 16 places of degree 8, 10 places of degree 10, one place of degree 12 and one
   of degree 13, with all $\nu_{\mathfrak p}=2$, and $T$ the 192 rational places. Then
   $N=272$ and $(N+1-t)^2-2\sum f(f+1)-4N=6561-5460-1088=13\ge0$, so the
   $(T,2)$-class field tower over $K=k_{\mathfrak m}^T$ is infinite. This gives
   $$A(2)\ \ge\ \frac{192}{333+\sum_{\mathfrak p\in S}f_{\mathfrak p}(1-2^{-f_{\mathfrak p}})}
   =\frac{1572864}{4949243}=0.31779890\ldots$$
   This improves $0.31777957\ldots$ (MXX) by $1.9\times10^{-5}$. Among all choices of $S$ for this
   $k$ with every $\nu_{\mathfrak p}=2$, $T$ = all rational places, and places of degree
   $\le14$, this choice is optimal (exact DP search; the same optimum results under DM's
   non-strict and MXX's strict form).
4. **[proved]** (computation) Over all 373 nonzero subspaces $W\subseteq V$ (subfields
   $k_W\subseteq k$), the DM criterion with $\nu=2$, exact place counts to degree 14, and up to
   two rational places moved from $T$ into $S$ never beats Claim 3. The full field
   ($W=V$) reproduces Claim 3 exactly through an independent code path. The best proper
   subfield ($\dim W=4$, $g=158$, $t=96$) gives only $0.3156293$, and the next ones give about
   $0.3129$. Within this explicit family, MXX's $k$ is the best base field.
5. **[heuristic]** Model: start with $H$ of genus $g_H$ with $t_0$ rational places, take an
   elementary abelian $2$-extension of rank $r$ whose conductor has degree about $r+t_0-1$,
   then apply the Golod–Shafarevich step with places of degree about $f$. This gives roughly
   $$A(2)\gtrsim \frac{t_0}{g_H-2+r+2t_0+\sqrt{2(f+3)t_0/2^r}}.$$
   Over $\mathbb F_2$ this peaks near $0.32$ for $(g_H,t_0)\in\{(1,5),(2,6),(3,7)\}$ and
   $r\approx3$–$5$. If $H$ is itself drawn from a family with $t_0/g_H\to A$, the model gives
   at most $A/(1+2A)<0.23$. The successive records $0.3023$ (Kuhnt), $0.3168$, $0.3170$ (DM)
   and $0.3178$ (MXX) fit this levelling off. Closing the gap to $\sqrt2-1$ seems to require a
   different idea, not a better search.

## Details

**Claim 1.** DM Thm 1.1 (published version; I read arXiv v4, which matches the Compositio
version's theorem statement) has the infinite-tower condition
$(1+\sum n_{\mathfrak p}-t)^2-2\sum e f_{\mathfrak p}(\nu_{\mathfrak p}-1)(ef_{\mathfrak p}(\nu_{\mathfrak p}-1)+1)-4\sum n_{\mathfrak p}\ge0$,
with $n_{\mathfrak p}=ef_{\mathfrak p}(\nu_{\mathfrak p}-1-\lfloor(\nu_{\mathfrak p}-1)/p\rfloor)$.
For $q=p=2$ and $\nu=2$ we get $n=f$ and the condition $(N+1-t)^2\ge2\sum(f^2+f)+4N=2\sum(f^2+3f)$.

MXX (1.1) is $1-d\tau+(d+t-1+\sum\binom{n}{2})\tau^2+\sum n\tau^p<0$ with $d=1+N-t$. For
$p=2$, $\tau^p=\tau^2$, so the quadratic coefficient is
$N+\sum\binom n2+N=\sum(n^2+3n)/2$. Some $\tau\in(0,1)$ makes the expression negative iff
$d^2>2\sum(n^2+3n)$. This is the same inequality, strict.

With $\nu=3$ and $p=2$: $n=f(3-1-1)=f$. MXX Cor. 5.5 cost:
$\tfrac f2\big(3-(2+2^{f})/2^{f}\big)=f(1-2^{-f})$, identical to $\nu=2$. This is consistent
with the fact that Artin–Schreier conductor exponents are even in characteristic 2, so a
character of order 2 cannot have exponent exactly 3.

The DM cost bound for $\nu=2$ is elementary: the characters ramified at $\mathfrak p$ form the
complement of the characters of $K_{\mathfrak m-2\mathfrak p}^T$. Here $[K:K_{\mathfrak m-2\mathfrak p}]\le|U^{(1)}_{\mathfrak p}/U^{(2)}_{\mathfrak p}|=2^{f}$,
and the ramified characters have exponent exactly 2. So the fraction ramified is at most
$1-2^{-f}$ and $(1/2[K:k])\sum_\chi\deg f_\chi\le\sum f_{\mathfrak p}(1-2^{-f_{\mathfrak p}})$.
The gap that MXX Remark 6.4 flags in DM concerns $\nu=3,p=3$ (Prop. 5.6, i.e. $A(3)$). It does
not touch this case.

Arithmetic check of MXX's own choice. They take $S=\{1\cdot\deg6,\ 16\cdot\deg8,\ 12\cdot\deg10,\ 1\cdot\deg12\}$
with $\nu=2$, plus $\deg6$ with $\nu=3$. This gives $N=272$, $d=81$, $d^2=6561>6512=2\sum(n^2+3n)$
and bound $0.3177795772\ldots$. The pdftotext rendering of MXX drops the parentheses in
$n_{\mathfrak p}=ef_{\mathfrak p}(\nu_{\mathfrak p}-1-\lfloor\cdot\rfloor)$. Only the
parenthesized reading reproduces their numbers.

**Claim 2.** The Frobenius of a place $P$ of $H$ in $\mathrm{Gal}(k/H)\cong V^\vee$ is the
functional $h\mapsto\mathrm{Tr}_{\mathbb F_{2^d}/\mathbb F_2}(\bar f_h(P))$. Here $\bar f_h(P)$ is the
constant term of $f_h=Bh/A^2$ in a local parameter after removing the polar part in the form
$w^2+w$. An odd reduced pole of order $m$ means ramification with conductor exponent $m+1$.

`places.py` enumerates all points of $H$ over $\mathbb F_{2^d}$, $d\le16$. It keeps the points of
exact degree $d$ and computes this functional, using Laurent series when $A(P)=0$. It also
treats the two places at infinity ($x=1/u$, $y=v/u^3$). `conductors.py` expands at $P_3$, where
$H/\mathbb F_2(x)$ ramifies and $s=y-x_0^2$ is a uniformizer, and at $P_7$.

$A$ has pole divisor of degree 10, and its zeros are exactly $P_3$ and $P_7$ (valuation 1 each,
computed). So the $f_h$ have no other finite poles, and at infinity they reduce to value 0. A
place of $H$ with nonzero functional gives 16 places of degree $2d$ in $k$; one with zero
functional gives 32 places of degree $d$.

At $P_3$ the inertia has order 8. The residual Frobenius on the 2-dimensional unramified part
is nonzero (traces $1,1,0$ on $y+x^3,\,1+x+y,\,1+x+x^3$). So two places of degree 6 lie over
$P_3$, as MXX state. $P_7$ is totally ramified, giving one place of degree 7.

Places of $H$ of degree $1..16$: $(6,0,1,1,6,13,12,33,56,105,174,335,648,1146,2182,4065)$. The
counts that split completely in $k$ are 0 up to degree 11, then $1,14,23,59,125$ for degrees
$12..16$. Consistency: the first five counts match the values $(6,0,1,1,6,\dots)$ quoted by
DM and MXX.

**Claim 3.** Verified with exact rationals in `optimize.py` (bounded-knapsack DP over
$(N,\ 2\sum f(f+3))$ with the exact cost). The criterion margin is 13. In MXX's strict form
it is $6561>6548$.

**Claim 4.** `explore.py 14` takes about 4 minutes in CPython; its output is in `out_explore14.txt`. For each $W$ it recomputes the genus from the conductor exponents, the place counts from the Frobenius functionals restricted to $W$, and the decomposition of $P_3$ (inertia $W\setminus(W\cap U_0)$, with residual Frobenius on $W\cap U_0$) and $P_7$ (totally ramified). It then solves the same exact DP as `optimize.py`, using DM's non-strict (1.1), for $s_1=0,1,2$ rational places moved into $S$.

**Claim 5.** Write $\gamma=(g(k)-1)/2^r$. The conductor–discriminant formula with conductor
degree $\approx r+t_0-1$ gives $\gamma\approx g_H-2+r+t_0$; for MXX, $\gamma=10.41$ against a
model value of 11. The criterion forces $N\approx t+\sqrt{2(f+3)t}$, and the cost is about $N$.
Hence the displayed expression. Sample values:
$(g_H,t_0,r)=(1,5,3),(1,5,4),(2,6,4),(2,6,5),(3,7,4)$ give $0.318,0.320,0.318,0.315,0.317$.
This is a back-of-envelope model, not a bound.

## Verification

* Independent recomputation of every field datum MXX use for $A(2)$: genus, conductors,
  splitting of rational places, and place counts. Everything they state agrees with my
  computation; their "$\ge$" entries are strict underestimates.
* `python3 places.py 16` (≈30 s), `python3 conductors.py`, `python3 optimize.py`,
  `python3 explore.py 14`, all from
  `attempts/ihara-constant-non-square/code-2026-12-12-claude/`. Pure Python 3, no CAS.
  Field arithmetic uses the lexicographically first irreducible polynomial of each degree.
  Outputs are saved as `out_*.txt`.
* Not done: an independent CAS check (Magma or Sage were unavailable), and any Lean
  formalization. The load-bearing step is the place-count computation, which is far from
  Lean's current reach. The final rational inequalities are trivial to check by hand.
* There is no frozen Lean statement (`lean_status: pending`), so the formal protocol does not
  apply.

## Dead ends

* **Strictness $A(2)<\sqrt2-1$.** Explicit-formula and virtual constraints are already shown
  sharp in `2026-12-12-codex-new-r1-e.md`. I checked the obvious Jacobian-specific geometric
  constraints, and none bites asymptotically:
  - Gonality: $N\le(q+1)\gamma$ with $\gamma\le g+1$ allows ratio $3$.
  - Stöhr–Voloch with a linear system of dimension $n$: about $N\lesssim g(n+q/n+1)$, so
    ratio $\ge 2\sqrt2+1$.
  - Lachaud–Martin-Deschamps class-number bounds: these are consequences of the zeta function.

  A strict bound needs an input that is neither "zeta-function" nor "abelian variety".
* **Improving $A(2)$ by enlarging the conductor of $k/H$** (for example adding the degree-4
  place to $\mathfrak m$): by Claim 5's bookkeeping, every extra conductor degree costs about 1
  in $\gamma$ per unit of rank. Rank 5 on $(g_H,t_0)=(2,6)$ is already at the model optimum.
* **Using $\nu\ge3$ or $\nu=4$ places in DM's criterion for $p=2$.** These are strictly worse
  than $\nu=2$ places of the same $n$. MXX's criterion makes $\nu=4$ slightly cheaper than a
  degree-$2f$ place, but here the relevant supply is not binding.
* **Moving rational places from $T$ to $S$.** This loses $1/t$ of the numerator but saves only
  about $0.5/(g-1+\text{cost})$; it was never optimal in the scan.

## References

* Prior attempt: `attempts/ihara-constant-non-square/2026-12-12-codex-new-r1-e.md`. Its sharpness
  of the virtual inequality is the reason I worked on the lower-bound side.
* I. Duursma, K.-H. Mak, "On lower bounds for the Ihara constants $A(2)$ and $A(3)$," Compos.
  Math. 149 (2013) 1108–1128; arXiv:1102.4127v4. Read: Thm 1.1, Prop. 5.3, Prop. 5.5, §5.2.
* L. Ma, C. Xing, Z. Xing, "Zassenhaus filtrations and Golod–Shafarevich methods for Ihara
  constants," arXiv:2610.33649v2 (27 Oct 2026), unrefereed. Read: Thm 1.1, Cor. 5.5, §5.3,
  §6.
* Novelty check: web searches for newer $A(2)$ bounds (2025–2026) found nothing beyond MXX.
  MXX itself does not note that the $p=2$ bound reduces to DM, and quotes only lower bounds for
  $a_{10},a_{12}$. I know of no source with the exact counts of Claim 2(c) or the value in
  Claim 3. The improvement is numerically tiny. Its value is the refereed basis and the
  verified data, not its size.
