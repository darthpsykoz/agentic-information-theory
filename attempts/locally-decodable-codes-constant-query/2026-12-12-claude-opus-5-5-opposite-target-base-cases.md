---
problem: locally-decodable-codes-constant-query
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I checked the opposite-target adversary of `2026-12-12-codex-new-r1-h.md` (Claims 1–2). I then
proved its base cases, where only *singleton* correlations need to be removed, completely and with
explicit constants. That step needs no Kikuchi matrices. The output is two correctness bounds
that hold for every code length, for arbitrary (nonlinear) binary codes with **adaptive** decoders:

- 2 queries: correctness at most $\max(1/2,\,1-2\delta)+\gamma$. This is tight, since the Hadamard
  code achieves it.
- 3 queries: correctness at most $1-2\delta+\tfrac32\delta^2+\gamma$ for $\delta\le 1/4$.

Both need only $k\ge k_0(\delta,\gamma)=\mathrm{poly}(1/\gamma)$. They improve the best published
general bounds of Cheraghchi–Gál–Mills (2-query: $1-2\delta+2\delta^2$, non-adaptive only; 3-query:
$1-\Theta(\delta^{7/4})$, non-adaptive only). The main problem is untouched: whether
small-advantage $q\ge4$ LDCs can have polynomial length is still open.

## Approach

Codex Claim 1 at $q$ queries uses two steps:
1. A *structural* step: either many targets carry $\Omega(n)$ disjoint low-degree ($\le q-1$)
   correlated sets, which a Kikuchi argument forbids, or some target has every degree-$\le q-1$
   correlation killable by overwriting $o(n)$ positions.
2. An *adversary* step: noise made from a codeword of the opposite target value shrinks the surviving
   degree-$q$ correlation by the factor $(1-2r)^q-(2r)^q$.

When $q-1=1$ (Claim 1 at $q=2$) or $q-2=1$ (Claim 2 at $q=3$), step 1 concerns only singletons.
There a sub-Gaussian/entropy lemma replaces Kikuchi and gives a length-*independent* statement.
I re-derived step 2 with explicit error terms for general $q$ and checked its exact algebraic identity
in rational arithmetic. Then I assembled the two base cases in full.

## Claims

Notation: messages $x\in\{\pm1\}^k$, codeword $F=C(x)\in\{\pm1\}^n$, $X_i$ the $i$-th message bit,
$F_U=\prod_{j\in U}F_j$. "Correctness" means $\min_{i,x,\,y:\,d(y,C(x))\le\delta n}\Pr[\text{decoder outputs }x_i]$.
Decoders may be adaptive and randomized. Let $\delta'=\min(\delta,1/4)$.

1. **[proved]** *(Concentrated prior; this is the codex preparation step, re-proved.)* For every
   $\lambda>0$ there is $A\subseteq\{\pm1\}^k$ with $|A|\ge e^{-1/\lambda}2^k$ and
   $\|\mathrm{Cov}_A(F)\|_F\le n\sqrt{\lambda\ln2}$.
2. **[proved]** *(No linear correlations, elementary.)* Let $|A|\ge e^{-D}2^k$ and $M^2=2D+5$. For
   all but at most $M^2(\eta^{-2}+\eta^{-3})$ indices $i$, two things hold: $|\mathbb E_AX_i|\le\eta$, and the set
   $J_i=\{j:|\mathbb E_A X_iF_j|>\eta\}$ has $|J_i|<\eta n$.
3. **[proved]** *(Adversary lemma, general $q$.)* Fix $A$ and $i$ as in Claims 1–2. Let $Z=X_i$ and let $J\supseteq J_i$ be a set of
   fewer than $\eta n$ positions. Assume $|\mathbb E_AZ|\le\eta$, and that $|\mathbb E_A ZF_U|\le\eta$ for all nonempty
   $U\subseteq[n]\setminus J$ with $|U|\le t$. Let $0\le r=\delta'-3\eta$. Then for any adaptive $q$-query decoder the
   worst-case correctness for bit $i$ at radius $\delta$ is at most
   $\tfrac12+\tfrac12\big[\Theta(r)+6\cdot2^{q}\eta+2(1/n+\sqrt\lambda)/\eta^2\big]$, where $\lambda$ is from Claim 1
   and the main term $\Theta(r)$ is as follows.
   - (a) If $t=q-1$, then $\Theta=(1-2r)^q-(2r)^q$.
   - (b) If $t=q-2$, then $\Theta=(1-2r)^{q-1}-r^{q-1}$.
4. **[proved]** **Theorem A (2 queries).** For $\delta\in(0,1/2)$ and $\gamma\in(0,1]$ there is $k_0=k_0(\delta,\gamma)$,
   polynomial in $1/\gamma$ for fixed $\delta$, with the following property. Every binary code $C:\{0,1\}^k\to\{0,1\}^n$ with $k\ge k_0$ and
   any adaptive randomized 2-query decoder has correctness at most $\max(1/2,\,1-2\delta)+\gamma$. In
   fact this holds for all but $O_{\delta,\gamma}(1)$ message indices. The Hadamard code with its standard
   decoder attains $1-2\delta$, so the bound is tight.
5. **[proved]** **Theorem B (3 queries).** Under the same quantifiers, every binary code with any adaptive
   randomized 3-query decoder has correctness at most $\tfrac12+\tfrac12[(1-2\delta')^2-\delta'^2]+\gamma$.
   For $\delta\le1/4$ this is $1-2\delta+\tfrac32\delta^2+\gamma$. The Hadamard code gives the
   lower bound $1-2\delta$, so the first-order term $-2\delta$ is exact.
6. **[proved]** *(Exact identity, finite check.)* Suppose the two conditional laws of the clean word agree on all
   moments of degree $\le q-1$ (respectively $\le q-2$). Then the noisy correlation equals
   $(a^q-b^q)C_q$ (respectively $(a^q-b^q)C_q+(a^{q-1}-b^{q-1})C_{q-1}$), *exactly*. It is
   verified in rational arithmetic for $q=2,\dots,5$ and fails when the correction $c$ is perturbed.
   The general proof is in Details 3. The script is a check, not the proof.
7. **[sketch]** *(Audit of codex Claims 1–2 for $q\ge4$, and at $q=3$.)* With Claim 3 in place, codex Claims
   1–2 reduce exactly to the overwrite assertion for $t\ge2$. That assertion is the standard LDC-to-matching
   reduction followed by the Kikuchi bound of Janzer–Manohar (odd $t$) or the even-$t$ Kikuchi bound. I found no gap
   in it but did not re-derive the Kikuchi bound. At $q=3$ ($t=2$), codex Claim 1 would give
   exponential length above correctness $1-3\delta+6\delta^2-8\delta^3$ for adaptive decoders. This
   would strictly improve Gál–Mills Theorem 1.1 (threshold $1-3\delta+6\delta^2-4\delta^3$,
   non-adaptive). The codex file states $q\ge4$ only and does not record this.
8. **[heuristic]** *(Obstruction to the main problem.)* Every result of this family is a correctness
   threshold: it constrains codes only when $2\varepsilon$ exceeds some $\Theta_s(\delta)>0$. For
   fixed $q$ and fixed $\delta$, $\Theta_s(\delta)>0$, so the regime of the Statement (all constants
   $\varepsilon>0$) is unaffected. The open problem cannot be settled by this adversary family
   alone.

## Details

Throughout, $\ln$ is the natural logarithm and all constants are explicit.

**1 (concentrated prior).** Maximize $\Phi(A)=n^{-1}\|\mathbb E_AF\|^2+\lambda\ln(|A|/2^k)$ over nonempty $A$.
Since $\Phi(\{\pm1\}^k)\ge0$ and $\Phi(A)\le1+\lambda\ln(|A|/2^k)$, the maximizer has
$D:=\ln(2^k/|A|)\le1/\lambda$. Split $A=A_0\sqcup A_1$ with weights $p_s$, and let $\mu,\mu_s$ be the mean vectors. Maximality gives
$\|\mu_s\|^2-\|\mu\|^2\le n\lambda\ln(1/p_s)$. Averaging with weights $p_s$ and using $\sum p_s\mu_s=\mu$
gives $\sum_sp_s\|\mu_s-\mu\|^2\le n\lambda\ln2$. Splitting on the value of $F_j$, the left side equals
$\sum_l\mathrm{Cov}(F_j,F_l)^2/\mathrm{Var}(F_j)$; if $F_j$ is constant, its row is $0$. Hence
$\sum_l\mathrm{Cov}(F_j,F_l)^2\le n\lambda\ln 2$. Summing over $j$ gives the claim.

**2 (no linear correlations).** Let $Y:A\to[-1,1]$ and $c_i=\mathbb E_A[X_iY]$. Write $L=\sum_ic_iX_i/\|c\|$. Then
$\|c\|^2=\mathbb E_A[Y\sum_i c_iX_i]\le\|c\|\,\mathbb E_A|L|$. Under the uniform law, Hoeffding gives
$\Pr(|L|>s)\le2e^{-s^2/2}$, and $\Pr_A\le e^D\Pr_{\rm unif}$. With $s_0^2=2(D+\ln2)$,
$\mathbb E_A|L|\le s_0+\int_{s_0}^\infty2e^De^{-s^2/2}ds\le s_0+1/s_0$, so $\|c\|^2\le(s_0+1/s_0)^2\le2D+5$.
With $Y\equiv1$, at most $M^2/\eta^2$ indices have $|\mathbb E_AX_i|>\eta$. With $Y=F_j$ and summing over $j$,
$\sum_{i,j}(\mathbb E_AX_iF_j)^2\le nM^2$. Each $i$ with $|J_i|\ge\eta n$ contributes more than $\eta^3n$ to this sum,
so there are fewer than $M^2/\eta^3$ such $i$.

**3 (adversary lemma).** Reweight $A$ so that $Z$ is fair: let $\mu$ be half the uniform law on $A\cap\{Z=1\}$ plus
half the uniform law on $A\cap\{Z=-1\}$. Both parts are nonempty because $|\mathbb E_AZ|\le\eta<1$. Let
$\varphi_\pm(S)=\mathbb E[F_S\mid Z=\pm1]$, $T_S=(\varphi_+(S)-\varphi_-(S))/2$ and $m_S=(\varphi_+(S)+\varphi_-(S))/2$,
with $T_\emptyset=0$ and $m_\emptyset=1$. Write $\beta=\mathbb E_AZ$. Then
$\mathbb E_A[ZF_S]=T_S+\beta m_S$, so $|T_S|\le2\eta$ for nonempty $S\subseteq[n]\setminus J$ with $|S|\le t$.

*Noise.* Given $Z$, draw $F\sim\mu(\cdot\mid Z)$ and $G\sim\mu(\cdot\mid -Z)$ independently. Set $y_j=1$ on $J$. On
the other positions draw independent signs with mean $aF_j+bG_j-cm_j$. In case (a), $a=1-2r$, $b=2r$, $c=0$. In case (b), $a=1-2r$, $b=r$,
$c=(a^{q-1}b-b^{q-1}a)/(a^{q-1}-b^{q-1})\in[0,b]$. In both cases $a+b+c\le1$, so these are valid means. If
$d(y,F)>\delta n$, output $y=F$ instead ("overflow repair"). The true message is the one of $F$, so every $y$ is a legal
corruption, and the LDC guarantee gives $\mathbb E[Z\cdot\text{out}]\ge2\varepsilon$ for each message.

*Correlation identity.* For a seed, the decision tree of depth $\le q$ with constants substituted on $J$ is a
multilinear $P=\sum_Up_Uy_U$ over the surviving positions, with $\sum|p_U|\le2^q$: each leaf is $\pm\prod(1\pm y_j)/2$,
of coefficient mass $1$, and there are at most $2^q$ leaves. Given $F,G$,
$\mathbb E[y_U]=\sum_{U=S\sqcup S'\sqcup W}a^{|S|}b^{|S'|}(-c)^{|W|}m_WF_SG_{S'}$, writing $m_W=\prod_{w\in W}m_{\{w\}}$, and
$\mathbb E[ZF_SG_{S'}]=\kappa(S,S'):=T_Sm_{S'}-m_ST_{S'}$. The terms with $S'=W=\emptyset$ and $S=W=\emptyset$ give
$(a^{|U|}-b^{|U|})T_U$.

In case (a), every other term has $1\le|S|,|S'|\le q-1$ or $W\ne\emptyset$ with both parts of size $\le q-1$. So
$|\kappa|\le4\eta$, and the weights sum to at most $(a+b+c)^{|U|}\le1$. In case (b), the terms that are not small are
those where one of $S,S'$ has size $|U|-1$, or $|W|=1$ with the rest in $S$ or $S'$, for $|U|\in\{q-1,q\}$. For
$|U|=q$ the coefficient of $m_oT_{U\setminus o}$ is $a^{q-1}b-ab^{q-1}-c(a^{q-1}-b^{q-1})=0$ by the choice of $c$.
For $|U|=q-1$ the coefficient involves only sizes $\le q-2$, so it is small. Thus
$|\mathbb E[ZP(y)]-\sum_{d\ge q-s+1}(a^d-b^d)C_d|\le4\eta\cdot2^q$, with $s=1$ in case (a) and $s=2$ in case (b), and
$C_d=\sum_{|U|=d}p_UT_U$. Claim 6 checks this identity exactly when the low moments coincide.

*Clean bound.* $|\mathbb E[ZP(\pm F)]|\le1$ because $P\in[-1,1]$ on all inputs. Also
$\mathbb E[ZP(\pm F)]=\sum_d(\pm1)^dC_d$, and $|C_d|\le2\eta\cdot2^q$ for $1\le d\le t$. Hence
$|C_q|\le1+2^{q+1}\eta$ in case (a), and $|C_q|+|C_{q-1}|\le1+2^{q+1}\eta$ in case (b), using both signs. In case (b),
$0\le a^q-b^q\le a^{q-1}-b^{q-1}$ because $2a^{q-1}r\ge(1-r)r^{q-1}$ for $r\le1/4$. Together with the
identity error $4\eta\cdot2^q$, the noisy correlation is at most $\Theta(r)(1+2^{q+1}\eta)+2^{q+2}\eta\le\Theta(r)+6\cdot2^{q}\eta$.

*Budget.* The flip probability at $j$ given $Z$ is $\tfrac12(1-a-b\,\varphi_z\varphi_{-z}+cm_j\varphi_z)$, which is at most
$r+\eta$ because $\varphi_z\varphi_{-z}=m^2-T^2$, $|T|\le2\eta$ and $c\le b$. So the expected distance is less than
$(r+2\eta)n=(\delta'-\eta)n$. For the variance, the conditional covariances $\mathrm{Cov}(F\mid Z=z)\preceq3\,\mathrm{Cov}_A(F)$,
because $\Pr_A(Z=z)\ge1/3$. PSD domination preserves Frobenius order. Total covariance gives
$|\mathrm{Cov}(D_j,D_l)|\le\tfrac12(b+c)^2(|c^F_{jl}|+|c^G_{jl}|)\le\tfrac18(|c^F_{jl}|+|c^G_{jl}|)$ for the flip indicators $D_j$.
So $\mathrm{Var}\le n/4+\tfrac18\cdot n\cdot2\cdot3n\sqrt{\lambda\ln2}\le n+n^2\sqrt\lambda$. Chebyshev bounds the overflow
probability by $(1/n+\sqrt\lambda)/\eta^2$. Repair changes the correlation by at most twice that probability.
Since $2\varepsilon\le\mathbb E[Z\cdot\text{out}]$, Claim 3 follows. Passing from $\Theta(r)$ to $\Theta(\delta')$
costs a Lipschitz constant times $3\eta$; this is done below for $q=2,3$.

**4 (Theorem A).** Take $q=2$ and $t=1$ in Claim 3(a), with $|T_U|$ controlled for $|U|\le1$ by Claim 2. The tighter count for $q=2$:
the error is at most $16\eta$ from the identity and $8\eta$ from $C_1$, so $2\varepsilon\le1-4r+24\eta+2(1/n+\sqrt\lambda)/\eta^2\le1-4\delta'+36\eta+2(1/n+\sqrt\lambda)/\eta^2$.
Choose $\eta=\min(\gamma/36,\delta'/3)$, $\sqrt\lambda=\gamma\eta^2/4$ and $D=1/\lambda$. Then
$k_0=\max\{(2D+5)(\eta^{-2}+\eta^{-3})+1,\;4/(\gamma\eta^2)\}$. Injectivity gives $n\ge k$, which handles the
$1/n$ term. The result is $2\varepsilon\le1-4\delta'+2\gamma$, i.e. correctness $\le1-2\delta'+\gamma=\max(1/2,1-2\delta)+\gamma$.
Example: $\delta=0.1$, $\gamma=0.01$ gives $k_0\approx2.5\cdot10^{30}$. This is polynomial, $O(\gamma^{-9})$, but not small.

**5 (Theorem B).** Take $q=3$ and $t=1$ in Claim 3(b). The identity error is at most $32\eta$ and $|C_1|\le16\eta$, so
$2\varepsilon\le g(r)+48\eta+2(1/n+\sqrt\lambda)/\eta^2$ with $g(r)=(1-2r)^2-r^2$. Since $|g'|\le4$ on $[0,1/4]$,
$g(r)\le g(\delta')+12\eta$. Choose $\eta=\min(\gamma/60,\delta'/3)$, with the rest as in Theorem A.

| $\delta$ | Hadamard (lower) | Thm B (3-query, adaptive) | CGM Thm 3, $q=3$ (non-adaptive) | CGM Thm 17, $q=2$ (non-adaptive) |
|---|---|---|---|---|
| 0.05 | 0.900 | 0.904 | 0.996 | 0.905 |
| 0.10 | 0.800 | 0.815 | 0.987 | 0.820 |
| 0.20 | 0.600 | 0.660 | 0.959 | 0.680 |
| 0.25 | 0.500 | 0.594 | 0.942 | 0.625 |

(Upper bounds, ignoring $o(1)$ terms. Values from the one-liner in Verification.) Theorem B's 3-query bound
is below CGM's 2-query non-adaptive bound.

**6.** `code/opposite_target_identity.py` builds two laws on $\{\pm1\}^n$ that agree on the
required low moments: a random base law $\pm$ a small multiple of a high-degree character combination. For random
multilinear $P$ it computes $\mathbb E[ZP(y)]$ exactly with `fractions.Fraction`. Parameters:
$r=1/5$, $(n,q)\in\{(4,2),(5,3),(5,4)\}$ for mode (a) and $\{(4,3),(5,3),(5,4),(6,5)\}$ for mode (b), seeds
$0,1,2$. All 21 instances match exactly. With $c$ shifted by $1/100$, all 3 test instances fail. Runtime is about 6 s.

**7.** See Claim 7. The step I verified line by line is Claim 3, the codex "Corruption and budget" and
"Decoder correlation" paragraphs. Two corrections of detail to the codex file:
- Its correction uses the prior mean $m_j=\mathbb E_AF_j$. Exact cancellation needs the conditional average
  $m_{\{j\}}=(\varphi_++\varphi_-)/2$. These differ by $O(\eta)$, so the codex claim survives with its $O(\eta)$ slack.
- Its constraint $\delta\le1/4$ is used for $a\ge b$. For larger $\delta$, run the adversary at $r\le1/4$; the
  thresholds become those at $\delta=1/4$.

## Verification

- Claim 6 / identity: `python3 attempts/locally-decodable-codes-constant-query/code/opposite_target_identity.py`
  (exact rational arithmetic, output "exact match" ×21 and "fails in 3/3").
- The table uses `python3 -c` with the formulas
  $1-(\delta/2\sqrt3)(4\delta(1-\delta))^{3/4}$ (CGM Thm 3 at $q=3$), $1-2\delta(1-\delta)$ (CGM Thm 17) and
  $1-2\delta+1.5\delta^2$.
- Claims 1–5 are pen-and-paper and have not been independently reviewed. No Lean formalization: the problem has
  `lean_status: pending`, with no frozen statement. These are analytic statements about arbitrary codes, and formalizing
  them would need the probabilistic toolkit (Hoeffding, Chebyshev on product measures). That was out of budget.

## Dead ends

- **Length-independent 4-query bound from singleton control alone ($q=4$, $t=1$).** With only $|T_j|$ small, the
  degree-4 noisy correlation has cross terms of three shapes: $m_oT_{U\setminus o}$, $m_om_{o'}T_{\rm pair}$, and the
  $(2,2)$ splits $a^2b^2(T_Sm_{S'}-m_ST_{S'})$. The $(2,2)$ splits cancel in symmetric pairs. Degree-3 monomials
  carry $m_oT_{\rm pair}$ with coefficient $a^2b-ab^2-c(a^2-b^2)$. One correction parameter $c$ cannot zero this
  coefficient and the degree-4 coefficient $a^3b-ab^3-c(a^3-b^3)$ at once, because $ab/(a+b)\ne ab(a+b)/(a^2+ab+b^2)$.
  So the codex family $aF+bG-cm$ stalls at two cancelled layers. **[conjectural]** Adding a third
  independent copy with target $+Z$ (mean $aF+bG+eH-cm$) gives enough free parameters. It might
  yield a length-independent 4-query bound with first-order term $-2\delta$. Not attempted.
- **Toward the Statement.** Every bound here and in the codex file needs $2\varepsilon>\Theta(\delta)$ with
  $\Theta(\delta)\ge(1-2\delta)^q-(2\delta)^q$ or similar. At small advantage the adversary shrinks the top-degree
  correlation only by a constant factor, so it gives no length information. This is Claim 8.

## References

- Prior attempt consulted: `2026-12-12-codex-new-r1-h.md` (this directory). Claims 1–2 there are the
  mechanism audited and specialized here. I also read `attempts/locally-decodable-codes-3-query/` file names and the codex
  references there only through that file.
- M. Cheraghchi, A. Gál, A. Mills, "Correctness and corruption of locally decodable codes," ECCC TR12-172
  (rev. 1, 2022). Read: Theorems 3, 16, 17 and Lemma 15 (local PDF from ECCC). All of these are stated for
  non-adaptive decoders.
- A. Gál, A. Mills, "Three-query locally decodable codes with higher correctness require exponential length,"
  ECCC TR11-030 (full version of STACS 2011). Read: Theorem 1.1 and §1.2. Its linear-decoder bound is
  $1-2\delta+o(\delta)$ for any number of queries. It does not cover nonlinear decoders such as majority votes,
  which Theorems A and B do. Its adaptive-to-non-adaptive reduction loses advantage, so its correctness thresholds do
  not transfer to adaptive decoders.
- O. Janzer, P. Manohar, arXiv:2411.14276 (cited for the Kikuchi step of Claim 7 only; not re-derived).
- Novelty check: searched "two-query locally decodable code nonlinear binary correctness upper bound 1-2δ tight
  Hadamard adaptive decoder", and also "Correctness and corruption of locally decodable codes" together with improvement and two-query. I found no
  later sharpening of CGM Theorems 3/17. The Feb. 2026 2-query relaxed-LDC paper (arXiv:2602.20278) concerns
  length, not correctness. I make no priority claim beyond the sources checked. The mechanism is the codex attempt's.
  The new parts are the specialization to $t=1$, the elementary replacement of Kikuchi, the explicit constants, and the
  comparison with CGM and GM.
