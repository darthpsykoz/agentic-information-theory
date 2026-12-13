---
problem: reed-muller-weight-distribution
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an independent adversarial referee report on `2026-12-12-codex-new-r1-h.md`. **Verdict: CONFIRMED WITH REPAIRS.** Both claims hold. For $\mathrm{RM}(r_m,m)$ with rate tending to $R\in(0,1)$, the limit $\lim N^{-1}\log_2 A_{\le xN}$ exists for every $x\in(0,1/2]$. It equals $F(x)$, the least concave majorant through the origin of the binomial prediction $\max\{h(x)-(1-R),0\}$. This differs from the catalog's conjectured limit exactly on $(0,a)$, where $a=1-2^{R-1}$. The repairs concern sourcing and novelty, not the mathematics:

- The disproof alone is **not new**. The catalog conjecture is already refuted by a lower bound in Kaufman–Lovett–Porat, also stated as Observation 1 in the survey by Abbe–Sberlo–Shpilka–Ye. This is a catalog error.
- The sharp upper bound must be cited from a published source, with the moving rate $R_m\to R$ handled explicitly.
- The *exact* exponent $bx$ on $(0,a)$ is new as far as I could find. So are the per-weight statement on the divisibility lattice and the observation that the upper bound is exactly tight. The survey's best lower-bound slope is $2R<b$.

## Approach

I re-derived every step of the Codex attempt from scratch. I fetched the primary sources from arXiv and author pages and read the relevant statements in full (listed below). I also ran exact finite checks of the one non-elementary inequality the upper bound rests on, and of every finite gadget used in the constructions (`code/referee_checks.py`).

## Claims

Notation as in the Codex file: $N=2^m$, $a=1-2^{R-1}$, $b=-\log_2(2^{1-R}-1)$, $F(x)=bx$ on $[0,a]$, $F(x)=h(x)+R-1$ on $[a,1/2]$, $F(x)=F(1-x)$.

1. **[proved]** *(Upper bound; published, not new.)* For any sequence of RM codes with rates $R_m\to R\in(0,1)$, $A_i\le 2^{N(F(i/N)+o(1))}$ uniformly in $i$. Sources: Abbe–Sberlo–Shpilka–Ye [ASSY23], Thm 14, Cor 6 and Prop 9, based on Samorodnitsky's improved $q=2$ inequality [Sam20] and [HSS21]. An independent proof of that inequality is in [AHO25], Thm 4 with $k=2$. The rate-uniformity repair is given in Details.
2. **[proved]** *(The disproof; known, catalog error.)* For every integer $\ell\ge2$ with $h(2^{-\ell})<1-R$, $\liminf N^{-1}\log_2 A_{\le 2^{-\ell}N}\ge 2R\cdot 2^{-\ell}>0$, while the conjectured value is $0$. This is [ASSY23, Observation 1], the KLP-type construction. The Codex variant with weight exactly $2^{-k}N$ gives the weaker slope $R$; it is correct but not needed.
3. **[proved]** *(Codex Claim 1, verified.)* For every $x\in(0,1/2]$, both $A_{\le\lfloor xN\rfloor}$ and $\max_y|C\cap B(y,\lfloor xN\rfloor)|$ equal $2^{N(F(x)+o(1))}$. The lower bound $bx$ on $(0,a]$ is new as far as I could find.
4. **[proved]** *(Codex Claim 2, verified.)* Let $w_m/N\to x\in(0,1)$ with $D_m=2^{\lceil m/r\rceil-1}$ dividing $w_m$ eventually. Then $A_{w_m}=2^{N(F(\min(x,1-x))+o(1))}$. Weights off this lattice have count $0$; this necessity is the Ax–McEliece divisibility theorem (Codex re-proves it; it should be credited).
5. **[proved]** *(Finite checks.)* The finite inequality underlying Claim 1, $\log_2\sum_{c\in C}(2^\lambda-1)^{|c|}\le H(X\mid Y_{\mathrm{BEC}(\lambda)})$, holds exactly for:
   - 268 random binary linear codes with $n\le12$;
   - RM(1,3), RM(1,4) and RM(2,4);
   - 19 values of $\lambda$ in each case.

   Equality holds for subcube codes. All construction gadgets behave as claimed (see Verification). This is a sanity check, not evidence about asymptotics.

## Details

**1. Upper bound, and the rate repair.** [ASSY23, Thm 14] states that for every binary linear code and every $\lambda\in[0,1]$,
$$\log_2\sum_i A_i(2^\lambda-1)^i\le H(X\mid Y),$$
where $Y$ is the output of $\mathrm{BEC}(\lambda)$ with uniform input $X$ from the code. This is non-asymptotic. [AHO25, Thm 4] states the same for $k=2$; I checked it exactly in Claim 5. Take $\lambda=1-R-\delta$ for fixed $\delta>0$. Then $H(X\mid Y)\le\sum_i H(X_i\mid Y)=N\,P_b$. Kudekar et al. [KKMPSU17] prove that $P_b\to0$ for doubly transitive sequences whose rates converge to $R$, at every erasure probability below $1-R$. Hence $A_i\le 2^{o(N)}(2^{1-R-\delta}-1)^{-i}$; letting $\delta\downarrow0$ gives slope $b$. Two further steps complete the bound:
- The central bound $h(x)+R-1$ is [ASSY23, Prop 9]: apply the same estimate to the dual $\mathrm{RM}(m-r-1,m)$, which has rate $1-R_m$, and then use MacWilliams.
- Complementation by the all-ones word gives the symmetric extension.

This replaces Codex's sentence "replacing $R_m$ by $R$ costs $o(1)$". That sentence is true, but the $o(n)$ in [Sam20, Prop 1.4] is stated for a code family "of rate $R$" and needs this argument. **Version caution:**
- The arXiv v2 of Samorodnitsky–Sberlo (2008.07236, Aug 2020) has the *weaker* slope $2\ln\frac{1}{1-R}$, which is $1.386$ at $R=1/2$, versus $b=1.272$. That constant does not match.
- The sharp constant comes from [Sam20] (arXiv 2010.02721 v1, never journal-published as far as I know), as presented in [ASSY23].
- I read [Sam20, Prop 1.4] in v1: its second bullet's first branch, $|C|/((2-2^R)^{i^*}(2^R)^{n-i^*})$, has exponent exactly $bx$. So both bullets give $F$.

**3. Lower bounds (Codex Claim 1).** I re-derived each step.

(i) *Positivity.* For $0<z\le1$, $Z_0(z)=\sum_c z^{|c|}\ge 2^{k-N}(1+z)^N$. This follows from MacWilliams, since every dual term is nonnegative and includes $v=0$. The same identity gives $Z_y\le Z_0$. I checked both.

(ii) *Tangent bound on list size.* With $z=2^{-F'(x)}\in(0,1]$, the bound $z^{-xN}Z_0(z)\le(N+1)2^{N\max_t[F(t)-F'(x)(t-x)]+o(N)}$ together with concavity of the symmetric $F$ gives $2^{N(F(x)+o(1))}$. $F$ is $C^1$ at $a$ (tangency: $h'(a)=b$, $h(a)-ab=1-R$, checked numerically in part C of the code) and at $1/2$.

(iii) *Central lower bound.* For $a<p<1/2$ and $z=p/(1-p)$, the function $t\mapsto F(t)+t\log z$ has a unique maximum at $p$:
- on $[0,a]$ its slope is $b+\log z=h'(a)-h'(p)>0$;
- on $[a,1/2]$ it is strictly concave with stationary point $p$;
- on $[1/2,1]$ it is smaller by symmetry, since $\log z<0$.

The maximum value is $R-1+\log(1+z)$. Combined with (i) and the uniform upper bound, the dominant index satisfies $j/N\to p$ and $A_j\ge2^{N(F(p)-o(1))}$. This argument is correct.

(iv) *Interpolation.* Take $L$ prefix subcubes of codimension $t$, put an independent word of $\mathrm{RM}(r-t,m-t)$ with relative weight at most $p$ on each, and multiply by the degree-$t$ prefix indicator. This is an injection into $C$. For fixed $t,u$, $k(r-u,m-t)/2^{m-t}\to R$, because the binomial CDF shift is $O((t+u)/\sqrt m)$. Hence $\liminf\ge\lambda F(p)$ with $\lambda\le x/p$ dyadic. Taking the supremum gives $x\sup_{p>a}F(p)/p=x\,F(a)/a=bx$. Correct.

**4. Exact weights (Codex Claim 2).** I checked the block accounting:
- reserve $U$ of fraction $2\epsilon-\epsilon^2$;
- small-correction reserve $\epsilon N$ ($2^s$ blocks) and fill reserve $8\epsilon N$ ($8\cdot2^s$ blocks), which fit outside $U$ for $s\ge4$;
- $B=1-11\epsilon+\epsilon^2$.

The deficit lies in $[(1-B)x-o(1),\,(1-B)x+B\epsilon+o(1)]\cdot N$, which is within $(0,6.5\epsilon]N$ for $x\le1/2$. The deficit is divisible by $D_m$ because each block word is an RM codeword. The gadgets:
- *Bit-1 gadget* (needed only if $2r\ge m$): degree $\lceil m/2\rceil\le r$, support in $U$, weight $\equiv2\pmod4$.
- *Valuation-$j$ gadgets* ($2\le j<d$): degree $L+\max u_i\le r$ eventually, and $u_i\ge m/7$ because $j<d\approx m/2$. The weight formula holds with the parenthesis $\equiv4\pmod8$, and each gadget has size $O(N2^{-m/7})$.

Greedy bit-clearing from $j=\log_2 D_m$ to $d-1$ leaves a positive multiple of $2^d$ below $8\epsilon N$. That remainder is filled by codimension-$r$ subcubes of weight $2^d$ inside the fill reserve. The main-block choices are recoverable from the word, so the map is injective. Count: $2^{BN(F(x)-o(1))}$, using strict increase of $F$ on $(0,1/2]$; then $s\to\infty$. I found no gap.

**Answer to the catalog question.** The conjectured limit is **false** for every $\omega\in(0,a)$ and true for $\omega\in[a,1/2]$. The true limit exists and equals $F(\omega)$.

## Verification

`code/referee_checks.py` (numpy; runs in about 1 s). Output, abridged:

- (A) Finite $q=2$ inequality, checked over all $2^n$ erasure patterns:
  - 268 random codes ($n\le12$), 19 values of $\lambda$: minimum slack $-1.8\times10^{-15}$, i.e. floating-point zero, attained by subcube-like codes.
  - RM(1,4) and RM(2,4): slack $1.1\times10^{-9}$ or more.
  - The subcube code gives equality, as [Sam20] predicts.
- (B1) KLP words for $m=7,r=4,k=3$: 2048 distinct words, all of weight $N/8$.
- (B2) Gadget closed form: no residue or valuation failures for $u_i\in[3,11]$, $j\in[2,11]$. Three explicit gadgets were evaluated pointwise and match.
- (B3) The bit-1 gadget has weight $\equiv 2\pmod 4$ for $m=4,\dots,14$.
- (B4) Full enumeration: RM(2,5), RM(1,6) and RM(2,6) weights are all divisible by $2^{\lceil m/r\rceil-1}$.
- (C) Values of $a$ and $b$, compared with the survey slope $2R$:

| $R$ | $a$ | $b$ | $2R$ |
|---|---|---|---|
| 0.25 | 0.405 | 0.553 | 0.5 |
| 0.5 | 0.293 | 1.272 | 1.0 |
| 0.75 | 0.159 | 2.402 | 1.5 |

  At $R=1/2$, for example, $F(0.1)=0.127$ while the conjectured value is $0$.

What is **not** checked: the asymptotic input from [KKMPSU17], which I take from the literature. At these sizes the $o(1)$ terms dominate, so no numerical test of the limit itself is meaningful. No Lean statement exists (`lean_status: pending`; there is no file under `lean/InfoTheory/Problems/`), so no formal check was possible.

**Recommendations.**
1. Fix the catalog statement in a separate PR. The binomial-for-all-$\omega$ conjecture was already refuted in 2012 (KLP; [ASSY23, Obs. 1]). The natural repaired question, "determine the limit", is answered by Claims 3–4.
2. Retype the Codex file from `full-solution-claim` to `partial-result`. Alternatively, keep it as a resolution of a mis-posed question, with the novelty note: the disproof is known; the matching exponent and lattice statement are new.
3. Add the [ASSY23], [HSS21] and [KKMPSU17] citations to that file, and credit Ax–McEliece for the divisibility.

**Paper-worthiness.** The new content is "the constant-rate RM weight exponent is exactly the concave hull of the random-code exponent". That is a clean, short observation, about 2 pages, built on positivity and subcube gluing over known upper bounds. My scores, on the 0–5 scale used in `REVIEW.md`:

| Axis | Score |
|---|---|
| Correctness | 5 |
| Novelty | 3 |
| Significance | 3 |
| Exposition | — (no draft exists yet) |

That makes it at most a Note. Under the repository Lean gate, a manuscript would need a formalization of [KKMPSU17] and of the [Sam20] inequality, which is not practical now. I recommend no manuscript for the time being.

## Dead ends

- The direct citation route through Samorodnitsky's published IEEE T-IT paper [Sam19, Prop 1.6], and through Samorodnitsky–Sberlo arXiv 2008.07236v2, gives slope $2\ln\frac1{1-R}>b$. That bound does **not** match the lower bound. The sharp constant needs the improved $q=2$ inequality ([Sam20], [ASSY23], [AHO25]).
- Rao–Sprumont-type bounds for transitive codes, $A_{\alpha N}\le 2^{R\,h(\alpha)N}$, are weaker than $F$ at small $\alpha$. They are irrelevant to the matching.

## References

Prior attempt: `2026-12-12-codex-new-r1-h.md` (the only earlier file).

Versions read:

- [Sam20] A. Samorodnitsky, "An improved bound on ℓq norms of noisy functions," arXiv:2010.02721v1, 2020. Read in full: Prop 1.3, Prop 1.4, Lemma 2.3.
- [Sam19] A. Samorodnitsky, "An upper bound on ℓq norms of noisy functions," IEEE Trans. Inf. Theory 66(2):742–748, 2020; arXiv:1809.09696 read (Prop 1.6, Lemma 1.4).
- [SS20] A. Samorodnitsky and O. Sberlo, "On codes decoding a constant fraction of errors on the BSC," arXiv:2008.07236v2 (abstract and statements read). The STOC 2021 version is by J. Hązła, A. Samorodnitsky and O. Sberlo [HSS21]; I did not read it, and cite it only via [ASSY23, footnote to Thm 14].
- [ASSY23] E. Abbe, O. Sberlo, A. Shpilka and M. Ye, "Reed–Muller codes," Found. Trends Commun. Inf. Theory, 2023; author PDF (cs.tau.ac.il/~shpilka/publications/AMSS23.pdf) read. Used: Observation 1, Theorems 9, 13 and 14, Corollary 6, Proposition 9, and §10.2 (open problems).
- [AHO25] O. Abawonse, J. Hązła and R. O'Donnell, "Generalized Samorodnitsky noisy function inequalities, with applications to error-correcting codes," arXiv:2508.06940v1 (Thm 1, Thm 4).
- [KKMPSU17] S. Kudekar, S. Kumar, M. Mondelli, H. D. Pfister, E. Şaşoğlu and R. Urbanke, "Reed–Muller codes achieve capacity on erasure channels," IEEE Trans. Inf. Theory 63(7):4298–4316, 2017. Not re-read; the statement is as cited in [Sam22] and [ASSY23].
- [Sam22] A. Samorodnitsky, "On some properties of random and pseudorandom codes," arXiv:2206.05135v1 (read; Cor 1.5 concerns undetected error, not weight lower bounds).
- [KY26] D. Kougang-Yombi and J. Hązła, arXiv:2604.02994v1 (read; it does not address RM exponents).
- T. Kaufman, S. Lovett and E. Porat, IEEE Trans. Inf. Theory 2012. The lemma number "Lemma 15" in the ICS 2010 version was **not** checked; the construction itself was verified directly (B1).

Novelty search: web searches (Dec 2026) for exact or tight constant-rate RM weight exponents and lower bounds matching Samorodnitsky's bound, plus the sources above. [ASSY23] calls the upper bound "nearly optimal" and lists only the $2R$-slope lower bound. I found no source stating that the bound is exactly tight. This does not rule out folklore.
