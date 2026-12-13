---
problem: mac-error-exponent
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on `2026-12-12-claude-opus-5-5-bec-edge-affine.md` (commit f3a198b2). I found no false claim. Claims 1–7 and 9 are **CONFIRMED** as stated, up to one definitional repair in Claims 4–6: the code classes are empty for most $n$ unless $k_1$ is tied to $\lceil nR_1\rceil$. Claim 8 remains `[heuristic]` as labelled, and my independent search found no counterexample. The main exact result, Claim 3, holds on the boundary edge $R_1=1$, which lies outside the problem's interior scope, as the attempt says itself. It is a two-line reduction to the known BEC(1/2) reliability function. Claims 4–6 hold only for restricted code classes. The catalog problem stays open. My verdict on paper-worthiness is **none**: neither a Full Paper nor a Note at the *IEEE T-IT* bar.

## Approach

I re-derived every `[proved]` claim line by line. I wrote an independent script from scratch; it does not import the attempt's code. The script runs exact finite checks, including exhaustive ones where feasible, and recomputes every quoted number at high precision. I also read the primary sources I could reach by legitimate routes and checked the novelty statements against them.

## Claims

1. **[proved]** Claim 1 (error identity $P_c=|\mathrm{image}|/(M_1M_2)$ and the collision characterisation) is **CONFIRMED**. On a sum-1 coordinate the two preimages are swapped, so $x_1\oplus x_1'=x_2\oplus x_2'=d$ with $\mathrm{supp}(d)\subseteq\mathrm{supp}(x_1\oplus x_2)$. "Another codeword pair" correctly excludes $d=0$, which is the case of duplicated codewords.
2. **[proved]** Claim 2 (distance-spectrum converse) is **CONFIRMED**. The output determines $y=x_1\oplus x_2$, and class $y$ has at most $\min(N_y,2^{n-|y|})$ outputs. I checked it exhaustively over all 65,025 pairs of nonempty sets for $n=3$ (tight in 22,261 of them) and on 1,500 random multiset pairs with $n\le6$.
3. **[proved]** Claim 3 (edge $R_1=1$: $\min P_e$ equals the optimal error of an $M_2$-word code on BEC(1/2), so $E(1,R_2)=1-h(R_2)$ on $[1/3,1/2)$) is **CONFIRMED**. The critical rate of BEC($\epsilon$) is $(1-\epsilon)/(1+\epsilon)=1/3$. The low-rate sandwich $D(2/3)+1/3-R_2\le E\le1-h(R_2)$ is correct but not the best available. Through the equivalence, every known BEC(1/2) low-rate bound (expurgated and others) transfers to this edge.
4. **[proved]** Claim 4 (systematic $C_1$) is **CONFIRMED WITH A DEFINITIONAL REPAIR**. The finite-$n$ inequality and the exponent derivation are correct. The repair concerns the definition of $E_{\rm sys}$. The problem fixes $M_1=\lceil2^{nR_1}\rceil$, and this equals $2^{k_1}$ only when $nR_1\in(\log_2(2^{k_1}-1),k_1]$. For most $(n,R_1)$ the class is therefore empty and $E_{\rm sys}$ is undefined. Defining it along $k_1=\lceil nR_1\rceil$, or along $n$ with $nR_1\in\mathbb Z$, fixes this with no change to the bounds.
5. **[proved]** Claim 5 (affine $C_1$: $D(s)\le E_{\rm aff}\le R_1D(s/R_1)$) is **CONFIRMED** with the same repair as Claim 4.
6. **[proved]** Claim 6 (pinching) is **CONFIRMED**. The `[sketch]` part for $E_{\rm sys}$ is **CONFIRMED as a sketch**: the expansion checks out and the numerics converge.
7. **[proved]** Claim 7 (monotonicity and $E\ge D(s)$ for $s\le2/3$) is **CONFIRMED**. It is elementary, and $\max\{D(s),E(1,R_2)\}=D(s)$ is immediate because $s\ge1-R_2$.
8. **[heuristic]** Claim 8 (uniform product inputs maximise $\rho H_{1+\rho}(X_1+X_2)$) remains a heuristic. I found no counterexample: an $801^2$ grid plus multistart local optimisation over 300 values of $\rho\in(0,1]$ gives a largest excess of $4.4\times10^{-16}$. The closed form of the sum-rate term, $D(s)$ for $s\le2/3$ and $s-\log_2(3/2)$ beyond, is **CONFIRMED** exactly. Majorization does not give a proof: at $p_1=p_2=0.6$ the output law is $(0.16,0.48,0.36)$, which does not majorize $(1/4,1/2,1/4)$.
9. **[proved]** Claim 9 ($C_*=343.78$) is **CONFIRMED**. To 30 digits, $C_*=343.776492178090424731247964968$, which is $119.14\times(2/\ln2)$. The $343.8\,\delta^2$ upper bound still rests on the unrefereed converse in `2026-12-12-codex-new-r1-g.md`.

## Details

**Claim 2.** Classes $y$ are disjoint in output space. Off $\mathrm{supp}(y)$ we have $z_i=2x_{1,i}$, so there are at most $2^{n-|y|}$ outputs per class. Then $\sum_{|y|=w}\min(N_y,2^{n-w})\le\min(MP(W=w),\binom nw2^{n-w})$, and the rest follows.

**Claim 3.** The distinct words of any $C_1$ with $|C_1|=2^n$ form a subset of the cube, so $\mathrm{img}(C_1+C_2)\subseteq\mathrm{img}(\{0,1\}^n+C_2)$ with the same denominator. When $C_1$ is the cube, $S=\mathrm{supp}(X_1\oplus X_2)$ is a uniform subset independent of $X_2$, and $z\leftrightarrow(S,x_2|_{S^c})$.

- Converse: in Claim 2, the terms with $w\ge n-\log M_2+1$ each keep a factor $\ge1/2$.
- Achievability: for $C_2$ drawn without replacement, $P(x_2\oplus d\in C_2)=(M_2-1)/(2^n-1)$, so the exponent is $\min_\sigma D(\sigma)+(1-R_2-\sigma)_+$. This equals $D(1-R_2)$ exactly when $1-R_2\le2/3$, since $D'(\sigma)=\log_2\frac{\sigma}{1-\sigma}<1$ for $\sigma<2/3$.
- Both bounds are limits, so the limit exists on $[1/3,1/2)$.
- The expansion is $D(\tfrac12+t)=\tfrac1L(2t^2+\tfrac43t^4+\dots)$, so $1-h(\tfrac12+\delta)=\tfrac2L\delta^2(1+\tfrac23\delta^2+\dots)$. The ratio to $(2/L)\delta^2$ is 1.0068, 1.000067 and 1.0000007 at $\delta=0.1$, $0.01$ and $0.001$ (R7).

**Claim 4.** For fixed $x_2$, $(X_1\oplus x_2)_J$ is uniform, so $W\ge_{\rm st}\mathrm{Bin}(k_1,\tfrac12)$.

- $h(\omega)+1-\omega$ has derivative $\log_2\frac{1-\omega}{\omega}-1<0$ exactly for $\omega>1/3$, so the subtracted sum is $2^{-n(D(x)+x-s)+o(n)}$.
- The binomial term is $2^{-k_1D(x/R_1)+o(n)}$ when $1/2\le x/R_1<1$.
- At $x=s$ the condition $R_1D(x/R_1)<D(x)+x-s$ fails whenever $R_1<1$, because $R_1D(s/R_1)>D(s)$. So $x$ must sit strictly above $s$. The attempt states this correctly.

Checked exactly in R3: 600 random systematic codes with *nonlinear* parity and $n\le7$, every $w_0$, checking both the stochastic domination and the finite bound.

**Claim 5.** I re-derived (A1) and checked it.

- $N_y=m_{c(y)}$ because $V$ is linear, so $C_1$ has no repeats and each admissible $x_2$ has exactly one partner.
- Every coset has a representative vanishing on an information set.
- $(1-2^{n-|y|}/m_c)_+\ge\frac12$ when $|y|\ge n-\log m_c+1$.
- The small classes carry less than $2^{-n\varepsilon}M_2$ messages in total, and the threshold arithmetic uses $\log M_2\ge nR_2$.

R4 checks (A1) exactly on 800 random affine instances with $n\le7$. It also checks the $\varepsilon$-form bound in 4,000 cases, 1,123 of them non-vacuous, with $s:=2-k_1/n-\log_2(M_2)/n$.

Achievability uses three facts:
- $X_1=mG\oplus b$ is uniform and independent of $G$.
- $C_1=x_1\oplus V$, so $x_1\oplus d\in C_1\iff d\in V$, and this event has probability $(2^{k_1}-1)/(2^n-1)$ independently of $(X_1,X_2)$.
- $C_2$ is independent of $C_1$.

These give $P(\mathrm{err}\mid W)\le\min(1,2^{W-ns})$. R5 enumerates the exact ensemble averages for $n=3$, over all 2-dimensional affine $C_1$ and every $C_2$ drawn without replacement, and checks them against the union bound.

Sanity check against known zero-error facts: the $C_1$ linear and $|C_1|=2$, $C_2=\{00,01,10\}$ zero-error pair has $s=0.71>R_1=0.5$. Claim 5 is vacuous there, as it must be.

**Claim 6.** $s/R_1-\tfrac12=(\delta+\gamma/2)/(1-\gamma)$. The relative error of the stated expansion is $7.4\times10^{-5}$, $6.7\times10^{-7}$ and $1.5\times10^{-6}$ at $(\delta,\gamma)=(10^{-2},10^{-3})$, $(10^{-3},10^{-5})$ and $(10^{-3},10^{-3})$.

The table matches: the ratios are 1.0000, 1.1036, 1.2227 and 16.956 at $(1,0.45)$, $(0.999,0.491)$, $(0.99,0.46)$ and $(0.75,0.70)$. The attempt quotes 1.10, 1.22 and 17.

For the $E_{\rm sys}$ sketch, my bisection finds the smallest admissible $x$ at 50-digit precision. The ratio $E_{\rm sys}^{\rm up}/((2/L)\delta^2)$ is:
- along $\gamma=\delta^2$: 1.198, 1.037, 1.011, 1.003 and 1.001 at $\delta=10^{-1},3\cdot10^{-2},10^{-2},3\cdot10^{-3},10^{-3}$;
- along $\gamma=\delta^{1.5}$: 1.730, 1.224, 1.110, 1.057 and 1.032.

Both tend to 1. My own expansion of $R_1D(x/R_1)-(2/L)(\delta+\kappa)^2=\Theta(\gamma(\delta+\gamma))$ supports $\kappa=\Theta(\gamma(\delta+\gamma))$.

**Claim 7.** Keep the $M_1'$ rows with the smallest conditional error and leave the decoder unchanged. The errors of the surviving pairs do not change. Monotonicity in $M_k$, hence in $R_k$ with $M_k=\lceil2^{nR_k}\rceil$, holds for both the liminf and the limsup versions.

Context the attempt omits, which is not an error: $E=+\infty$ on the part of the interior dominated by zero-error rate pairs. Concatenated uniquely decodable pairs reach sum rate $\tfrac16\log_2240\approx1.3178$ (Mattas–Östergård 2005, as recorded in `problems/zero-error-mac-adder.md`). The lower bound $D(s)$ therefore matters only near the face. There $3/2-\delta>1.3178$, so no conflict arises.

**Claim 8.** For a deterministic channel, $W^{1/(1+\rho)}=W$, so $E_0=\rho H_{1+\rho}(Y)$. Time sharing, whether as a $Q$-average of $E_0$ or as $-\log$ of a $Q$-average of $2^{-E_0}$, is at most $\max_q E_0$.

With uniform inputs, $E_0(\rho)=1+\rho-\log_2(1+2^{-\rho})$. The stationarity condition gives $2^{-\rho}=(1-s)/s$, the value is $1-h(s)$ for $s\in[1/2,2/3]$, and at $\rho=1$ it is $s-\log_2(3/2)$. These agree with the 200,001-point $\rho$-grid to $10^{-9}$ (R6).

The user-1-only Gallager term with uniform i.i.d. inputs is $\max_\rho\rho(1-R_1)=1-R_1$, as stated. Near the face, in the cusp $\gamma=o(\delta^2)$, this term is the binding one for the i.i.d. ensemble, so sampling without replacement matters there.

**Claim 9.** $A=1.88539008178$, $K_0=3.06078843807$, $k_0=18.8063455766$. The positive root of $r^2-\tfrac{k_0\sqrt{K_0}}2r-k_0(A^{-1}+K_0/2)=0$ gives $C_*=r^2=343.7765\ldots$. Everything is computed in 50-digit decimal arithmetic.

**Finite-$n$ illustration at the edge (R9).** I computed the exact converse and the achievability ensemble average for $n=260$, $1000$ and $4000$. Their normalized exponents approach $1-h(R_2)$ from above, at $R_2=0.4$ (0.0305 and 0.0300 against 0.0290 at $n=4000$) and at $R_2=0.45$ (0.0085 and 0.0083 against 0.0072). Convergence is slow, $O(\log n/n)$, as expected.

## Verification

All checks are in `attempts/mac-error-exponent/code/referee_adder_edge_checks.py`. It uses seed 13122026, runs in about 8 s, and needs only the standard library plus numpy and scipy for R6. I also ran the attempt's own `adder_edge_checks.py` as a separate script. All of its checks pass, and its quoted numbers agree with mine.

What the checks do *not* establish:
- The asymptotic claims rest on the written proofs, which I re-derived by hand.
- R6 is a floating-point search, not a certificate, so Claim 8 stays `[heuristic]`.
- I did not re-referee the converse of `2026-12-12-codex-new-r1-g.md`.

No Lean statement exists for this problem (`lean_status: pending`), and no Lean was run.

**Novelty assessment.** I compared the attempt with the sources below.

- **Claim 3.** The adder–BEC(1/2) correspondence at the corner is textbook at the capacity level. I have not found the exponent-level equality $\min P_e=\min P_e^{\rm BEC}$ stated explicitly. It is a two-line consequence of $\mathrm{img}(C_1+C_2)\subseteq\mathrm{img}(\{0,1\}^n+C_2)$ plus the classical BEC reliability function above $R_{\rm crit}=1/3$, so I rate it folklore-level.
- **Claim 2.** XOR-class counting is the standard tool in the zero-error adder literature (Urbanke–Li; Ordentlich–Shayevitz; Austrin et al.). Its average-error, distance-spectrum form appears new to me but is elementary.
- **Claims 4–6.** These look new. The systematic/information-set device is a uniform-measure strengthening of shattering. Ordentlich–Shayevitz's "soft Sauer–Perles–Shelah" lemma gives only multiplicity (every pattern on $S$ appears at least $2^{n\beta}$ times), not uniformity. Its shattered sets have size about $n\,h^{-1}(R_1)$, which is far below $n(\tfrac12+\delta)$. The route the attempt's dead ends point to, extending Claim 4 to arbitrary $C_1$ through partitions into systematic pieces combined with a genie argument, therefore fails with Sauer–Shelah-sized pieces.

**Paper-worthiness (IEEE T-IT bar).**

| Axis | Score |
|---|---|
| Correctness | 5/5 |
| Novelty | 2/5 |
| Significance | 2/5 |
| Exposition | 3/5 |

The exact result sits on the boundary and is a reduction to a 1960s single-user result. The interior results hold only for restricted code classes, chosen for analysability rather than operational relevance. The open target, matching bounds on an open interior set near the face, is untouched. Verdict: **no manuscript**. A Note would become plausible only together with a refereed general converse that pins the constant, for example a verified and sharpened version of the codex converse.

**Strongest case against my own verdict.** Claims 4–6 give the first converse I know of at the $\delta^2$ scale with the *exact* constant $2/\ln2$ at interior rates, in the cusp $\gamma=o(\delta)$, even if only for a code class. If the class restriction could be removed in the cusp $\gamma=o(\delta)$, the result would become significant.

**Catalog note (not edited; outside my write scope).** `problems/mac-error-exponent.md` says that on the binary adder MAC "structured linear codes beat random i.i.d. expurgation (Nazari–Anastasopoulos–Pradhan 2014)". I could not substantiate this:
- The numerical section of arXiv:1010.1303 uses a *noisy* binary-output MAC with $W(0|00)=0.99$, $W(1|01)=W(1|10)=0.99$ and $W(0|11)=0.5$. It contains no adder MAC and no linear-code comparison.
- The linear-codes-beat-expurgation result is Haim–Kochman–Erez (ISIT 2012; arXiv:1207.1345), and it concerns *modulo-additive* MACs, not the integer adder.

The attempt's flag is correct, and a statement-fix to the catalog is recommended.

## Dead ends

- **A proof of Claim 8 by majorization fails.** The output law $(0.16,0.48,0.36)$ at $p_1=p_2=0.6$ does not majorize $(1/4,1/2,1/4)$, yet its Rényi-2 value is still smaller. A proof would need a direct two-variable argument, for example convexity in $p_2$ for fixed $p_1$ plus symmetry. I did not complete it.
- **Extending Claim 4 to arbitrary $C_1$ via shattering fails.** A genie that reveals which systematic piece of a partition of $C_1$ was used gives $P_e(C_1,C_2)\ge\sum_j\frac{|C_1^{(j)}|}{M_1}P_e(C_1^{(j)},C_2)$, which is valid. But Sauer–Shelah or soft-SPS pieces have dimension about $n\,h^{-1}(R_1)\approx n(\tfrac12+O(\sqrt\gamma))$. The bound $\mathrm{Bin}(k,\tfrac12)\ge n(\tfrac12+\delta)$ then needs $k/n>\tfrac12+\delta$ and costs far more than $\delta^2$. The obstruction is the same one the attempt records for the XOR route: the $v$-part is uncontrolled.

## References

Prior attempts:
- `attempts/mac-error-exponent/2026-12-12-claude-opus-5-5-bec-edge-affine.md`, the target of this report.
- `attempts/mac-error-exponent/2026-12-12-codex-new-r1-g.md`, whose constant only was evaluated here.
- `attempts/mac-error-exponent/code/adder_edge_checks.py`.

Sources read, with the versions:
- A. Nazari, A. Anastasopoulos, S. S. Pradhan, "Error exponent for multiple-access channels: Lower bounds," arXiv:1010.1303. I read the ar5iv HTML in full, including the numerical section. The journal version is IEEE Trans. Inf. Theory, 2014; I did not read it.
- E. Haim, Y. Kochman, U. Erez, "Distributed structure: Joint expurgation for the multiple-access channel," arXiv:1207.1345v1. I read the abstract and arXiv page; the arXiv page lists the related DOI 10.1109/TIT.2016.2515720, and I did not read the journal version. The conference version is "Expurgation for discrete multiple-access channels via linear codes," ISIT 2012.
- O. Ordentlich, O. Shayevitz, "A VC-dimension-based outer bound on the zero-error capacity of the binary adder channel," arXiv:1412.8670 (ISIT 2015). I read the ar5iv HTML, specifically Lemma 2 and Theorem 1.
- A. El Gamal, Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v1, MAC chapter. I read the local PDF for the binary erasure MAC example.
- A. Nazari, S. S. Pradhan, A. Anastasopoulos, "Error exponent for multiple-access channels: Upper bounds," IEEE Trans. Inf. Theory, 2015 (DOI 10.1109/TIT.2015.2424959). I saw only the abstract and index metadata. I did not verify the claim that the sphere-packing bound is $+\infty$ for this deterministic channel beyond the standard observation that $D(V\|W|P)<\infty$ forces $V=W$.
- M. Rezazadeh, J. Font-Segura, A. Martinez, A. Guillén i Fàbregas, "Multiple-access channel with independent sources: Error exponent analysis," arXiv:1805.11315. I saw the abstract only. It concerns joint source–channel exponents and is not relevant to the adder channel-coding exponent.

Not read (paywalled, no legitimate open copy located): Gallager, "A perspective on multiaccess channels" (IEEE T-IT 1985); Pokorny–Wallmeier (1985); Liu–Hughes (IEEE T-IT 1996); Haroutunian (1975); Dueck (strong converse). None of the attempt's claims depends on them except the form of $E_0$ in Claim 8, which I re-derived.

Searches (2026-12-13):
- "multiple-access channel error exponent binary adder linear codes expurgation"
- "Nazari Pradhan Anastasopoulos Error exponent for multiple-access channels: upper bounds"
- "Rezazadeh Font-Segura Martinez Guillén i Fàbregas multiple access channel error exponent"
- "Ordentlich Shayevitz VC-dimension outer bound zero-error binary adder"
- "binary adder channel one user uncoded other user sees binary erasure channel error exponent"

None of them turned up an adder-MAC exponent result that anticipates Claims 2–6.
