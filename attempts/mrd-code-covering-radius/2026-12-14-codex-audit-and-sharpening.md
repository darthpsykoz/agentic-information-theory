---
problem: mrd-code-covering-radius
date: 2026-12-14
attempter: codex-audit-and-sharpening
model: GPT-6
type: partial-result
status: unverified
---

## Summary

The literal excess-radius question has the known answer “never.” For the distinct spectrum question, a Fourier argument gives a uniform Poisson approximation for **all** MRD codes, including nonlinear codes, retaining the identities of the agreeing codewords and subspaces. At the critical extension degree it covers every $k=o(n)$, improving the earlier $k=o(\sqrt n)$ range, and forces the singleton spectrum even in some positive-rate regimes.

## Approach

Let $V=\mathbb F_q^n$, $H=\mathbb F_q^m$, $Q=q^m$, $m\ge n\ge2$, $1\le k<n$, and let $C$ consist of $Q^k$ linear maps $V\to H$ at minimum distance $n-k+1$. The *set* $C$ need have no linear structure. Put
$$
t=k+1,\qquad N={n\brack t}_q,\qquad \lambda=N/Q,\qquad R=\lfloor n/(2t)\rfloor.
$$
For uniform $A:V\to H$ form the counting measure $X$ placing one atom at each pair $(U,B)$ with $U$ a $t$-space, $B\in C$ and $A|_U=B|_U$. Compare this with $Y$, consisting of a Poisson$(\lambda)$ number of independent uniform pairs, sampled with replacement.

The earlier direct-sum argument pays for every subspace in a sum of $s$ blocks at the same rate. Here all extra spaces having even one nonzero singular block projection contribute exactly their ordinary mean. For the rest, each additional active block saves a factor $q^{-nk/2}$ before summing over its possible coordinate changes. The saving comes from averaging Fourier coefficients over embeddings, using uniformity of *output* projections as well as input restrictions.

## Claims

1. **[proved]** For every parameter tuple the maximum radius is $n-k$. The catalog's square equality is false. An excess above $n-k$ and a deficit below it are different questions.
2. **[proved]** If $R\ge12$ and $\lambda\le R/8$, then
   $$
   d_{\rm TV}(X,Y)\le e^{-\lambda}\eta_R,\qquad
   \eta_R=3(4/5)^R+(3R+128R^2)(3/8)^R<1.
   $$
   This controls every event in the whole labelled process. The ordinary list size within distance $n-t$ is within $e^{-\lambda}\eta_R+\lambda^2/(2Q^k)$ of Poisson$(\lambda)$ in total variation.
3. **[proved]** In that range every code has radius $n-k$, with fraction $e^{-\lambda}(1+\theta)$ of ambient points at this distance, $|\theta|\le\eta_R$. For fixed $q$, $t=o(n)$ and $m\ge t(n-t)-\log_q(n/t)+7$, the relative error tends uniformly to zero. For instance, when $t\to\infty$ as well and $m=t(n-t)+c$ for fixed integer $c$, the fraction tends to
   $$
   \exp\left(-q^{-c}\Big/\prod_{i=1}^\infty(1-q^{-i})\right).
   $$

## Details

### Claim 1. Direction of the radius bound

Restriction to any $k$-space is injective by minimum distance and bijective by size. Matching there gives $\rho\le n-k$ even for $k=n-1$, when properness gives equality. For attainment embed $V$ in $\mathbb F_Q$ and restrict $\sum_{i=0}^{k-1}a_i x^{q^i}$ for arbitrary $a_i\in\mathbb F_Q$. A nonzero difference has kernel dimension at most $k-1$ by the root bound, giving the size and MRD distance by Singleton. The restriction of $x^{q^k}$ has distance at least $n-k$ by the same argument. Byrne–Ravagnani give a square binary $4\times4$ MRD example of distance four and radius two, reproduced below. The problem file says `lean_status: pending` and searches of the Lean tree found no paired statement. I make no formal or complete spectrum claim.

### Claim 2. Character estimates

Fix a nontrivial additive character $\chi$ of $\mathbb F_q$. For uniform $B\in C$, every rank-$\le k$ nonzero linear test on its entries has mean character zero. Indeed, its coefficient matrix factors through at most $k$ input directions, where the restriction is uniform by Claim 1. Equivalently, if $D:H\to V$ has rank in $[1,k]$, the test $\chi(\operatorname{tr}(DB))$ averages to zero by factoring $D$ through its image. Thus for any rank-$k$ map $J:H\to\mathbb F_q^k$, $JB$ is uniform on all $k\times n$ matrices. Every nonzero test after composition with $J$ still has rank in $[1,k]$, and the characters given by the trace pairing exhaust the dual group by nondegeneracy.

Write $E=\mathbb F_q^t$. For $F:E\to V$ and $P:H\to E$ put
$$
b_P(F)=\mathbb E_B\chi(\operatorname{tr}(PBF)),\qquad
g_P(F)=1_{F\text{ injective}}|b_P(F)|,\qquad
M_P=\mathbb E_F g_P(F)^2
$$
where $F$ in the last expectation is unrestricted uniform. For injective $F$, $b_P(F)=0$ when $0<\operatorname{rank}P<t$, and Parseval gives $\sum_P |b_P(F)|^2=Q^t/Q^k=Q$ because $BF$ is uniform on $Q^k$ distinct maps. For full-rank $P$,
$$
M_P\le \mathbb E_F|b_P(F)|^2
=\Pr_{B,B'}(PB=PB')\le q^{-nk},\qquad
\sum_{\operatorname{rank}P=t} M_P\le Q-1.
$$
Here $B,B'$ are independent. The equality is character orthogonality over all $F$, and comparing the first $k$ rows of $PB$ suffices for the inequality. The last sum uses Parseval only on injections. Keeping these two sampling laws separate matters.

### An extra agreement meeting a direct sum

Call a space good when it contributes an atom, necessarily unique for that space. Its probability is $1/Q$. Take $1\le s<R$ uniform ordered $t$-spaces forming a direct sum $S$, conditioned on all being good. The conditioning leaves their law unchanged because the probability is $Q^{-s}$. On their respective blocks $A$ now agrees with independent uniform $B_i\in C$. Off $S$ the values on a complementary basis remain uniform and independent.

We bound the conditional expected number of **other** good spaces meeting $S$ nontrivially by
$$
\delta_s=2\lambda q^{-n/2}+4s^2 q^{4-n/2}.
$$
A $t$-space meeting $S$ in dimension $1\le j<t$ has conditional agreement probability $1/Q$ since exactly $Q^{k-j}$ codewords fit the intersection and each must match $t-j$ fresh values. The baseline $1/Q$ over all meeting spaces, including internal spaces, costs at most $2\lambda q^{-n/2}$. Indeed the meeting probability is bounded by the expected number of common nonzero vectors,
$(q^{st}-1)(q^t-1)/(q^n-1)\le2q^{(s+1)t-n}$.

Realize the direct family by a uniform injection $E^s\to V$ with blocks $F_i$. Fix an abstract internal $t$-space with a parametrization $x\mapsto(A_i x)_i$ in $E^s$, and put $G=\sum F_i A_i$. Its image is good exactly when $\sum B_i F_i A_i$ belongs to $\{BG:B\in C\}$. For fixed embedding, Fourier inversion of that set's indicator gives conditional probability
$$
Q^{-1}\sum_P \overline{b_P(G)}\prod_i b_P(F_i A_i).
$$
The zero term is the baseline. For any surviving nonzero term $P$ is surjective. Then $F_i A_i P$ has rank equal to that of $A_i$. A nonzero singular $A_i$ kills this term. In the remaining case each active $A_i$ is invertible and their number $h$ is at least two, since the original blocks are excluded.

For these $h$ active indices let $D_i=F_i A_i$. Before conditioning on the joint injection the $D_i$ are independent uniform maps. The probability of joint injection is at least $1-q^{st-n}\ge1/2$ by testing nonzero vectors. On this event all active $D_i$ and their sum are injective. Thus the absolute expected contribution for a fixed $P$, before the factor $1/Q$, is bounded by
$$
2\mathbb E\left[g_P\left(\sum_i D_i\right)\prod_{i=1}^h g_P(D_i)\right]
\le 2M_P^{(h+1)/2}.
$$
Here the right-hand expectation before the inequality uses unrestricted independent maps. With $D_2,\ldots,D_h$ fixed, Cauchy–Schwarz over $D_1$ bounds the translated pair by $M_P$. Each remaining independent factor averages at most $\sqrt{M_P}$. Summing in $P$ and dividing by $Q$ leaves at most $2q^{-nk(h-1)/2}$ in excess of baseline.

There are at most $\binom{s}{h}q^{(h-1)t^2}$ such abstract spaces since the first active projection can be normalized to the identity. Set $z=q^{t^2-nk/2}\le q^{4-n/2}$, using $(t-2)(t+2)\le(t-2)n/2$. Here $n\ge24t\ge48$ and $sz\le(n/4)2^{4-n/2}\le1$. The sum of the excesses is at most
$$
2\sum_{h=2}^s\binom{s}{h}z^{h-1}\le s^2 z e^{sz}\le4s^2 q^{4-n/2}.
$$
For $s=1$ the internal sum is empty. This proves the expected count bound, averaged over the direct family and its labels.

### From extra agreements to the process law

Use one variable $u_i$ for every pair $i=(U,B)$ and the sum of absolute coefficients as norm. For a realization, write the generating monomial as the product of $1+(u_i-1)$ over occurring indices in fixed order. Expand until the selected indices first fail directness or reach size $R$, then leave all later factors unexpanded. The later product is a monomial of norm one. Each selected difference costs at most two.

Every direct family of $j$ pairs occurs with probability $Q^{-tj}$, so its expected count summed over unordered families is at most $\lambda^j/j!$. Branches stopping at size $R$ while direct cost at most $(2\lambda)^R/R!$. For branches stopping on failure after $s<R$ direct selections we can count all unordered direct prefixes with a distinguished extra occurring index, dropping the ordering restriction. Summing over labels first gives precisely the uniform good-space conditioning above. Two labels at the same space cannot co-occur. These branches therefore cost at most $2\delta_R e^{2\lambda}$, using the displayed formula for $\delta_s$ at $s=R$ as a majorant.

Unstopped terms agree with the direct tuples in the exponential series for $Y$, namely $\exp(\sum_i Q^{-t}(u_i-1))$. At order $j<R$ the fraction of omitted ordered tuples is at most $2j q^{-n/2}$ by the same meeting estimate for independent uniform spaces with replacement, also counting repeated indices. Thus the coefficient norm of the difference of the laws is at most
$$
(2\lambda)^R/R!+\sum_{j\ge R}(2\lambda)^j/j!
+(4\lambda q^{-n/2}+8R^2 q^{4-n/2}+2R q^{-n/2})e^{2\lambda}.
$$
This upper bounds total variation, which is half that norm. The tail ratios are at most $1/4$. Multiplying by $e^\lambda$, using $R!\ge(R/e)^R$, $n\ge4R$ and $q\ge2$, gives at most
$$
3(e^{9/8}/4)^R+(3R+128R^2)(e^{3/8}/4)^R\le\eta_R.
$$
Both terms of $\eta_R$ decrease from $R=12$ onward and $\eta_{12}<1$. Counting distinct codeword labels in $X$ gives the actual list by rank-nullity. The analogous count for $Y$ differs from its total only if two samples share a codeword, with probability bounded by the expected number $\lambda^2/(2Q^k)$ of such pairs.

### Claim 3. Consequences

Emptiness is exactly distance $n-k$ by Claim 1. Its probability under $Y$ is $e^{-\lambda}$, so the error bound proves positivity. The Gaussian product gives $\lambda\le4q^{t(n-t)-m}$ since $\prod_{i\ge1}(1-q^{-i})>1/4$ (keep the first two factors and bound the remaining product below by $1-\sum_{i\ge3}2^{-i}$). The stated window gives $\lambda\le n/(32t)\le R/8$ for $n/t$ large. For $m=t(n-t)+c$ the numerator product $\prod_{i=0}^{t-1}(1-q^{i-n})$ tends to one by geometric summation, giving the limit. Even $t\le n/64$ suffices at $m=t(n-t)$, since $R\ge32$. For $(q,n,k,m)=(2,4096,63,258048)$ the exact product gives $3<\lambda<7/2$, $R=32$, and the earlier truncation cutoff was zero.

## Audit of earlier attempts

- [2026-12-12-codex-new-r1-c.md](2026-12-12-codex-new-r1-c.md). The projection exposure is legitimate because the selected vectors have independent first projections after one linear constraint. The candidate is uniform before revealing the first codeword. The expected kernel count includes the coincident-codeword case. For $k<j<t$ the geometric sum requires $m>n$ and vanishes as a case when $t=k+1$. The toggling remainder charges at most one unpaired prefix per terminal direct family. The constants $6+4\lambda$ and $R\ge6$ pass, including $t=2$. The original statement only controls emptiness. Its cutoff $n/(2t^2)$ loses a factor $t$ against the new cutoff.
- [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md). Restricting to a $(k-1)$-space gives exactly $Q$ matches, including the center. At distance $2r$ complementary projected images give the intersection count, and the row-space cap applies when the list has at least two elements. At $q=r=2,n=4$ the volume is $35Q^2-90Q+56$, the pair intersection is $560$, and the cap is five. Consequently the excess coefficients are $112$ and $280$ multiplying $(Q-1)/Q^3$, yielding $403/4096$ at $Q=32$ for the lower bound. The one-overlap comparison gives $(32^4-32\cdot33016+31\cdot560)/32^4=9424/1048576$. Intersecting planes account for $315$ line pairs. For the other $280$, a third plane is a scalar graph and the stabilizer has order one or three. The two-to-one count follows from transitivity and $560/(28\cdot10)=2$. The formulas for $N_3+10N_5$ and the corrected excess follow. The two product kernels, including the extra relation in degree seven, agree with the claimed polar ranks. At degree eight the missing degree-seven monomial excludes any extra relation. The radius conclusion for four columns is already obtainable from the earlier ball bound.
- [2026-12-14-codex-scheduled.md](2026-12-14-codex-scheduled.md). The Moore argument concerns fixed $r=n-k-1\ge2$, a different regime. The finite Dickson map satisfies the Bertini hypotheses using sections $1,D_0,D_1$. The derivative test includes $q=2$ since $q-2=0$. A rank-deficient projection must be dense in its image by the translation argument. For the one-extra-equation step a repeat with a different mark needs distinct hypersurfaces, ensured by excluding proportional syndromes. The degree product and dimension drop yield the stated conditional bound, since $j=O(n)$ and $jQ^{-1/4}=o(1)$. The variance exponent after Chebyshev is $3/2-r\le-1/2$. The truncation constants give $2ew/R\le6e/200<1/10$ eventually. The two-list diagonal argument and the Markov threshold leave room for the proposed $b$. In the subfield calculation the full-rank factor is $1-s^{-2}+O(s^{-3})$, the conditional hit factor is $\lambda(1-s^{-1})+O(s^{-3})$, and the deficient-rank miss contributes only $O(s^{-3})$. This gives the printed sign $+(\lambda-1)/s^2$. The pair-moment argument at $r=2$ proves order $1/s$, with no claim of a sharp coefficient.

## Verification

Run from the repository root with assertions enabled.

```sh
python3 -B attempts/mrd-code-covering-radius/code/check_four_column_deep_holes.py
python3 -B attempts/mrd-code-covering-radius/code/rectangles.py
python3 -B attempts/mrd-code-covering-radius/code/verify_mrd_audit.py
```

All three passed with Python 3.14.3. The first reproduced the six incidence profiles and direct counts 30 and 7,812. The second reproduced all eight stored syndrome counts for $n=4,5,6,7$ and the rank-count tests. The [independent checker](code/verify_mrd_audit.py) uses only the standard library. It exhausts all 65,536 square matrices for the four generators in the UCD example, obtaining distance counts $(16,3600,61920)$. It constructs a nonlinear binary $6\times4$ MRD code by switching between $cz$ and $cz^4$ according to cube membership over $\mathbb F_{64}$ modulo $x^6+x+1$. It tests all 4,096 output matrices $P$, the 210 input injections, and 13,762,560 complementary graph tests. The largest full-rank projected collision probability was $49/2048<1/16$ and the graph hit fraction was $659/20480$. This small case tests the Fourier steps outside the final theorem's size range using its actual injection probability. The exponential inequalities and the large binary example use exact rationals. None of these finite tests verifies the general theorem in Lean.

## Dead Ends

Adding a center at distance $d$ violates Singleton, so an excess cannot be constructed. The square example cannot simply be enlarged by adding zero rows since this loses MRD cardinality. Stacking independent square codes with translated lower blocks also fails to force a deficit when a lower block has maximum radius. Fix a top codeword as the received top block and choose a deepest point for its lower block. All different top words already have distance at least $d$, while matching the top still costs $d-1$.

The Fourier argument needs direct prefixes. When $t>n/2$ even two such spaces cannot be direct. A universal Poisson assertion in that range would also contradict the subfield limit of the Dec. 14 attempt. The general rectangular deficit problem remains open here.

## Novelty Check and references

Searches included “MRD codes covering radius less than d-1 rectangular”, “Poisson MRD codes rank metric deep holes distribution list size random received word”, “Gabidulin list-size distribution”, “Fourier nonlinear MRD row projection” and “rank metric evasive spaces covering radius”. I found no uniform law for the labelled process or matching growing-$k$ cutoff in the primary material inspected. This is a bounded search, with no claim of priority.

- Gadouleau and Yan, [IEEE Trans. Inf. Theory 54(9), 3873–3883 (2008)](https://mrgadouleau.webspace.durham.ac.uk/wp-content/uploads/sites/187/2021/04/GY_IT2008-packing_covering_rank.pdf), published PDF, §§IV–V, Propositions 5, 6 and 8, Corollaries 2 and 8–9. These cover ball intersection, sphere covering and the Gabidulin comparison. The covering section is V.
- Byrne and Ravagnani, [SIAM J. Discrete Math. 31(2), 927–944 (2017)](https://doi.org/10.1137/16M1091769). The [UCD manuscript](https://researchrepository.ucd.ie/server/api/core/bitstreams/48a97b21-2451-4fcc-91de-e5a73e79e0a2/content) has §7, Corollary 37 and Example 38. The [arXiv v1](https://arxiv.org/pdf/1608.08755) labels them §6, Corollary 33 and Example 34. The UCD copy has its own pagination. These numbers are version-specific.
- Gruica, Ravagnani, Sheekey and Zullo, [J. Combin. Des. 32, 642–678 (2024)](https://doi.org/10.1002/jcd.21953), inspected [arXiv v2](https://arxiv.org/pdf/2207.01027), §6, Proposition 6.5 and Theorem 6.7. The graph count for $k=1$ at full graph dimension requires $\lambda<1$ to force the largest radius. Bonini, Borello and Byrne, [J. Algebraic Combin., published text](https://link.springer.com/article/10.1007/s10801-023-01269-9), Theorems 3.5 and 4.3, give the syndrome interpretation and the corresponding first-moment obstruction for extension-field-linear codes. Claim 2 applies at $\lambda>1$ with no code linearity hypothesis.
- Fang, Wang and Wan, [Finite Fields Appl. 54, 216–229 (2018)](https://doi.org/10.1016/j.ffa.2018.08.008), inspected [arXiv v3](https://arxiv.org/pdf/1711.11202), §§3–4 including Proposition 7, treat special interpolants. The [Bartoli et al. v2](https://arxiv.org/pdf/2603.27748) introduction treats lengthening. [Marino, Neri and Vallefuoco v1](https://arxiv.org/pdf/2610.11926), introduction and §5, discuss extension-field-linear covering. These are distinct from the random-center process.
- [Yuan and Zhu v1](https://arxiv.org/pdf/2612.01276), Theorem 1.1, concerns random Gabidulin codes and a worst-case average-radius guarantee. Its hypothesis $n\ge4L\lceil\log_q(L+1)\rceil/\varepsilon$ excludes $\varepsilon=1/n$. The process theorem fixes an arbitrary code and randomizes the center.
- For the Dec. 14 geometric proof I checked [Stacks Project, Lemma 37.32.3](https://stacks.math.columbia.edu/tag/0G4C) and [Lachaud–Rolland v2, Corollary 2.2](https://arxiv.org/pdf/1405.3027). Neither geometric result is needed for Claims 1–3 here.

## IEEE T-IT Publication Triage

**PROMOTE to Full Paper** as a candidate for formalization. The basis is the uniform marked process theorem and the quantitative expansion of the singleton-spectrum range. The routine maximality correction carries no novelty credit. The Lean gate remains open and no manuscript is authorized by this assessment.

| Axis | Score | Assessment |
|---|---:|---|
| Correctness | 4/5 | Complete mathematical argument and independent exact tests. The required kernel verification for 5/5 is outstanding. |
| Novelty | 4/5 | Averaging projected Fourier energy controls all internal graphs at a cost per active block and yields the full labelled law. |
| Significance | 4/5 | Covers all sublinear $k$ at criticality and forces the radius even for $k+1\le n/64$ there, uniformly over nonlinear codes. |
| Exposition | 4/5 | The output-projection estimate isolates the key mechanism and the range has explicit constants. |

### Strongest Case for Rejection

The maximality premise was already refuted, the direct-family truncation existed in the earlier attempts, and the new theorem concerns very tall matrices. It gives no rectangular deficit example, no sharp threshold and no universal law at fixed positive rate. A submission framed as a general radius classification would fail. The case for a full paper rests on the new control of internal subspace dependencies and the stronger distributional conclusion for an arbitrary deterministic code. Before drafting, formalize the collision identity, the injection conditioning and the stopped expansion with labels, then obtain a separate adversarial review.
