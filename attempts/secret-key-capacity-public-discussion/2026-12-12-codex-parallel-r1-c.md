---
problem: secret-key-capacity-public-discussion
date: 2026-12-12
attempter: codex-parallel-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain an exact single-letter test for **zero versus positive two-way key capacity** whenever the channel from the honest pair to Eve has matrix rank at most two. This covers arbitrary finite honest alphabets with binary Eve and removes the symmetry restriction in the earlier latent-bit result. An example with three bits and full support has zero capacity and strictly positive intrinsic information. The general capacity formula and the positive values in this class remain open.

## Approach

The frozen equality already has a Lean disproof. For the broader question I tried to make the less-noisy upper bound operationally tight. At zero, the relevant converse certificate would be a channel dominated by Eve whose output makes the honest parties independent. To force such a certificate, I apply the Gohari–Günlü–Kramer (GGK) test to nearly fair local bits after arbitrary independent acceptance filters. The resulting quadratic inequalities constrain the entire line of conditional laws when Eve's channel has rank two.

## Claims

1. **[proved]** For any finite source with zero capacity, under **every** tilt of the law by strictly positive weights $l(X)r(Y)$ followed by normalization, all centered real functions $f(X),g(Y)$ satisfy
   $$
   4\,\mathbb E[fg]\ \le\ \mathbb E[(\mathbb E[f+g\mid Z])^2]. \tag{1}
   $$
   Centering and all expectations refer to the tilted law.
2. **[proved]** Suppose the matrix $P_{Z\mid XY}$ on supported input pairs has rank at most two. Then (1) for all such tilts and functions is also sufficient for zero capacity. Equivalently, zero capacity holds exactly when Eve dominates in the less-noisy order a channel to a variable $J$ with at most two values and $X\perp Y\mid J$. The explicit test below needs only linear algebra and the sign of one univariate polynomial on an interval.
3. **[proved]** If $P$ has zero capacity and meets this rank hypothesis, then $S(P\otimes Q)=S(Q)$ for **every** independent finite companion source $Q$, with capacity measured per joint sample.
4. **[proved]** There exists a full-support binary-binary-binary source with $S=0$ and $I(X;Y\downarrow Z)\ge 1/(45000\ln 2)$ bits.

## Details

### 1. Weak local biases

A positive rate after the tilt implies a positive rate before it by GGK Theorem 3. Indeed each party accepts privately with probability proportional to its weight and announces the acceptance bit. Given the flags, doubly accepted samples are independent with the tilted law. A fixed positive fraction can be used with vanishing shortage probability.

Generate signs $A,B$ with conditional means $\epsilon f(X),\epsilon g(Y)$ using independent private coins and $\epsilon>0$ sufficiently small. Both signs are fair. Write $h_z=\mathbb E[fg\mid z]$, $d_z=\mathbb E[f+g\mid z]$. The GGK Theorem 4 sufficient condition, equation (43) on the matched singleton signs, after multiplying by four is
$$
\mathbb E\sqrt{(1+\epsilon^2 h_Z)^2-\epsilon^2 d_Z^2}
>1-\epsilon^2\mathbb E[fg].
$$
The two sides differ by $\epsilon^2(2\mathbb E[fg]-\mathbb E[d_Z^2]/2)+O(\epsilon^4)$, uniformly by finiteness. Violation of (1) thus yields positive rate.

For the operational convention, GGK (2) and (3) add to the normalized conditional entropy deficit here. Even a sufficiently accurate fixed finite GGK protocol suffices for all sufficiently large lengths. With keys $K_A,K_B$ and Eve's full view $E$, Fano gives $H(K_A\mid K_B)\le 1+e\log_2|\mathcal K|$ for error $e$ (or use $h_2(e)$ in place of $1$). At a fixed positive rate and sufficiently small error and normalized deficit, $H(K_A\mid E)>H(K_A\mid K_B)$. Independent repetitions followed by one-way key agreement on these outputs achieve the positive difference per repetition arbitrarily closely, with leftover input samples discarded. This is the ordinary one-way lower bound in GGK, Section II.

### 2. Exact test and proof

Write $P=P_{XY}$ as a matrix with marginal columns $p,q$. If $P=pq^\top$, capacity vanishes by the unconditional mutual information upper bound. In the remaining cases assume $P$ dependent. If Eve's channel has rank one, (1) already fails by choosing centered indicators with nonzero covariance and adjusting a sign.

In rank two, omit null Eve outputs and write
$$
P_{XY\mid z}=P+t_zD,\qquad \mu_z=P_Z(z),\quad
\sum_z\mu_z t_z=0,\qquad D\ne0.
$$
Indeed the posterior matrices viewed as vectors have linear span of dimension two by Bayes' rule and diagonal rescaling on the support. They have mass one, so lie on an affine line. Set $a=D\mathbf1,\ b=D^\top\mathbf1$, and on the support of $P$ define $u_{xy}=D_{xy}/P_{xy}$. These scores have $P$-mean zero and are nonconstant. Let $I=(\min u,\max u)$.

**Test.** Zero capacity is equivalent to all of the following requirements.

- $a,b$ are nonzero and there are scalars $\kappa>0,\lambda\in\mathbb R$ satisfying
  $$
  P=pq^\top+\kappa ab^\top,\qquad
  D=aq^\top+pb^\top+\lambda ab^\top. \tag{2}
  $$
- For every $v\in I$,
  $$
  \Delta(v)F(v)\ge\kappa,\qquad
  \Delta(v)=1+\lambda v-\kappa v^2,\qquad
  F(v)=\sum_z\frac{\mu_z t_z^2}{1+v t_z}. \tag{3}
  $$

All denominators are positive inside $I$, since $1+t_z u_{xy}\ge0$ on the support and the affine function is one at zero. Clearing them gives the polynomial test, decidable for rational or real algebraic source data by real root isolation. In particular, for two distinct posterior parameters $t_-<0<t_+$ with $s=-t_-t_+$, one has $F(v)=s/[(1+t_-v)(1+t_+v)]$. The quadratic terms cancel after clearing denominators, so checking the resulting affine inequality at both endpoints suffices.

**Necessity from (1).** Let $C=P-pq^\top$ and $\sigma^2=\sum_z\mu_z t_z^2$. Since $a,b$ have zero sums, subtracting the respective means of arbitrary vectors $f,g$ gives
$$
4f^\top Cg\le \sigma^2(f^\top a+b^\top g)^2.
$$
If $f^\top a=0$, scaling $f$ by arbitrary real numbers forces $f^\top C=0$. The same reasoning applies to $g$. Thus $C\ne0$ forces nonzero $a,b$ and $C=\kappa ab^\top$. Choosing the two scalar projections to be $1,-1$ and then $1,1$ shows $0<\kappa\le\sigma^2$. This argument applies under each strictly positive tilt, since invertible diagonal row and column scaling preserves the rank of $P$.

For any tilt let $M=l^\top P r$, $v=l^\top Dr/M$, and $L,R$ be the diagonal matrices of the weights. The new posterior representation has
$$
P'=LPR/M,\quad D'=L(D-vP)R/M,\quad
t'_z=t_z/(1+vt_z),\quad \mu'_z=\mu_z(1+vt_z).
$$
In particular the variance of $t'_Z$ is $F(v)$. By the preceding argument, $C'=P'-p'q'^\top=\kappa'a'b'^\top$ with $0<\kappa'\le F(v)$, where primes denote the corresponding new marginals and directions.

Take $r=\mathbf1$. Then $P'$ has row space $\operatorname{span}\{q,b\}$ by the first identity of (2), since $p,a$ and $q,b$ are independent pairs. This row space also equals $\operatorname{span}\{q',b'\}$ by the same argument applied after tilting. Hence $D^\top l=M b'+vP^\top l$ belongs to $\operatorname{span}\{q,b\}$ for all positive $l$. Such vectors span the whole input space. Interchanging sides gives the analogous column space inclusion in $\operatorname{span}\{p,a\}$. Expanding $D$ in these two bases and imposing its row and column sums yields the second identity of (2).

To determine $\kappa'$, define for any signed matrix $N$
$$
B(N)=(\mathbf1^\top N\mathbf1)N-(N\mathbf1)(N^\top\mathbf1)^\top.
$$
Its $(i,j)$ entry is the sum over $k,h$ of $N_{ij}N_{kh}-N_{ih}N_{kj}$. Each such minor of $UHV^\top$, for two-column $U,V$ and $2\times2$ matrix $H$, scales by $\det H$ relative to $UV^\top$. In the common bases $U=L[p\ a]/M,\ V=R[q\ b]$, the coefficient matrices of $P',D'$ are respectively
$$
\begin{pmatrix}1&0\\0&\kappa\end{pmatrix},
\qquad
\begin{pmatrix}-v&1\\1&\lambda-v\kappa\end{pmatrix}.
$$
Their determinants are $\kappa,-\Delta(v)$. Thus
$$
-a'b'^\top=B(D')=-\frac{\Delta(v)}{\kappa} B(P')
=-\frac{\Delta(v)}{\kappa} C'.
$$
As $C'\ne0$, we have $\Delta(v)>0$ and $\kappa'=\kappa/\Delta(v)$. The bound $\kappa'\le F(v)$ gives (3). Finally, all $v\in I$ occur. The positive weight domain is connected and the ratio $l^\top Dr/(l^\top Pr)$ is continuous. Concentrating the two weights on the row and column of any supported cell approaches its score. This proves necessity throughout $I$, including for sparse sources.

**Sufficiency.** Let $\alpha<0<\beta$ be the roots of $t^2-\lambda t-\kappa=0$, so $\Delta(v)=(1+\alpha v)(1+\beta v)$. By (3) both factors are positive throughout $I$, since they are positive at zero and cannot vanish inside. They are nonnegative at the endpoints. Consequently $P+tD$ is a probability matrix for $t=\alpha,\beta$, including off the support where both matrices vanish. By (2),
$$
P+tD=(p+ta)(q+tb)^\top
$$
at these roots. The factors are the marginals, so these are independent laws.

Choose $J$ supported on the roots with mean zero, with probabilities $\pi_j$, and assign $P_{XY\mid J=j}=P+jD$. This preserves $P$. The two channels on input $(x,y)$ have output laws
$$
W_z(u)=\mu_z(1+t_z u),\qquad V_j(u)=\pi_j(1+j u),\qquad u=u_{xy}.
$$
For arbitrary input distributions the same formulas hold at the mean score $v$. Differentiating the entropies in bits gives
$$
-(\ln 2)\frac{d^2}{dv^2}\big[H(W(v))-H(V(v))\big]
= F(v)-\frac{\kappa}{\Delta(v)}\ge0.
$$
The second term follows from the two-point formula above since $-\alpha\beta=\kappa$. The entropy difference is concave on the closed score interval by continuity. Applying Jensen to the conditional mean scores given any auxiliary $U$ gives $I(U;Z)\ge I(U;J)$ for every input law with those fixed channels. GGK Proposition 1 now gives $S(X;Y\|Z)\le S(X;Y\|J)\le I(X;Y\mid J)=0$. This comparison on supported inputs suffices since no protocol assigns positive probability to any other pair. Conversely the existence of any stated less-noisy certificate implies zero by the same comparison. In the independent case take constant $J$.

### 3. Independent companions

Write $P_J$ for the source obtained by replacing Eve's channel by this certificate. Less-noisy dominance persists after adjoining the companion channel. In fact, in the mutual information comparison condition on the companion Eve output, which is common to both experiments. For each value the two original channels still act on the first pair with unchanged kernels, so the conditional comparison follows from dominance. GGK Proposition 1 therefore gives $S(P\otimes Q)\le S(P_J\otimes Q)$. From $Q$ alone Alice can publicly sample $J$ independently, then both parties can privately sample their own conditional marginals. This produces $P_J$ exactly with the correct Eve view. They may ignore the public $J$ after sampling and run any joint protocol. Thus $S(P_J\otimes Q)\le S(Q)$. Ignoring the first source gives the reverse bound for $P\otimes Q$.

### 4. Three binary variables

Let $Z$ take values $-1/2,1$ with masses $2/3,1/3$ and put, for signs $i,j$,
$$
P(X=i,Y=j\mid Z=t)=\frac{1+(i+j)t/3+ij/25}{4}.
$$
All cells are positive. Here $t_z=z$, $p_i=q_i=1/2$, $a_i=b_i=i/6$, $\lambda=0$, $\kappa=9/25$, and the scores are $0,\pm25/39$. The two-point test gives
$$
\tfrac12(1-9v^2/25)-\tfrac9{25}(1-v/2)(1+v)
=(7-9v)/50>0
$$
on the whole closed interval. Hence $S=0$ with comparison roots $\pm3/5$.

For every degradation of $Z$ to $W$ the conditional law has the same formula at $r=\mathbb E[Z\mid W]$. The conditional total variation from the product of its marginals is $|9/25-r^2|/18$. As $r\ge-1/2$ and $\mathbb E r=0$,
$$
\mathbb E|9/25-r^2|\ge \tfrac1{10}\mathbb E|3/5-r|\ge3/50.
$$
Conditional Pinsker in bits and Jensen give $I(X;Y\mid W)\ge 2(1/300)^2/\ln 2$, uniformly over $W$. This yields Claim 4 without an attainment assumption. The witness reduces Eve's alphabet from three in Pauwels–Gisin–Renner to two. Each alphabet is minimal for a strict gap, since a constant honest variable forces zero intrinsic information and a constant Eve gives $S=I(X;Y)$.

## Verification

I checked the normalization after tilting, the sign of the two determinants, boundary zeros of the output laws, and the operational passage from fixed blocks to all sufficiently large lengths. As an independent arithmetic check of the example, its joint slices in sign order $+,-$ are
$$
\frac1{900}\begin{pmatrix}106&144\\144&206\end{pmatrix},
\qquad
\frac1{900}\begin{pmatrix}128&72\\72&28\end{pmatrix}.
$$
They have masses $2/3,1/3$. The smallest cleared comparison margin is $(7-9\cdot25/39)/50=8/325$.

Sol High (`gpt-6.2-sol`) formalized the intrinsic-information part of Claim 4 in [`BinaryEveIntrinsic.lean`](../../lean/InfoTheory/Solutions/SecretKeyCapacityPublicDiscussionSupport/BinaryEveIntrinsic.lean). The module defines the two rational slices above and proves full support. Its `binaryEve_tv_ge` gives a total-variation lower bound of $1/300$ between the degraded joint law and its conditionally independent product for every finite-output degradation of Eve's bit, including degradations with zero-mass output symbols. The proof sums a signed bound on the absolute slice determinants. Its `binaryEve_intrinsicInfo_ge` applies Pinsker and takes the infimum in Core's `intrinsicInfo` to obtain $1/(45000\ln 2)$ bits.

On 2026-12-12, both the targeted build and kernel replay passed from `lean/`:

```sh
lake build +InfoTheory.Solutions.SecretKeyCapacityPublicDiscussionSupport.BinaryEveIntrinsic
lake env leanchecker InfoTheory.Solutions.SecretKeyCapacityPublicDiscussionSupport.BinaryEveIntrinsic
```

The module's axiom guard passed for the source definition and all three exported theorems. It allows only `propext`, `Classical.choice`, and `Quot.sound`.

Claims 1–3 and the assertion $S=0$ in Claim 4 remain unverified in Lean. The achievability direction needs the GGK positive-rate criterion for Core's operational definition, including the lift from randomized local preprocessing. The converse for this witness still needs a less-noisy comparison for the two binary score channels and its connection to the operational protocol. The existing PGR converse provides a hybrid entropy comparison and a witness-specific operational proof for its trit observation.

The paired Lean proposition concerns equality with the entropy penalty. The existing solution disproves that equality. Here the certificate uses the stronger less-noisy comparison, and the target is the zero set of operational capacity. I checked the protocol in `Core/SecurityStats.lean` and GGK (1)–(3), (24), Theorems 3–4 and (43), plus the comparison in Pauwels–Gisin–Renner Appendix C.

For novelty I searched for “bipartite bound information three bits binary Eve”, “secret-key binary eavesdropper rank two positivity”, “binary Z intrinsic information positive key rate”, and “Pauwels Gisin Renner asymmetric less noisy threshold”. GGK give the general block criterion and the tools for both directions. Pauwels–Gisin–Renner give the less-noisy construction and a binary-binary-ternary example. The earlier December 3 attempt gives the exact transition for a symmetric subclass. I found neither the necessity of a binary less-noisy certificate for every rank-two Eve channel nor the three-bit witness in these sources. This search does not establish priority.

## Dead ends

Trying to infer a positive capacity value from the infinitesimal inequality loses the rate. Even when the strict inequality survives, the generated signs have correlation $\epsilon^2\mathbb E[fg]$, so their unconditional mutual information is only $O(\epsilon^4)$. This cannot certify a matching positive value of a converse by passing to the limit. For higher channel rank, (1) forces the honest covariance matrix to vanish on certain null spaces, but the two scalar projections used in the proof become vectors. I have no construction of a common independent decomposition with the required less-noisy comparison in that case.

## References

- Prior attempts `2026-12-02-codex-open-quantum.md`, `2026-12-02-codex-solve-first.md`, `2026-12-03-codex-attack-public-discussion.md`, `2026-12-03-codex-publication-r2-c-audit.md`, `2026-12-05-sol-lit-audit.md`. See also [the related intrinsic-information attempt](../intrinsic-vs-secret-key-gap/2026-12-03-codex-attack-intrinsic-gap.md) for the median criterion and conditional Pinsker calculation.
- A. Gohari, O. Günlü, G. Kramer, [Coding for Positive Rate in the Source Model Key Agreement Problem](https://arxiv.org/pdf/1709.05174), author version of [IEEE Trans. Inf. Theory, 2020](https://doi.org/10.1109/TIT.2020.2990750), especially Proposition 1, Theorems 3 and 4, equations (24) and (43).
- J. Pauwels, N. Gisin, R. Renner, [Bipartite Bound Information Exists](https://arxiv.org/html/2607.25838v2), v2 (2026), Theorem 1, Outlook and Appendices B–D.
