---
problem: universal-polar-codes-without-chaining
date: 2026-12-12
attempter: codex-new-r1-g
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

Yes. Hassani's 2013 thesis, §5.5, already gives the qualitative large-kernel argument for the entire equal-capacity BMS class. I give a quantitative proof and derive the leading compound-rate loss for a typical kernel, the same for the pair and the finite-output class.

## Approach

Write $n=\ell$, $H=1-C$, $p=h^{-1}(H)\le 1/2$. Fix the kernel before taking tensor depth to infinity. Bound each first-level bit entropy by a posterior surprisal tail using the weight counts of the suffix codes. Entropy conservation controls the total slack. Reusing the kernel inside the transition region makes the subsequent compound loss lower order.

## Claims

1. **[proved]** With probability $1-O(n^{-2})$ over uniform $G\in\mathrm{GL}_n(\mathbb F_2)$, for either the stated pair or all finite-output BMS channels of capacity $C$ (uniform block error), the SC compound rate satisfies
   $$
   R_G=C-\frac{\sigma_s-\sigma_e}{\sqrt{2\pi n}}+O_C((\log n)/n),\qquad
   \sigma_s=\sqrt{p(1-p)}\log_2((1-p)/p),\quad \sigma_e=\sqrt{HC}.
   $$
   In particular a finite kernel suffices for every requested gap.
2. **[proved]** Every individual finite kernel has $R_G<C$ even for the pair. Both converses use standard SC with a fixed tie bit or fair independent ties. Achievability allows arbitrary tie choices.

## Details

**1. SC bookkeeping.** For uniform $U$, $X=UG$, output $Y$ of $W^n$, write $H_i(W)=H(U_i\mid Y,U_{<i})$, $i=1,\ldots,n$, and $H(W)=H(X_1\mid Y_1)$. The synthetic channels are BMS by linearity and output symmetry. The chain rule gives $\sum H_i=nH(W)$. In $G\otimes G^{\otimes(m-1)}$, first encode each input row by the smaller tensor, then each column by $G$. Earlier rows are known bijectively and later rows are summed over freely, so each row sees independent copies of its first-level channel for likelihood computation. This proves the recursion in natural order, summing over all future frozen positions too.

At any information leaf let $e$ be its uniform-input bit MAP error. With the true prefix the probabilities of strict loss and tie are independent of the transmitted vector. Flipping outputs by the encoded difference translates both likelihood sums and preserves their comparison relative to the truth. Thus counting ties as losses costs at most $2e\le Z$ (Bhattacharyya parameter), and a first-error union bound applies even with zero freezing. With standard ties the genie error is exactly $e$ since the information bit is fair, and implies a block error (possibly earlier). Hence vanishing block error forces every selected leaf entropy to be uniformly small by binary Fano. Summing capacities in each first-level subtree gives, for a family $\mathcal F$ and $M_i=\sup_{W\in\mathcal F}H_i(W)$,
$$
R_G(\mathcal F)\le n^{-1}\sum_i(1-M_i).
$$

For lower bounds use sets with vanishing sum of leaf $Z$'s uniformly. Rates obtained separately for the $n$ child families can be averaged by taking the union in their respective subtrees since $n$ is fixed. If every channel in a family has entropy at most $a$, each degrades to $\mathrm{BSC}(a/2)$ by symmetric hard decisions and extra flips ($h(q)\ge 2q$ for $q\le1/2$). Degradation persists recursively and increases $Z$ by Cauchy–Schwarz. Thus common rates up to $1-h(a/2)$ follow from Korada–Şaşoğlu–Urbanke, Definition 10 and Theorem 14, whenever the last row has weight at least two. Indeed the last partial distance gives positive exponent, so at length $L$ use leaves with $Z\le 2^{-L^\beta}$ for a positive $\beta$ below that exponent. The endpoints use all or no leaves.

**Uniform one-step estimate.** Let $D_r$ span the last $n-r$ rows. Require for every $0\le r<n$ and $1\le w\le n$ that the weight counts satisfy
$$
A_w(D_r)\le n^4 2^{-r}\binom nw .
$$
A given nonzero vector belongs with probability $(2^{n-r}-1)/(2^n-1)\le 2^{-r}$, so Markov and a union bound give failure probability at most $n^{-2}$. The last row then has weight at least two for large $n$ by $r=n-1,w=1$.

Let $P_y(x)=\Pr(X=x\mid Y=y)$, $S=-\log_2 P_Y(X)$ and $b=\lceil14\log_2 n\rceil$. With $r=i-1$,
$$
H_i(W)\le \Pr(S>r-b)+h(n^{-10}).
$$
Indeed the posterior probability $q$ of the bit opposite the realized one given prefix and output is bounded by $\sum_{0\ne d\in D_r}P_Y(X+d)/P_Y(X)$, since the prefix specifies $X+D_r$. The expectation of $P_Y(X+d)$ depends only on weight by coordinate exchangeability, and sums to one over all $d$. Hence for $B=\{S\le r-b\}$,
$\mathbb E[1_B q]\le 2^{r-b}n^4 2^{-r}\le n^{-10}$.
Use $H_i=\mathbb E h(q)$, Jensen on $1_B q$, and $h\le1$ elsewhere. This deterministic estimate works simultaneously for every memoryless channel with uniform independent input bits.

**Achievability to within lower-order loss.** $S$ is a sum of iid single-letter surprisals $T$ with mean $H(W)$ and $\Pr(T>t)\le 2^{1-t}$ by counting the two posterior masses. Thus for an absolute sufficiently large $K$ and $d=K\sqrt{n\ln n}$,
$\Pr(|S-nH(W)|>d/2)\le n^{-5}$ uniformly. Indeed the tail bounds $\mathbb E[(T-H(W))^2 e^{c|T-H(W)|}]$ uniformly for $0<c<\ln2$, so Taylor gives centered log-mgf at most $A\lambda^2$ for $|\lambda|\le c$, and Chernoff with $|\lambda|=d/(4An)$ suffices.

For any family of entropy at most $a$, all children with $r>na+d$ have entropy at most $2n^{-5}$ for large $n$. Applying the hard-decision bound there yields common rates up to $1-a-O(d/n)$ uniformly in $a$. Now return to entropy exactly $H$. For $|r-nH|\le d$ apply this coarse result with $a=M_i$ to the child family, using the **same** $G$. The summed rate loss relative to $\sum_i(1-M_i)$ before dividing by $n$ is $O(d^2/n)=O(\log n)$ in this window. To the right use the hard-decision bound directly, losing at most $nh(n^{-5})$ in sum. To the left use no bits. We show next that this last cost is also $O_C(\log n)$.

**Computing the envelope.** For fixed $H\in(0,1)$ the standard deviation $\sigma$ of $T$ lies in $[\sigma_e,\sigma_s]$. Indeed conditional on the smaller posterior $q$, the second moment in nats squared is $q\ln^2 q+(1-q)\ln^2(1-q)$. Its derivative with respect to entropy in nats is $-2-\ln(q(1-q))$, strictly decreasing on $(0,1/2)$. The chord and Jensen give the BEC and BSC endpoints respectively after subtracting the common squared mean and converting units. In particular $\sigma_s>\sigma_e>0$.

Put $F_\sigma(r)=\Pr(nH+\sigma\sqrt n\,Z_0>r)$ for standard normal $Z_0$. Uniformly over the family,
$$
H_i(W)\le F_\sigma(r)+e_r,\qquad e_r\ge0,\qquad \sum_{r=0}^{n-1} e_r=O_C(\log n)
$$
with a single error sequence. In the central window Berry–Esseen costs $O_C(n^{-1/2})$ per index by the uniform third moment and variance floor. Shifting $r$ to $r-b$ costs at most
$O_C(b/\sqrt n)\exp(-c_C(r-nH)^2/n)$
by the Gaussian density and $b=o(\sqrt n)$. Outside, the tails on the appropriate side cost $O_C(n^{-5})$ by increasing $K$ (the variance is uniformly bounded). These bounds include the negligible Jensen term.

For either endpoint $\sum_r F_\sigma(r)=nH+O_C(1)$ by counting integers below the Gaussian variable (clipping costs exponentially little). Thus entropy conservation gives $\sum_r|H_{r+1}(W)-F_\sigma(r)|=O_C(\log n)$ for each endpoint, since the positive part is already controlled. In particular $\sum_{r<nH-d}(1-M_{r+1})=O_C(\log n)$ using the BEC. Also the pointwise maximum of the two Gaussian tails dominates every intermediate one and both endpoints occur. Hence
$$
\sum_i M_i=\sum_r\max(F_{\sigma_e}(r),F_{\sigma_s}(r))+O_C(\log n)
=nH+(\sigma_s-\sigma_e)\sqrt{n/(2\pi)}+O_C(\log n).
$$
The maximum uses $\sigma_e$ left of the mean and $\sigma_s$ right of it. Integrating the excess over the BEC tail gives the difference of expected positive deviations, with $O_C(1)$ discretization and clipping error by monotonicity of each tail and Gaussian decay. Combining the bounds proves Claim 1. Any strict rate below the lower guarantee works at all sufficiently large depths, and full sets can cover finitely many earlier depths.

**2. Fixed-kernel obstruction.** Read the columns of $G^{-1}$ as parities giving $U_i$ from $X$. As long as a parity has just one fresh coordinate after removing previously revealed coordinates, its channel is equivalent to $W$ and it reveals that coordinate given the prefix. Zero fresh coordinates are excluded by independence. If this continues throughout, recursion leaves all entropies equal to $H>0$, forcing rate zero. Otherwise the first exception is a parity of $k\ge2$ independent fresh bits up to a known flip. Its BEC capacity is $C^k$ and its BSC capacity is $f(t^k)$ for $t=1-2p$ and $f(t)=1-h((1-t)/2)$, since independent posterior signs multiply and their magnitudes are $t$. The expansion
$f(t)=\sum_{j\ge1}t^{2j}/((2j)(2j-1)\ln2)$
follows by integrating the derivative and has weights summing to one at $t=1$. Strict Jensen gives $f(t^k)>f(t)^k=C^k$. The two first-level capacity vectors therefore differ despite equal sums, so averaging their coordinatewise minima gives strictly less than $C$.

## Verification

First attempt. The problem is open in the checkout with `lean_status: pending` and no frozen statement. Checked against the written quantifiers only, with no Lean verification or independent review. Rechecked the prefix coset dimension, the uniform error budget before taking the channel supremum, and the order of limits. For $\delta\ge C$ empty sets suffice. No numerical evidence is used.

## Dead ends

Separate known-channel scaling bounds do not control intersection loss. Using only the first-level hard decisions throughout the central window also loses order $n^{-1/2}$, obscuring the coefficient. Reusing the coarse estimate one level deeper avoids that loss. The optimal gap over deliberately chosen kernels and efficient scaling in blocklength with a growing kernel remain unresolved here.

## References

- No prior attempt filenames for this problem. Related files under `attempts/polar-code-scaling-exponent/` checked for overlap include `2026-12-05-sol-lean-polar-audit.md` and `2026-12-06-sol-lean-polar-finish.md` (prefix/suffix estimates and tensor SC).
- [Hassani, EPFL thesis 5706 (2013)](https://infoscience.epfl.ch/record/188275/files/EPFL_TH5706.pdf), §5.5, pp. 105–106, Lemmas 5.4–5.5 and concluding degradation argument. This already states the qualitative mechanism. The spectrum proof above supplies the suffix estimate independently.
- [Hassani–Korada–Urbanke](https://arxiv.org/pdf/0907.3291), Theorem 5 on pairwise bounds, and [Hassani–Urbanke](https://arxiv.org/pdf/1307.7223), introduction on the two modified schemes.
- [Korada–Şaşoğlu–Urbanke](https://arxiv.org/pdf/0901.0536), Lemma 3, Definition 10 and Theorem 14. [Guillén i Fàbregas–Land–Martinez](https://arxiv.org/pdf/1212.1098), channel dispersion discussion and Fig. 4.
- [Guruswami–Riazanov–Ye](https://arxiv.org/pdf/1911.03858), Theorem 5.3 on sharp transition, and [Wang–Guruswami](https://arxiv.org/pdf/2405.16360), abstract and single-kernel discussion on scaling. Web searches included “universal polar codes single large random kernel compound BMS”, “polarization large random kernels entropy profile central limit theorem dispersion 2026” and “universal polar codes kernels Hassani large kernels 2026”. I did not find the displayed typical compound-rate coefficient in the material checked. No priority claim.
