---
problem: regularized-relative-entropy-entanglement-additivity
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I prove cross-state additivity for **any two Werner states**, including different dimensions and the entire single-copy nonadditive regime. More generally, a symmetry assumption reduces additivity to pairing each state with its complex conjugate. I also find the sharp single-copy threshold for a Werner state to be additive with every partner, giving a second regularized result without symmetry on the partner.

## Approach

Write $E=E_R$, $e=E_R^\infty$, $h(X)=\max_{\sigma\in\mathrm{SEP}}\operatorname{Tr}X\sigma$, and use bits. Always group all Alice systems against all Bob systems. I tried to combine two asymptotically optimal tests by Cauchy–Schwarz. This gives a test against a conjugate pair on each side. To control its exponent, I use typical sector counts and append a sublinear number of maximally mixed copies.

Call a state $r$ eligible if there are nonzero orthogonal projections $P_i$ summing to identity such that
$$
\mathcal T(X)=\sum_i\operatorname{Tr}(P_iX)P_i/\operatorname{Tr}P_i
$$
is a mixture of local unitary conjugations and $\mathcal T(r)=r$. This includes invariant states of multiplicity-free local unitary representations by Schur's lemma. Write $\bar r$ for entrywise conjugation in product bases and $c(r)=e(r\otimes\bar r)/2$.

## Claims

1. **[proved]** For eligible $r,s$, every joint state $z$ with these marginals satisfies $e(z)\ge c(r)+c(s)$. Thus full product additivity within this class is equivalent to $c(r)=e(r)$ throughout the class. In particular additivity holds if each is locally unitarily equivalent to its conjugate. This covers all pairs of Werner states and all pairs of states diagonal in tensor products of the qubit Bell basis.
2. **[proved]** Let $W_x$ be the $d\times d$ Werner state with swap expectation $-x$, $0\le x\le1$, $d\ge2$. Put $a=1/(d-1)$, $p=(1+x)/2$, $u=\min(x,a)$ and $L(x)=p\log(1+u)+(1-p)\log(1-u)$, with zero terms omitted. For any joint state $z$ with first marginal $W_x$ and remaining marginal $s$,
   $$
   E(z)\ge E(s)+L(x),\qquad e(z)\ge e(s)+L(x).
   $$
   The first bound is attained by $W_x\otimes W_1$ for every $x$. Hence $E$ is additive with every partner exactly for $x\le a$ in this range, and $e$ is additive with every partner at least for $x\le a$.

## Details

**1. Reflection and sector counts.** For arbitrary positive $X,Y$,
$$
h(X\otimes Y)^2\le h(X\otimes\bar X)h(Y\otimes\bar Y).
$$
Indeed a unit product vector across the grouped cut reshapes to $M=A\otimes B$ from the second space to the first, with each local matrix of Hilbert–Schmidt norm one. Its expectation is $\operatorname{Tr}X M\bar Y M^\dagger$. Take tensor products of thin singular value decompositions to write $M=UDV^\dagger$. Apply Hilbert–Schmidt Cauchy–Schwarz to $D^{1/2}U^\dagger XUD^{1/2}$ and $D^{1/2}V^\dagger\bar YVD^{1/2}$. Their squared norms are product-vector expectations for $X\otimes\bar X$ and $\bar Y\otimes Y$ using $UDU^\dagger$ and $VDV^\dagger$, respectively. Both matrices still factor with unit local Hilbert–Schmidt norms. This also handles unequal dimensions.

Let $p_i=\operatorname{Tr}rP_i$. Let $T_n$ sum the tensor-sector projectors whose counts $k_i$ satisfy $|k_i-np_i|\le n^{2/3}$, requiring zero counts for absent symbols. Its acceptance on $r^{\otimes n}$ tends to one by Chebyshev. I claim
$$
-\log h(T_n\otimes\bar T_n)\ge n e(r\otimes\bar r)-o(n).
$$
Choose a maximizing separable state. Some pair of accepted count lists $k,l$ has probability $b\ge h(T_n\otimes\bar T_n)/(n+1)^{2m}$ for $m$ sectors. Twirl each copy independently by $\mathcal T$ or its conjugate. This preserves separability and the probabilities, and makes the state a classical mixture of products of normalized sectors.

Set $N=n+\lceil n^{3/4}\rceil$. Append $N-n$ maximally mixed copies on each side of the pair, then independently permute the two lists uniformly by coordinated local permutations. The resulting separable state is uniform over strings conditional on each pair of counts, with exactly the same within-sector states as the target $(r\otimes\bar r)^{\otimes N}$. Every target-typical pair at length $N$ dominates $k,l$ coordinatewise for large $n$, since $(N-n)p_i>N^{2/3}+n^{2/3}$ for each fixed positive $p_i$. Thus each such pair has comparison probability at least $b q_{\min}^{2(N-n)}$, by prescribing one padding string per list, where $q_{\min}=\min_i\operatorname{Tr}P_i/\dim(AB)>0$. Mix this comparison state equally with the full maximally mixed state to give every count pair probability at least $q_{\min}^{2N}/2$.

Relative entropy now reduces exactly to classical divergence of count pairs. Bounding it by cross entropy, typical pairs cost at most $-\log b+O(N-n+1)$ and the atypical contribution is $o(N)$ by the floor and vanishing tail probability. Hence
$$
N e(r\otimes\bar r)\le E((r\otimes\bar r)^{\otimes N})\le -\log b+o(n),
$$
proving the claim. No postselection of a separable state was assumed to preserve separability.

Use $T_n$ and the analogous test for $s$ jointly. Their joint acceptance on $z^{\otimes n}$ tends to one by the union bound. Reflection gives separable acceptance at most $2^{-n(c(r)+c(s))+o(n)}$. Binary data processing gives the desired lower bound after division by $n$, since acceptance $v$ against alternative probability $w$ costs at least $-v\log w-1$. Product upper bounds follow by tensoring separable alternatives. Conjugation preserves eligibility and $e$, and $e(r^{\otimes2})=2e(r)$ by the defining limit, proving the equivalence and the local-unitary case. Werner twirling uses $U\otimes U$ with the real symmetric and antisymmetric projections. Independent bilateral Pauli twirls dephase in the real Bell product basis by their distinct joint characters.

**2. A sharp bound with arbitrary side systems.** Let $F$ be swap, $P_\pm=(I\pm F)/2$. For a separable alternative $\sigma$ on the grouped cut put $\sigma_\pm=\operatorname{Tr}_{AB}(P_\pm\sigma)$. For $0\le t\le a$,
$$
(1+t)\sigma_-+(1-t)\sigma_+\le \tau
$$
for some separable state $\tau$ on the remainder. By convexity consider a pure product across the cut. Choose a common basis on $A,B$ diagonalizing Alice's reduced state and write the local vectors as $\sum_i|i\rangle a_i$ and $\sum_i|i\rangle b_i$. Thus the $a_i$ are orthogonal. The left side is $I-tF$ filtered by the local maps with columns $a_i,b_i$ (the matrix is real in this basis). Add $t\sum_i|ii\rangle\langle ii|$ before filtering. The filtered trace becomes one because the filtered swap and diagonal sum both have trace $\sum_i\|a_i\|^2\|b_i\|^2$.

The enlarged operator is separable. For each $i<j$ take $t$ times the phase average of the unnormalized product projector on
$(|i\rangle+\zeta|j\rangle)\otimes(|i\rangle-\zeta|j\rangle)$ over fourth roots of unity. This supplies the two negative swap entries and $t$ on each of the four diagonal positions. The remaining diagonal coefficients are $1-(d-1)t$ on $ii$ and $1-t$ elsewhere, all nonnegative. Local filtering preserves this decomposition.

Measure the two sectors and retain the remainder, obtaining blocks $z_\pm,\sigma_\pm$. Rescale the comparison blocks by $1\mp t$ respectively, then forget the sector. Data processing and log monotonicity give
$$
D(z\|\sigma)\ge p\log(1+t)+(1-p)\log(1-t)+D(s\|\tau).
$$
Indeed the rescaling extracts exactly the displayed logarithms from the block divergence. Data processing for the rescaled comparison follows by normalizing it and restoring its log trace. Take $t=u$ by a limit if needed. Iterate on the $n$ first marginals of $z^{\otimes n}$ and divide by $n$ for the regularized bound.

For sharpness, $E(W_x)=1-H_2(p)$ by sector measurement (separable antisymmetric weight at most $1/2$) and comparison with $W_0$, the twirl of orthogonal vectors. For $x\le a$ this equals $L(x)$, so product alternatives suffice. For $x>a$ necessarily $d>2$. Independently twirl both pairs of the grouped product $|\Phi_d\rangle_{AA'}|\Phi_d\rangle_{BB'}$ of normalized maximally entangled vectors. Its probabilities in sectors $--,+-$ are $((d-1)/(2d),0)$ since the swaps have means $1/d$ and their product has mean one. Mix with $W_0\otimes W_0$, whose corresponding probabilities are $(1/4,1/4)$. The segment contains
$$
\left(\frac{p}{2(1+a)},\frac{1-p}{2(1-a)}\right)
$$
by evaluating at $x=a,1$. The target $W_x\otimes W_1$ has probabilities $(p,1-p)$ there and no others, giving divergence $1+L(x)$. Strict loss versus the sum follows since the log expression is uniquely maximized at $t=x$ on $[0,1]$.

## Verification

First attempt. The problem was open with `lean_status: pending` and no paired frozen statement. I checked the written grouped cut only. No Lean verification or independent review. I rechecked the rectangular singular vectors, zero-probability sectors, $d=2$ endpoint, and $x=1$, which gives the known two-copy value $\log(2d/(d-1))$. No numerical evidence is used.

## Dead ends

The strict loss in Claim 2 fails to disprove regularized additivity for **every** $x$ by Claim 1. The antisymmetric partner itself loses under regularization for $d>2$. For general states discarding one factor only gives $h(T\otimes\bar T)\le h(T)$ for an effect $T$, losing a factor of two in the desired exponent. Reflection does not repair that loss. The count argument requires a local randomization erasing the within-sector information. For example, dephasing $|00\rangle$ in the basis consisting of $|01\rangle,|10\rangle$ and $(2|00\rangle+|11\rangle)/\sqrt5,(|00\rangle-2|11\rangle)/\sqrt5$ leaves coherence $6/25$ between $00$ and $11$ and hence a negative partial-transpose eigenvalue $-6/25$. I have neither a replacement for arbitrary states nor a proof of conjugate-pair equality in general. Unrestricted additivity remains open here.

## References

- No prior attempt directory. Related repository checks included `attempts/quantum-squashed-entanglement-faithfulness/2026-12-03-codex-attack-squashed.md` (swap effects for squashed entanglement) and `attempts/npt-bound-entanglement/2026-12-02-codex-open-quantum.md` (Werner distillability).
- [Vollbrecht and Werner, §V](https://arxiv.org/pdf/quant-ph/0010095), especially (63)–(69), for invariant reductions and the antisymmetric example. [Zhu, Chen and Hayashi, Appendix (97) and Proposition 23](https://arxiv.org/pdf/1002.2511) for the conjugated vectorization identity and overlap bound.
- [Cope, Goodenough and Pirandola, (19) and §IV](https://arxiv.org/pdf/1804.07775) cover identical Werner copies, including $e=E$ through $x=2/d$. [Rubboli and Tomamichel, Table 1 and §6.2](https://arxiv.org/pdf/2211.12804) give the single-state formula and exclude Werner states from their listed arbitrary-partner guarantee.
- [Beigi, Rubboli and Tomamichel, introduction, Example 3 and Werner discussion](https://arxiv.org/pdf/2507.05696) explain the failure of positive-polar closure for SEP. Their Werner result there concerns the Rains set. I also checked [the 2026 PPT catalysis preprint, (S49)–(S55)](https://arxiv.org/pdf/2608.20063) and [Brinster et al., introduction](https://arxiv.org/pdf/2609.20698) for the distinction between PPT and SEP.
- I searched for regularized relative entropy of entanglement full additivity and counterexamples, Werner strong additivity with arbitrary partners, transpose-depolarizing output norm multiplicativity, and complex conjugation in geometric entanglement. I did not find the cross-Werner conclusion or sharp arbitrary-partner threshold in the sources checked. No priority claim.
