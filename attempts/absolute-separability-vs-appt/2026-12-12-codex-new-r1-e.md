---
problem: absolute-separability-vs-appt
date: 2026-12-12
attempter: codex-new-r1-e
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Every local minimum of the least partial-transpose eigenvalue on a global unitary orbit becomes separable upon subtracting that eigenvalue times the identity. Thus an entangled APPT state must lie away from the minimizing configurations. For two qutrits the separation is uniform on spectra bounded away from rank loss.

## Approach

I tried to find a counterexample where an APPT orbit touches the PPT boundary. Hildebrand's pure-state test gives an eigenbasis at contact, but arbitrary rotations inside tied eigenspaces could hide entanglement. Local minimality forces those blocks to be scalar except possibly on a rectangular tensor summand.

## Claims

Write $\Gamma$ for partial transpose on the second factor, $f(X)=\lambda_{\min}(X^\Gamma)$ and $g(X)=\min_U f(UXU^\dagger)$, with $2\le m\le n$. Use the unnormalized separable cone, including zero.

1. **[proved]** If $X$ locally minimizes $f$ on its orbit, then $X-f(X)I$ is separable. In particular every APPT state with singular partial transpose is separable.
2. **[proved]** For $n<2m$, every full-rank APPT state with singular partial transpose has a neighborhood in which every PPT state is separable. Consequently for each $\eta>0$ there is $\delta(m,n,\eta)>0$ such that every entangled APPT state $X\ge\eta I$ satisfies $f(X)-g(X)\ge\delta$.

## Details

**1. Rigidity.** Put $t=f(X)$ and take a unit bottom eigenvector $v$ of $X^\Gamma$. In local Schmidt coordinates write $v=\sum_{i=1}^r s_i|ii\rangle$, $s_1\ge\cdots\ge s_r>0$ (use the conjugate basis on the second factor for $X$). For $W=(vv^\dagger)^\Gamma$,
$\operatorname{Tr}(WY)\ge f(Y)\ge t$ locally on the orbit, with equality at $X$. Differentiating along all unitary paths gives $[X,W]=0$. Rotating two common eigenvectors shows that larger $W$ eigenvalues receive weakly smaller $X$ eigenvalues, since an inversion decreases the trace by the product of the two gaps times $\sin^2\theta$.

For every nearby unitary $V$ commuting with $W$, the trace stays $t$, so $(VXV^\dagger)^\Gamma v=tv$. This holds for every such $V$ by real analyticity along $V=\exp(iuK)$ for any Hermitian $K$ commuting with $W$, since each block unitary has such a logarithm.

Diagonalize within the blocks in the standard $W$ basis of $|ii\rangle$ and $(|ij\rangle\pm|ji\rangle)/\sqrt2$ for $i<j\le r$, with eigenvalues $s_i^2,\pm s_i s_j$, respectively. For the corresponding rank-one projectors $P$, the vectors $P^\Gamma v$ are
$$
s_i|ii\rangle,\qquad \pm(s_j|ii\rangle+s_i|jj\rangle)/2.
$$
They are distinct within any nonzero tie. Swapping two assigned eigenvalues and subtracting the vector equations forces equality. When $r<m$, the zero block likewise contains the two signs for $(1,r+1)$ with distinct images (set $s_{r+1}=0$). Any two eigenvalues there can be placed in these slots, forcing scalarity. Thus the original $X$ itself has this diagonal form on the active $r\times r$ system. In particular $|11\rangle$ receives $\lambda_{\min}(X)$, so $t\le\lambda_{\min}(X)$ by its Rayleigh quotient in $X^\Gamma$.

**1. Decomposition.** Set $R=X-tI$. Both $R$ and $H=R^\Gamma$ are positive semidefinite. Write $d_i,a_{ij},b_{ij}$ for the eigenvalues of $R$ on $|ii\rangle$, the minus and the plus vectors, respectively. Put $c_{ij}=(a_{ij}-b_{ij})/2\ge0$ and extend symmetrically. On the span of $|ii\rangle$, $H$ has matrix $M$ with diagonal $d_i$ and off-diagonal $-c_{ij}$. Elsewhere in the active system it has diagonal weights $b_{ij}+c_{ij}$ on both $|ij\rangle,|ji\rangle$. Since $Ms=0$,
$$
M=\sum_{i<j} z_{ij}z_{ij}^\dagger,\qquad
z_{ij}=\sqrt{c_{ij}}\left(\sqrt{s_j/s_i}\,e_i-\sqrt{s_i/s_j}\,e_j\right).
$$
For any $z$, take a product vector $x\otimes y$ with $x_i y_i=z_i$ and $|x_i|=|y_i|=\sqrt{|z_i|}$. Average its projector under diagonal phases $D\otimes\bar D$. Independent uniform phases retain exactly $zz^\dagger$ on the diagonal span and weights $|z_i z_j|$ on $|ij\rangle$ for $i\ne j$. The displayed factors therefore consume exactly $c_{ij}$ per ordered pair. The rest is product diagonal. This includes $r=1$ with the empty sum.

The complement for $r<m$ is scalar and product diagonal. For $r=m<n$ the remaining block $B$ of $R$ acts on $\mathbb C^m\otimes\mathbb C^{n-m}$. Let $p,q$ be its smallest and largest eigenvalues. Ordering gives $d_i,b_{ij}\le p$ and $a_{ij}\ge q$. Hence
$$
0\le {\bf1}^T M{\bf1}\le m p-\binom m2(q-p).
$$
This certifies separability by the eigenvalue-ratio bound of Kondra et al. Here is a direct check. For any Hermitian $L$ nonnegative on products, blocked along the smaller dimension $k$, the trace norm satisfies
$\|L_{ij}\|_1\le\sqrt{\operatorname{Tr}L_{ii}\operatorname{Tr}L_{jj}}$.
Indeed diagonalize a maximizing unitary in $\max_U|\operatorname{Tr}(UL_{ij})|$, use positivity of the scalar two-by-two compression at each basis vector, then Cauchy–Schwarz. Summing gives $\|L\|_1\le k\operatorname{Tr}L$. Thus
$2\operatorname{Tr}(LB)\ge[p+q-k(q-p)]\operatorname{Tr}L\ge0$
by centering $B$ at $(p+q)I/2$ and using $k\le m$. Cone separation proves the assertion, including $p=0$ which forces $B=0$. Partial transpose preserves separability, completing the proof.

**2. Stability.** Now $t=0$, $X>0$ and $r\ge2$ since a product kernel vector would contradict $X>0$. The graph with edges $c_{ij}>0$ is connected. Indeed $d_i>0$ and $Ms=0$ exclude isolated vertices, and any edge $ij$ with $i,j\ne1$ implies edge $1j$ by the ordering of $\pm s_i s_j$ (including scalar ties). Thus $\ker M=\mathbb C s$ by the factorization. All off-diagonal slots have strictly positive slack $b_{ij}$. For $r=m<n$, $k=n-m<m$ gives $p+q>k(q-p)$, so $B-\epsilon I$ is separable for small $\epsilon>0$. Reserve its partial transpose as a fixed separable summand. What remains of $H$ outside the active system is positive scalar whenever present. In particular $H$ has simple kernel $\mathbb C v$.

Let $F_v$ be the cone generated by product projectors supported on $v^\perp$. It spans all Hermitians there by Chen–Đoković, Theorem 6 (normalized dimension $mn(mn-2)$). Choose a basis of such projectors whose product vectors $x\otimes y$ have $\langle v|x\otimes\cdot\rangle\ne0$. These suffice by density. If that functional vanishes, perturb $x$ in a direction annihilating $y$ but with nonzero functional, possible since the contraction map has rank $r\ge2$.

Average the sum of this basis under the phases above, using independent extra phases on unused coordinates of both factors. Call the result $T$. It is interior in $F_v$ relative to all Hermitians on $v^\perp$, since the basis sum is interior and the action preserves a common ball around its translates. It has only a diagonal-span block $N$ with $Ns=0$ and individual product diagonal entries elsewhere.

For small $h>0$, $H-hT$ is still separable. Indeed $M-hN$ remains positive definite on $s^\perp$. Replace every $z_{ij}$ by $(M-hN)^{1/2}M^{-1/2}z_{ij}$ there. These factors reproduce $M-hN$ and vary continuously from the original ones. The phase construction still fits by strict slack in every ordered pair and positivity outside, keeping the reserved summand fixed. Thus $H$ is interior in $F_v$.

For nearby $H'\ge0$, subtract $\lambda_{\min}(H')I$ and take the nearby unit kernel vector $v'$ with phase aligned. The chosen basis products deform continuously into $(v')^\perp$ by adjusting one coordinate of each $y$ using its nonzero functional. Their projectors remain a basis by independence. To see that interior persists, express $H$ as a small positive multiple of the basis sum plus a finite conic combination of other product projectors in $F_v$. Approximate the latter by deformable products using density, absorbing the small error in the strictly positive basis coefficients. Now deform all products, keeping the extra coefficients fixed and solving for the basis coefficients. These stay positive by continuity. Adding back the scalar identity proves the neighborhood assertion for $H'=Y^\Gamma$ with $Y$ PPT.

Finally a sequence violating the gap has a convergent subsequence with full-rank APPT limit and $f=g$ by compactness and continuity. If $f=0$, the neighborhood just proved excludes it. If $f>0$, Claim 1 gives separability with a positive identity summand, hence interior by the trace-norm bound above.

## Verification

First attempt. No prior filenames exist. The problem has `lean_status: pending` and no frozen statement, so I checked the mathematical formulation only. I rechecked zero Schmidt coefficients, tied products, a vanishing complement, and strictness at $n=2m$ where the stability argument loses its guarantee. No numerical evidence or formal verification is used.

## Dead ends

Minimizing $f$ cannot produce an entangled APPT representative. Nor can convexity recover every orbit point from minimizers. Distinct orbit points have the same Hilbert–Schmidt norm, so a proper mixture strictly decreases it. The gap is nonconstructive and does not exclude entanglement elsewhere on the orbit. Equality of AS and APPT remains open here even for two qutrits.

## References

- Searched the repository for absolute separability and APPT, finding only `problems/absolute-separability-vs-appt.md`. Web searches covered “absolutely PPT” with “counterexample”, “boundary”, “singular partial transpose”, and “local minima” with “unitary orbit”. No priority claim. A [secondary listing](https://lefttosolve.com/physics/p/two-qutrit-absolutely-ppt-absolutely-separable) flagged possibly overlapping local work by [Yu](https://zenodo.org/records/24571395) which I could not access.
- [Hildebrand, Lemma 1](https://arxiv.org/pdf/quant-ph/0502170), pure partial-transpose spectrum. [Ahiable, Kothakonda and Winter, §5](https://arxiv.org/pdf/2608.03390), spectral faces. The argument above concerns individual orbit representatives.
- [Tran, abstract and introduction](https://arxiv.org/pdf/2611.01306), purity and orbit minimum, and [Theorem C and §6.1](https://arxiv.org/pdf/2611.01492), inner polytope. [Patra and Hiesmayr, abstract](https://arxiv.org/abs/2610.12000), Bell-diagonal families.
- [Kondra et al., Theorem 1](https://arxiv.org/pdf/2605.29197), ratio criterion. [Chen and Đoković, Theorem 6](https://arxiv.org/pdf/1501.00745), dimension of the separable face for a hyperplane.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
