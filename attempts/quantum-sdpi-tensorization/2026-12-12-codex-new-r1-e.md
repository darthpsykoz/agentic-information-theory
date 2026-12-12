---
problem: quantum-sdpi-tensorization
date: 2026-12-12
attempter: codex-new-r1-e
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

The global identity is false by Hirche, Rouzé and Stilck França (HRSF), Lemma 3.10. Two independent half-erasure channels give $3/4>1/2$ even on diagonal states. I also obtain equality in the upper bound of HRSF (3.56) and a quantitative strict increase under repetition for classical-input channels with possibly noncommuting outputs.

## Approach

Both hypotheses may correlate the inputs. Repeat a single classical label and vary its prior infinitesimally to retain the best single-use divergence ratio. Write $\eta=\eta_D$ and let $c(N)$ restrict its supremum to commuting **input** pairs. Assume input dimensions at least two.

## Claims

1. **[proved]** For the quantum erasure channel $E_e$ with erasure probability $e$, $\eta(E_e^{\otimes n})=1-e^n$ (HRSF). The unrestricted identity-ancilla supremum in related question (i) equals one for every channel.
2. **[proved]** For a qubit erasure channel,
   $1-e+e c(N)\le\eta(E_e\otimes N)\le 1-e+e\eta(N)$.
   Both bounds coincide for every classical-to-quantum (cq) channel and every unital qubit channel. In particular for $D_p(\rho)=(1-p)\rho+pI/2$ the value is $1-e+e(1-p)^2$.
3. **[proved]** Put $f_n(x)=nx/(1+(n-1)x)$ and
   $F(s)=\int_0^1 s/[1-(1-s)u^2]\,du$ with $F(0)=0$. For all integers $n\ge1$,
   $$\eta(N^{\otimes n})\ \ge\ F(f_n(F^{-1}(c(N)))).$$
   Thus whenever $c(N)=\eta(N)\in(0,1)$, every $n\ge2$ beats one use. For classical channels and unital qubit channels the stronger bound $f_n(\eta(N))$ holds.

## Details

**Claim 1.** $E_e(\rho)=(1-e)\rho\oplus e|*\rangle\langle *|$ is CPTP by random transmission or replacement. Relative entropy of blocks with identical weights is the weighted sum of block divergences, by taking logarithms on supports. Condition on the surviving subset. Its marginal divergence is at most the input divergence by data processing and vanishes for the empty subset. For $\rho=|0^n\rangle\langle0^n|$ and $\sigma=(\rho+|1^n\rangle\langle1^n|)/2$ every nonempty subset retains exactly $\log 2$, the input divergence. This proves equality including $e=0,1$. Measuring first in the computational basis gives the same example for classical erasures. For $N\otimes\mathrm{id}_2$, fix the first input and vary only the second between $|0\rangle\langle0|$ and $I/2$. The ratio is one, maximal by data processing.

**Claim 2.** The transmitted branch contracts by at most one, the erased branch by at most $\eta(N)$ after tracing out the erased input (HRSF, Lemma 3.9). For the reverse estimate, $c(N)$ can be computed using mixtures of just two orthogonal pure states. Indeed, simultaneously diagonalize the inputs with laws $P,Q$, discard zero $Q_i$, and set $r_i=P_i/Q_i$. Decompose $Q$ into vertices of the polytope of laws $q$ with $\sum r_iq_i=1$. Each vertex has at most two positive entries by the two linear constraints. The input divergence for $(rq,q)$ is linear in $q$, while the output divergence is convex by joint convexity. Thus some vertex with positive denominator has at least the original ratio (zero denominators give zero numerators). This extends the Ordentlich–Polyanskiy argument to quantum outputs.

Copy that binary index to the erasure input in orthogonal states under both laws. Input divergence is unchanged. In the surviving branch reading the index recovers it all, and the erased branch gives exactly the original output divergence. Take the supremum.

For a cq map $N(\rho)=\sum_i\rho_{ii}\tau_i$, dephasing preserves outputs and only decreases input divergence, so $c=\eta$. For a unital qubit channel with Bloch matrix $T$, Hiai–Ruskai, Theorem 6.1, gives $\eta=\|T\|_{\rm op}^2$. Along a maximizing unit direction $v$, take Bloch vectors $hv,0$. The divergence is $h^2/2+O(h^4)$ and the output replaces $h$ by $h\|T\|_{\rm op}$. This proves $c=\eta$ with commuting outputs too. Setting $e=1/2$ gives exactly the upper endpoint in HRSF (3.56).

**Claim 3.** Fix a binary restriction from Claim 2 with output states $A,B$. For $0<q<1$ set $S=qA+(1-q)B$, $H=\sqrt{q(1-q)}(A-B)$. On the support of $S$ define
$$
M_u X=((1+u)SX+(1-u)XS)/2,\qquad
g(u)=\langle H,M_u^{-1}H\rangle
$$
using the Hilbert–Schmidt inner product. The local divergence ratio at $q$ is $a=\int_0^1g(u)\,du$. Indeed the second derivative of $\operatorname{Tr}S\log S$ in direction $H$ sums $|H_{ij}|^2$ times the divided difference of $\log$ at eigenvalues $\lambda_i,\lambda_j$ (differentiate the logarithm via its resolvent integral). This difference is the uniform average of $2/[(1+u)\lambda_i+(1-u)\lambda_j]$ over $[-1,1]$, and $g$ is even. The input Hessian in the corresponding direction is one. The supremum of these local ratios over restrictions and priors equals $c(N)$. Small perturbations give one direction. For the other, integrate both Hessians on the segment from reference to alternative with weight $1-t$, since divergence is the first-order Taylor remainder of negative entropy. Pure alternatives follow by continuity on the reference support, and a pure binary reference admits no positive finite ratio.

Repeat the index $n$ times, replacing $A,B$ by $A^{\otimes n},B^{\otimes n}$ in $S,H,M_u,g$ (subscript $n$). Fix $u$, put $X=M_u^{-1}H$, and write $g=g(u)$. Then $\operatorname{Tr}SX=0$, $\operatorname{Tr}HX=g$. Consequently under the binary prior, $\operatorname{Tr}AX,\operatorname{Tr}BX$ are centered with second absolute moment $g^2$. For $Y=\sum_{k=1}^n X_k$ acting on individual factors,
$$
\langle H_n,Y\rangle=ng,\qquad
\langle Y,M_{u,n}Y\rangle=ng+n(n-1)g^2.
$$
Each diagonal term uses the marginal $S$ and each cross term factors conditional on the label, for either left or right multiplication. Cauchy–Schwarz gives $g_n(u)\ge f_n(g)$, trivially also for $g=0$. If $S_n$ is singular, compress $Y$ to its support first. This preserves the numerator and can only decrease the two nonnegative quadratic terms $\operatorname{Tr}S_nYY^*$ and $\operatorname{Tr}S_nY^*Y$. The same one-site calculation gives $g^2\le g$ by $|\operatorname{Tr}AX|^2\le\min(\operatorname{Tr}AX^*X,\operatorname{Tr}AXX^*)$ and likewise for $B$.

To remove dependence on $g$, write $r_s(u)=s/[1-(1-s)u^2]$ for $u<1$. Pairing reciprocal denominators for $ij,ji$ shows $g$ is a mixture of $r_s$ with $s=4\lambda_i\lambda_j/(\lambda_i+\lambda_j)^2$. Each pair's weight is its contribution at $u=1$, including diagonal terms once. Add weight $1-g(1)$ at $s=0$. Hence $g$ is nondecreasing and
$$
g'(u)\le \frac{2u}{1-u^2}g(u)(1-g(u)),
$$
by averaging the equality for each $r_s$ and using concavity. Choose $s=F^{-1}(a)$, possible since $F$ is continuous strictly increasing from zero to one by dominated convergence and pointwise order. For $0<a<1$, $0<g(u)<1$ on $[0,1)$, and the differential inequality makes $\log(g/(1-g))-\log(r_s/(1-r_s))$ nonincreasing. Thus $g-r_s$ changes sign only from positive to negative, with integral zero. Since
$$
f_n(g)-f_n(r_s)=\frac{n(g-r_s)}{(1+(n-1)g)(1+(n-1)r_s)},
$$
the multiplier is nonincreasing, so the integral is nonnegative (subtract its value at a crossing). Equal functions and endpoint means are immediate. Now $f_n(r_s)=r_{f_n(s)}$. Integrate the bound for $g_n$ and pass to the supremum by continuity. For commuting $A,B$, $g$ is constant, giving $f_n(a)$ directly. This applies to classical channels and the maximizing qubit direction above.

## Verification

First attempt. The problem is open in the catalog with `lean_status: pending` and no paired Lean file. This is an unverified mathematical disproof of the written question only. I checked support compression, limiting priors, and the endpoints $c=0,1$. As a sign check, for a binary symmetric channel with crossover $p$ at uniform prior, the repeated pair agrees with probability $(1+(1-2p)^2)/2$, and only agreements carry bias, of magnitude $2|1-2p|/(1+(1-2p)^2)$. Their mean squared bias is exactly $f_2((1-2p)^2)$, consistent with (6.20) below. No numerical computation was used.

## Dead ends

Product hypotheses give a weighted average of the individual ratios. Allowing a correlated reference invalidates the catalog's classical premise. For noncommuting outputs, Jensen gives $\int f_n(g)\le f_n(a)$, the wrong direction for a lower bound. The crossing argument avoids this. I have no general reduction of noncommuting inputs to $c(N)$, so strict two-use growth for every channel with intermediate coefficient remains outside this argument. The broader divergence comparisons in (ii) are also left open here.

## References

- No earlier files in this attempt directory. Related checks included `problems/sdpi-kl-vs-chisq-equality.md` (fixed versus global coefficients) and the Hessian argument in `attempts/quantum-capacity-depolarizing/2026-12-06-gemini-4-neon-less-noisy-separation-and-qss.md` (a different channel comparison).
- [Hirche, Rouzé and Stilck França, Quantum 6, 862 (2022)](https://quantum-journal.org/papers/q-2022-11-28-862/pdf/), Lemmas 3.9–3.12 and (3.56), also checked in the [author version](https://arxiv.org/pdf/2011.05949). Lemma 3.11 fixes a product reference.
- [Hiai and Ruskai](https://arxiv.org/pdf/1508.03551), Theorems 6.1 and 7.1. [Ordentlich and Polyanskiy](https://arxiv.org/pdf/2010.01987), Theorem 1 and proof. [Polyanskiy and Wu](https://arxiv.org/pdf/1508.06025), BSC repetition argument after (39).
- [Cao](https://arxiv.org/pdf/2608.13204), Proposition 4 disproves even fixed-product-reference tensorization in general. [Hirche, George, Nuradha and Wilde](https://arxiv.org/pdf/2608.27171), §4, Corollaries 10 and 14 and (6.20), including the repeated qubit depolarizing lower bound.
- Web searches covered quantum SDPI tensor powers, erasure–depolarizing product bounds, binary reduction, BKM contraction and repetition lower bounds. I did not find the general cq bound or equality in (3.56) in the checked passages. No priority claim.
