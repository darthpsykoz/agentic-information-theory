---
problem: discrete-entropy-power-inequality
date: 2026-12-11
attempter: codex-serial-r1
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

For two independent summands I obtain the Gaussian entropy power bound up to $O((1+h)e^{-2h})$ nats, where $h$ is the smaller input entropy. For consecutive i.i.d. sums I improve the December 8 simultaneous threshold from $\exp(O(\eta^{-5/2}))$ to $\exp(O(\eta^{-2}))$ for errors $\eta/n$, using the earlier structural lemmas.

## Approach

I checked Tao (21) against the frozen statement. Liu Theorem 1.2 plus the December 2 truncation already gives the fixed-order assertion by hand. I tried to remove the inverse theorem by comparing the largest masses of a discrete convolution with central intervals of a continuous convolution. This works for order one, including unequal laws. At higher orders I instead use the entire range of carry shifts in the spectral recurrence and contract the information in just the last jitter.

## Claims

Use nats and independent finite-entropy integer variables. Put $S_j=\sum_{i=1}^j X_i$ for copies of $X$, $\delta_n=H(S_{n+1})-H(S_n)$ and $b_n=\frac12\log(1+1/n)$.

1. **[proved]** For $x=H(X)\ge y=H(Y)$, $t=\min(1,e^{2-y})$ and $R(t)=\frac{t^2}{4}(1+\log(4/t^2))$,
   $$
   H(X+Y)\ge \tfrac12\log(e^{2x}+e^{2y})-R(t).
   $$
   Thus $\delta_1\ge b_1-O((1+x)e^{-2x})$. Even for unequal inputs the deficit is at most $O(\sqrt{1+x}\,e^{-x})$ by taking the minimum with $\frac12 e^{-2(x-y)}$ from $H(X+Y)\ge x$ and bounding that minimum by the geometric mean.
2. **[proved]** For an absolute $C$, $0<\varepsilon,\eta\le1$, and $n\ge1$,
   $$
   H(X)\ge e^{C/\varepsilon}\implies\delta_n\ge b_n-\varepsilon,\qquad
   H(X)\ge e^{C/\eta^2}\implies\forall j\ge1,\quad\delta_j\ge b_j-\eta/j .
   $$
   Both claims extend to discrete torsion-free abelian groups.

## Details

**Two summands.** Start with finite supports. Let $p,q$ be the largest atom masses and $s$ the sum PMF. Replace the inputs by symmetric decreasing densities on the line, assigning the $i$th largest probability to the shell $i-1\le 2|z|<i$. Their differential entropies are $x,y$. Write $f$ for their convolution and $F(k)=\int_{-k/2}^{k/2}f$. For every integer $k\ge0$ the sum of the largest $k$ output masses satisfies
$$
L_s(k)\le\min\{F(k)+pq/4,\ F(k+1)\}.
$$
Indeed, integrate the indicators of the two input superlevel sets over heights in $[0,p]\times[0,q]$. At a pair of heights with set sizes $a\le b$ (interchange if needed), the discrete count hitting any $k$ targets is at most
$$
D(k)=\sum_{i=0}^{a-1}\min(k,a+b-1-2i).
$$
Sort each axis increasingly. Peel off the first row from left to right then the last column below it from top to bottom, and repeat on the remaining rectangle. Sums strictly increase along each such chain. The continuous intervals of lengths $a,b$ contribute
$$
B(k)=\int_0^a\min(k,a+b-2v)\,dv
$$
by slicing their convolution trapezoid at height $v$. Thus $D$ is the midpoint sum. Only a kink at a half-integer incurs error, exactly $1/4$ by integrating the triangle. Also $D(k)\le B(k+1)$. On each unit cell if the linear argument at the midpoint is $\le k$, the raised cap never binds and the integral equals that midpoint value. Otherwise the whole integrand with raised cap is at least $k$. Integration over heights proves both bounds.

For $0<u\le1$, take $k=\#\{s>u\}$. Subtracting $ku$ and testing the two central intervals gives
$$
\sum_z(s(z)-u)_+-\int(f-u)_+\le\min(pq/4,u).
$$
Integrate against $du/u$ to get $h(f)-H(s)\le R(\sqrt{pq})$. Indeed at cutoff $\rho>0$ the integral for a value $w\ge\rho$ is $w\log(w/\rho)-w+\rho$, and zero below cutoff. The common mass terms cancel as $\rho\downarrow0$ by bounded support and $0\le s,f\le1$. Continuous EPI therefore gives Claim 1 with $R(\sqrt{pq})$.

**Removing the peak dependence.** Fix $\lambda=e^{2x}/(e^{2x}+e^{2y})$, $\mu=1-\lambda$, $c=-(\lambda\log\lambda+\mu\log\mu)/2$. The main term equals $\lambda x+\mu y+c$, and for any other pair of entropies the same affine expression lies below the Gaussian bound by weighted Jensen.

First split $Y$ into atoms of probability $>t$ and the rest. Then on the remaining branch do the same for $X$ using its original law. Write $A$ for the variable split, $w$ for its weight, $B$ for the other variable on that branch and $\alpha$ for the heavy probability. If $\alpha>0$ then $t=e^{2-y}<1$ and $\alpha<1$ since $H(A)\ge y$. With $A_+,A_-$ the heavy and remaining conditional laws,
$$
h_2(\alpha)+\alpha H(A_+)
\le\alpha(1-\log\alpha)+\alpha\log(\alpha/t)
=\alpha(y-1),
$$
using binary entropy and the heavy support size. Thus $H(A_-)\ge H(A)$ by the chain rule. On the heavy branch use only $H(A_++B)\ge H(B)$. Relative to the affine target, conditioning and using the affine target on the remaining branch leaves surplus at least
$$
\alpha\{w[H(B)-y+1]-c\}.
$$
This is nonnegative. For the first split $H(B)=x$, and with $d=x-y$,
$c/\mu=d+(1+e^{2d})\log(1+e^{-2d})/2\le d+1$.
For the second $H(B)\ge y$ and $c/\lambda\le\log2$. Empty heavy branches need no split.

Only the branch where both inputs remain pays the continuous comparison error. If its probability is $P$ and its conditional peaks are $p',q'$, then $Pp'q'\le t^2$ by independence. Its weighted error is at most
$\int_0^1\min(Pp'q'/4,Pu)\,du/u\le R(t)$.
This proves Claim 1.

**Consecutive orders.** For finite support and positive integer $r$, put
$\theta=\max_{1\le l\le n}\mathrm{TV}(S_{n+1},S_{n+1}+lr)$,
where TV compares laws. I obtain
$$
\delta_n\ge b_n-\theta [h(T_{n+1})-h(T_n)]\ge b_n-2\theta/n
$$
for $T_i$ the sum of $i$ independent unit uniforms independent of the inputs. Indeed write $J_i=\lfloor T_i\rfloor$, $F_i=T_i-J_i$, $W=S_{n+1}$. By the December 8 proof §§5–6 (using the December 6 hybrid theorem), the loss is at most
$I(F_n;W+rJ_{n+1}\mid F_{n+1})$.
In detail the overhead at order $i$ is $A_i(S_i)$ with $A_i(Z)=I(J_i;Z+rJ_i\mid F_i)$. Adding independent noise gives $A_n(S_n)\ge A_n(W)$. The chain rule gives the displayed information as $A_{n+1}(W)-A_n(W)$ since $F_{n+1}$ is uniform independent of $T_n$ and $J_{n+1}=J_n+1_{\{F_n>F_{n+1}\}}$ almost surely.

Given the final phase, the channel from $J_{n+1}$ has row diameter $\theta$. Apply KL contraction by the Dobrushin coefficient (Polyanskiy–Wu, Theorem 1) to each conditional carry law given both phases against the law given just the final phase and average. The result is at most $\theta I(F_n;J_{n+1}\mid F_{n+1})$. Setting $W=0$ in the same identity gives the differential entropy difference since each phase is uniform. The increments of $h(T_i)$ decrease by data processing in $I(U;U+T_i)$ for a fresh uniform $U$. For $m=\lceil n/2\rceil$, continuous EPI and Gaussian maximal entropy give
$$
(n+1-m)[h(T_{n+1})-h(T_n)]
\le h(T_{n+1})-h(T_m)\le\tfrac12\log\frac{2\pi e(n+1)}{12m}<1 .
$$

**Simultaneous recurrence.** Assume $\delta_n\le b_n$. In Claim 2 of the December 6 single-exponential attempt use $0<\delta\le1/4$ and keep $C_1,a,K_0$ unchanged. Replace only $J$ by $\lceil4\pi n C_1/\delta\rceil$ and recompute $R,\Delta,L_0$ there. Its Claim 1 gives a single step $r$ (take absolute value) with phase error at most $4\pi/J$ on the exact large spectrum of the law of $S_n$. For $lr$, $1\le l\le n$, this is at most $4\pi n/J$ by telescoping. The spatial estimate there uses only the cardinality of the union with a translate, bounded by twice the original size for every shift. Hence simultaneously
$$
\theta\le2\delta+C_1\max(4\pi n/J,2a^{1/n})\le3\delta.
$$
The required entropy $B+d_{\rm rank}\log L_0$ is still at most $\exp(O(n/\delta))$ since $\log K_0=O(n/\delta)$, $\log J=O(1/\delta+\log n)$ and $\log L_0=O(K_0\log(K_0J))$. The rank bound and transport constants are absolute since $H(S_{2n})-H(S_n)\le n\delta_n\le1/2$ by diminishing increments. For $0<\varepsilon<b_n$ take $\delta=n\varepsilon/6<1/4$. For larger tolerances use $\delta_n\ge0$. This proves the first threshold. Apply Claim 1 of the December 6 scheduled attempt with $J_0=\lceil2/\eta\rceil$ and tolerance $\eta/(4J_0)$ to get the second by block grouping.

For each fixed order a finite subset of a torsion-free abelian group and its required sums embed into the integers by an integer linear functional separating the finite list in the generated free abelian subgroup. For countable laws condition on increasing finite sets. Each fixed sum entropy converges by the December 2 tuple-tail argument, also for two unequal laws using the product entropy $x+y$. Claim 1 is continuous after ordering the entropies. For Claim 2 add a one-nat threshold margin absorbed in $C$ and pass order by order. This covers the finite entropy series in the frozen statement, with no variance hypothesis on the original inputs.

## Verification

I checked singleton supports, both parity cases and $k$ beyond the sum support. The following exact check passed for the rectangular counts only.

~~~python
for a in range(1,65):
    for b in range(a,65):
        for k in range(a+b+2):
            def mass4(j):
                return 4*a*b-max(a+b-j,0)**2+max(b-a-j,0)**2
            d=4*sum(min(k,a+b-1-2*i) for i in range(a))
            assert 0 <= d-mass4(k) <= 1 and d <= mass4(k+1)
~~~

**Lean verification (2026-12-12, gpt-6.2-sol).** In [`RectangleMidpoint.lean`](../../lean/InfoTheory/Solutions/DiscreteEntropyPowerInequalitySupport/RectangleMidpoint.lean), `rectangleMidpointError` gives the exact parity criterion for the scaled error $4D(k)-\mathrm{mass4}(k)$, and `rectangleMidpoint_bounds` proves all three assertions from the numerical loop for every $0\le a\le b$ and integer $k$. The proof adds one chain at a time and uses the change of the positive-part squares. The module builds with `lake build InfoTheory.Solutions.DiscreteEntropyPowerInequalitySupport.RectangleMidpoint` and passes `lake env leanchecker InfoTheory.Solutions.DiscreteEntropyPowerInequalitySupport.RectangleMidpoint`. Its axiom guard accepts only standard Lean axioms.

The rectangle chain count, the identification of the closed-form mass with the real integral, and the entropy arguments remain hand proofs. The bounded compact densities satisfy the hypotheses of `InfoTheory.Bridge.entropyPower_add_ge`. For $n=1$ the phase comparison has $m=1$ and two channel rows. The spectral enlargement affects the recurrence length only, and the general-order route still requires the inverse and hybrid results.

## Dead ends

At $n>1$ comparing $S_n$ and $S_{n+1}$ separately to rearrangements only bounds the subtracted entropy from below. Applying Claim 1 directly to $S_n,X_{n+1}$ gives main increment $\frac12\log(1+e^{2(H(X)-H(S_n))})$, arbitrarily small in the sparse examples. In the spectral route bounding the diameter by $n$ times a single shift distance loses the gain. The sharp deficit and a kernel proof remain open here.

## References

I searched for “Tao discrete entropy monotonicity conjecture quantitative bounds 2026 Liu”, “Sharp High-Entropy Bounds Wang discrete EPI exponentially small rate”, discrete EPI rearrangement and Dobrushin KL contraction. I did not find these rates in the following sources. No priority claim.

- [Tao v5](https://arxiv.org/pdf/0906.4387v5), Theorems 1.11(ii), 1.13 and (21), and [Tao–Vu](https://arxiv.org/pdf/math/0701005), Corollary 1.11 inclusions.
- [Liu v1](https://arxiv.org/html/2609.00399v1), Theorems 1.2, 1.8–1.9, Remark 1.3 and §1.4. The fixed-order theorem does not specify a simultaneous threshold.
- [H. Wang v1](https://arxiv.org/html/2609.21459v1), Theorem 1.1 and §§2–3. The torsion-free half-bit bound loses $O(1/x)$. Claim 1 retains the unequal-entropy Gaussian expression and improves the error. [El Fartass–Gavalakis–Kontoyiannis](https://arxiv.org/abs/2612.09028), abstract only, treats subset sums under regularity assumptions.
- [Polyanskiy–Wu](https://arxiv.org/pdf/1508.06025), Theorem 1, (8). [Madiman–Wang–Woo](https://arxiv.org/pdf/1712.00913), Sperner background. The rectangle argument above is self-contained.
- Earlier files read, in date order
  - `2026-12-02-codex-open-entropy.md`
  - `2026-12-02-codex-scheduled.md`
  - `2026-12-03-codex-attack-discrete-epi.md`
  - `2026-12-04-codex-scheduled.md`
  - `2026-12-05-sol-lit-audit.md`
  - `2026-12-06-claude-opus-5-5-preprint-free-chain.md`
  - `2026-12-06-claude-opus-5-5-review-all-order-threshold.md`
  - `2026-12-06-codex-scheduled.md`
  - `2026-12-06-gemini-4-neon-audit.md`
  - `2026-12-06-gemini-4-neon-single-exponential-rate.md`
  - `2026-12-08-codex-scheduled.md`
