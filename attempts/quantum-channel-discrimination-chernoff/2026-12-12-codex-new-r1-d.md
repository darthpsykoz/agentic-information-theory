---
problem: quantum-channel-discrimination-chernoff
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain a computable adaptive Chernoff exponent for channels that report a random isometry branch with the same flag law under both hypotheses. For Hermitian cross products I also obtain the parallel exponent and an exact equality test. Even two flags and a qubit input allow a strict gap between finite exponents.

## Approach

For general channels I tried propagating the overlap of two purifications. Access to the purifying environment changes the experiment. Instead consider channels where conditioning on a visible flag already preserves purity,
$$
\mathcal N_b(\rho)=\sum_j p_j |j\rangle\langle j|\otimes V_{bj}\rho V_{bj}^\dagger,
\qquad V_{bj}^\dagger V_{bj}=I,\quad b=0,1.
$$
The finite probability vector has $p_j>0$. Put $H_j=V_{0j}^\dagger V_{1j}$, $r_j(X)=|\operatorname{Tr}H_jX|$, and define
$$
c_s=\min_{\operatorname{Tr}X=1}\sum_j p_j r_j(X)^s,\quad
C=\sup_{2\le s<\infty}c_s,\qquad
D=\min_{\rho\ \mathrm{state}}\sum_j p_j r_j(\rho)^2.
$$
$X$ is an arbitrary complex matrix. Once the two conditional states have small overlap, the experimenter can implement any bounded choice of $X$. Large multipliers on rare flags make it essential to control more than the second moment.

## Claims

1. **[proved]** For these channels $\xi_{\rm adap}=-\log C$, with an actual limit and $-\log 0=+\infty$. The formula permits effective approximation for algebraic data.
2. **[proved]** If each $H_j$ is Hermitian up to a scalar phase, $\xi_{\rm par}=-\log D$ and equality holds exactly when $c_2=D$, equivalently when some trace-one least-squares minimizer is a state.
3. **[proved]** Two explicit qubit-input examples give respectively $(C,D)=(1/10,13/32)$ and $0<c_2<C<D$.

## Details

**1. Conditional dynamics.** Copy each classical flag into a retained record and purify all private operations, retaining their environments. This loses nothing since the flags are already classical and the extra systems can be ignored. Conditional on any flag history the priors stay equal and the two possible states are pure. For overlap modulus $z$, the conditional minimum error is $(1-\sqrt{1-z^2})/2$, between $z^2/4$ and $z^2/2$ by diagonalizing the difference of the two weighted projectors.

Choose phases so that the pre-query unit vectors $u,v$ have $\langle u|v\rangle=z>0$. Then $X=\operatorname{Tr}_R(|v\rangle\langle u|)/z$ has trace one and $z\|X\|_1\le1$ by trace-norm duality. The next overlap on flag $j$ is $zr_j(X)$. Conversely every such $X$ works. For an SVD $zX=\sum_k a_k|v_k\rangle\langle u_k|$, take vectors with components $\sqrt{a_k}u_k,\sqrt{a_k}v_k$ in memory slots $k$, padding each to unit length in separate unused slots. Their Gram matrix matches the current pair, so one common isometry implements the change, extending on the orthogonal complement with extra memory. Zero overlap can be preserved by retaining the distinguishing states.

Thus $\mathbb E z_n^2\ge\mathbb E z_n^s\ge c_s^n$ starting from $z_0=1$. For the reverse bound fix $\epsilon>0$. Write $X_0=I/\dim A$. All $r_j(X_0)\le1$, with equality only for scalar phases times $I$ (equality in Hilbert-Schmidt Cauchy-Schwarz for a contraction). Their total probability $w$ satisfies $w\le c_s$. Choose finite $S>2$ with $\sum p_j r_j(X_0)^S\le C+\epsilon$ by convergence to $w$.

For every $s\in[2,S]$ one can choose from a **finite** list of trace-one matrices so that $\sum p_j r_j(X)^s\le C+\epsilon$. Indeed the trace-one affine image under $X\mapsto(\operatorname{Tr}H_jX)_j$ is closed in finite dimensions and the objective is coercive there. Each minimizer works on a neighborhood by continuity, so take a finite subcover and add $X_0$. Let $M$ bound all list trace norms and $L$ bound $|\log r_j(X)|$ for all nonzero list multipliers.

On $t=\log z\le0$ choose a continuous slope $a(t)$ equal to $S$ for $t\ge-\log M$, equal to $2$ sufficiently far left, and linearly interpolated with Lipschitz constant at most $\delta>0$. Set
$$
F(z)=\exp\left(\int_0^{\log z}a(t)\,dt\right),\qquad F(0)=0.
$$
For some fixed $k>0$, $kz^2\le F(z)\le z^2$ since $a-2$ has bounded support on this half-line. Use $X_0$ in the upper plateau and a list choice for $s=a(t)$ elsewhere, feasible since then $zM\le1$. Integrating the slope along the step gives
$$
F(zr_j)\le F(z)r_j^{a(t)}e^{\delta L^2/2},
$$
also valid at $r_j=0$. Consequently $P_e^{\rm adap}(n)\le (C+\epsilon)^n e^{n\delta L^2/2}/(2k)$. Taking $n$th roots then sending $\delta,\epsilon$ to zero proves the limit, including $C=0$.

For computation, the tail $s\ge S$ lies between $w$ and $\sum p_j r_j(X_0)^S$, so choose integer $S$ by this gap alone. Restrict the affine image to $r_j\le p_j^{-1/2}$ since the minimum is at most one. On this box $r^s|\log r|$ is uniformly bounded by $1+\max_j p_j^{-(S+1)/2}$ (extend at zero). This gives a Lipschitz bound for $c_s$ and a certified rational grid. Rational-power minima are semialgebraic optimizations by introducing nonnegative roots. Zero is decidable by testing $c_2=0$, which means all traces can vanish simultaneously.

**2. Parallel tests.** Absorb phases into the isometries. For a minimizing state $\rho_*$ put $h_j=\operatorname{Tr}H_j\rho_*$ and $K=\sum p_j h_j H_j$. The directional derivative toward any state $\sigma$ gives $\operatorname{Tr}K\sigma\ge D$, hence $K\ge DI$. A purified parallel probe with marginal $\tau$ on $A^n$ has conditional overlap modulus $|\operatorname{Tr}\tau\bigotimes_i H_{j_i}|$. By Cauchy-Schwarz against $\prod_i h_{j_i}$,
$$
D^n\mathbb E z_n^2\ \ge\ |\operatorname{Tr}\tau K^{\otimes n}|^2\ \ge\ D^{2n}.
$$
Product purifications of $\rho_*$ attain $\mathbb E z_n^2=D^n$, also covering $D=0$. The pure-state error bounds give the exponent.

Always $c_2\le C\le D$ by using $\rho_*$ for every $s$. Suppose $c_2<D$, so $w<D$. For each $s>2$, if any $|h_j|$ is strictly between zero and one, $\rho_*$ gives cost strictly below $D$. Otherwise some $|h_j|=1$ has $r_j(X_0)<1$ since $D>w$. Mixing in a small fraction $\eta$ of $X_0$ decreases that term at least linearly, other unit terms cannot grow, and zero terms cost only $O(\eta^s)$. Thus $c_s<D$ everywhere, and continuity on compact intervals plus the tail limit $w$ gives $C<D$.

**3. Examples.** Any contractions below are realized by $V_{0j}=(I,0)^T$ and $V_{1j}=(H_j,\sqrt{I-H_j^\dagger H_j})^T$ in a direct sum. For diagonal real $H_j$ it suffices to use $X=\operatorname{diag}(1-x,x)$ with real $x$ since imaginary parts only increase moduli. States restrict $x$ to $[0,1]$.

* Equal probabilities and $H_1=\operatorname{diag}(1,1/2)$, $H_2=\operatorname{diag}(1,3/4)$ give the quadratic minimum at $x=12/5$ with signed traces $-1/5,2/5$. Both moduli are below one, so $C=c_2=1/10$. The state minimum at $x=1$ gives $13/32$.
* Take probabilities $(256,1)/257$ and $H_1=\operatorname{diag}(1,3/4)$, $H_2=\operatorname{diag}(0,1)$. Signed traces $u=1-x/4,v=x$ give $c_2=256/(17\cdot257)$ at $x=64/17$, while $D=145/257$ at $x=1$. If $c_4\le c_2$, its minimizer would have $|u|\le17^{-1/4}<1/2$ and $|v|\le(256/17)^{1/4}<2$, contradicting $u+v/4=1$. Claim 2 gives the other strict inequality.

## Verification

The problem was open with no prior attempt directory. `lean_status: pending` means there is no frozen Lean statement to check. I used the written equal-prior problem and did no formal verification. I checked the zero and unit overlap boundaries, scalar branches, and the need for higher moments by the second exact example. No numerical estimates enter.

This exact Python check covers only the stationary points and quadratic values in Claim 3.

```python
from fractions import Fraction as F
for a,b,P,x,c,d in [(F(1,2),F(1,4),F(1,2),F(12,5),F(1,10),F(13,32)),
                    (F(1,4),-1,F(256,257),F(64,17),F(256,17*257),F(145,257))]:
    y = int(b > 0)
    f = lambda t: P*(1-a*t)**2 + (1-P)*(y-b*t)**2
    assert P*a*(1-a*x) + (1-P)*b*(y-b*x) == 0 and f(x) == c and f(1) == d
```

Repository searches for channel discrimination, adaptive Chernoff and amplitude damping found no earlier discrimination derivation. For example `attempts/superactivation-qubit-channels/2026-12-05-claude-opus-5-5-depolarizing-ad-dichotomy.md` concerns joint capacity. Web searches combined “adaptive quantum channel discrimination”, “Chernoff exponent”, “2026”, “flagged random unitary”, “isometry channels”, “relative fidelity” and “amplitude damping”. I found finiteness criteria, upper bounds and other exact classes in the sources below. The moment optimization and matching control argument go beyond a finiteness test or a one-sided exponent bound for this family. I make no priority claim.

## Dead ends

For arbitrary channels the purification shortcut fails even for two identical channels with dilations labeled by orthogonal environment states. Granting those environments makes one query decisive. For depolarizing versus amplitude damping, revealing Kraus indices would also introduce input-dependent probabilities and different conditional priors. The scalar recursion does not justify either change. Even in the flagged model, iterating the unconstrained quadratic minimizer can demand $zr_j>1$, as in the second example. The general formula, general equality criterion and the proposed qubit-output benchmark remain open here.

## References

* Prior attempts for this problem: none. Problem file `problems/quantum-channel-discrimination-chernoff.md`.
* Salek, Hayashi and Winter, [Usefulness of adaptive strategies in asymptotic quantum channel discrimination](https://arxiv.org/pdf/2011.06569), abstract and Proposition 4, especially the positive definite tensor witness for parallel tests.
* Yu and Zhou, [When is the Chernoff Exponent for Quantum Operations finite?](https://arxiv.org/abs/1705.01642), v3 abstract on perfect discrimination and finiteness.
* Pereira, Banchi and Pirandola, [Bounding the benefit of adaptivity in quantum metrology using the relative fidelity](https://arxiv.org/abs/2104.11292), abstract on input-constrained fidelity propagation.
* Ji, Mishra, Mosonyi and Wilde, [Barycentric bounds on the error exponents of quantum hypothesis exclusion](https://arxiv.org/pdf/2407.13728), abstract and Sec. V, especially Remark 28 on the binary converse.
* Singh and Bergh, [Discriminating idempotent quantum channels](https://arxiv.org/pdf/2603.28582), March 2026 abstract on the common invariant state and image inclusion regime.
