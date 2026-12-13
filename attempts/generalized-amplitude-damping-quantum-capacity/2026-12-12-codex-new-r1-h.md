---
problem: generalized-amplitude-damping-quantum-capacity
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

Long repetitions of two nearly parallel pure states give a lower bound on the unassisted positivity threshold within $p/2+O(p^2)$ of the anti-degradable boundary as $p\downarrow0$. I obtain a sharp contrasting expansion for the single-use threshold, whose distance is asymptotic to $(p/4)\ln(1/p)$. The exact capacity and boundary remain open.

## Approach

I tried to reach $\gamma=1/2$ from below by comparing how rapidly the receiver and environment learn a repeated binary label. I use the pure-state family suggested by Bhalerao–Leditzky and the Chernoff comparison in the private-capacity attempt cited below. Purity turns the private information into coherent information. A separate log-determinant calculation tests whether any single-use input can match the resulting bound.

## Claims

Write $g=\gamma$, $\eta=1-g$, $a=g(1-p)$, $b=1-a$, $c=gp$, $d=1-c$, $h=ac$, and $L=\ln(1/p)$. Let $\gamma_1(p)$ denote the threshold defined like $\gamma^*(p)$ with just one use. Both quantities being thresholded are nonincreasing in $g$ by output data processing, since successive dampings at fixed $p$ multiply $\eta$.

1. **[proved]** For $0<p\le1/2$, $Q>0$ whenever
   $$(1-2g)\sqrt{ab}>2h.$$
   Thus $\gamma^*(p)$ is at least the unique equality root in $(0,1/2)$, which is $1/2-p/2+O(p^2)$ as $p\downarrow0$. In particular $Q>0$ at $(g,p)=(23/50,1/10)$, and $\gamma^*(1/2)\ge2/5$.
2. **[proved]** Over all qubit inputs, as $p\downarrow0$,
   $$\frac12-\gamma_1(p)=\frac p4\left(L+\frac12\ln L+\frac12\ln(4/3)-\frac12+o(1)\right).$$
   In particular for any fixed $k>1/2$, at $g=1/2-kp$ and all sufficiently small positive $p$, single-use coherent information maximizes to zero while $Q>0$.

## Details

**Claim 1.** Use equiprobable letters $\sqrt y|0\rangle\pm\sqrt x|1\rangle$, $0<x<1$, $y=1-x$, each repeated $n$ times. For their mixture of tensor powers,
$$I_c=H(U|E^n)-H(U|B^n)$$
in nats, since conditional on the label $U$ the joint output is pure. For either observer let $A=\operatorname{Tr}\sqrt{\rho_+}\sqrt{\rho_-}$ for its two one-copy outputs. An involution exchanges them ($Z$ on $B$, signs $+,-,+,-$ on the Kraus labels of $E$). Thus the Chernoff overlap is minimized at $1/2$ by symmetry and convexity in the exponent (expand in eigenbases). By the quantum Chernoff theorem, the optimal guessing error is $e_n=A^{n+o(n)}$ for $0<A<1$. The same exponent holds for conditional entropy by
$$e_n\le-\ln(1-e_n)\le H(U|\text{observer})\le H_{\rm bin}(e_n).$$
The upper bound follows by measurement and Fano. For the lower one the Helstrom dual gives $T\ge\rho_\pm^{\otimes n}/2$ with trace $1-e_n$. Apply operator monotonicity of log to $\rho_{U,\mathrm{obs}}\le I_U\otimes T$ and use nonnegativity of relative entropy to $T/\operatorname{Tr}T$ on the observer (restrict to support). Hence $A_B<A_E$ suffices for positive coherent information for all large $n$, with the identical-state case $A_E=1$ immediate.

Here is the affinity calculation. Set
$$B=B_+=\begin{pmatrix}m&f\\f&v\end{pmatrix},\quad
m=dy+ax,\quad v=cy+bx,\quad f=\sqrt{\eta xy},\quad
s=\sqrt{\det B},\quad H=\operatorname{diag}(ax,cy).$$
With real coefficient matrices $M_\pm$ of the two joint pure outputs (rows indexed by $B$), $M_+M_-^T Z=B-2H$ by the Kraus formula. Since $\sqrt{M^TM}=M^T(MM^T)^{-1/2}M$ and $B_-=ZBZ$,
$$A_E=\operatorname{Tr}[(B^{-1/2}(B-2H))^2],\qquad
A_B=1-\frac{4f^2}{1+2s}$$
using $\sqrt B=(B+sI)/\sqrt{1+2s}$. In particular
$$\frac{s^2(1+2s)}{4xy}(A_E-A_B)
=2\eta hxy-ad(v+s)^2-bc(m+s)^2
 +2\eta[ax(v+s)+cy(m+s)]
=(1-2g)s^2-2hs.$$
For the first equality expand $1-A_E=4\operatorname{Tr}(B^{-1/2}HB^{-1/2}(B-H))$. For the second use $v^2+s^2=v-f^2$, likewise for $m$, and $s^2=abx+cd y-g\eta xy$. For $g<1/2$ the condition for a positive difference is $(1-2g)s>2h$. Its left side has supremum at $x\to1$, since $ab\ge cd$ and the quadratic is convex. The endpoint itself gives identical projectors. Pick a fixed interior $x$ sufficiently close to it before taking $n$ large.

Dividing the proposed inequality by $g^2$ gives a strictly decreasing left side $(1/g-2)\sqrt{(1-p)(1/g-1+p)}$ and constant right side $2p(1-p)$. Expansion at $(g,p)=(1/2,0)$ gives the stated root by the implicit function theorem. At $p=1/10,g=23/50$, $\sqrt{ab}>49/100$ and $2h<39/1000$. At $p=1/2,g=2/5$ equality holds, so only the threshold bound follows.

**Claim 2.** Put $\delta=1/2-g$, $C=2\delta+2h$, $r=\det\rho$, $x=\rho_{11}$, $D=\det\mathcal A_{g,p}(\rho)$. Pure inputs give zero, so take $r>0$. Write $P_D(t)=t^2+t+D$. The exact entropy difference is
$$-I_c=\int_0^\infty\ln\frac{P_D(t)-Cr+hr/t+(hr/t)^2}{P_D(t)}\,dt. \tag{1}$$
Indeed the unnormalized Choi matrix $J$ has diagonal $(d,c,a,b)$ and corner entries $\sqrt\eta$. The joint reference-output state $W$ is its congruence by $\sqrt{\rho^T}\otimes I$. In $\det(tI+W)$ the coefficients after $t^4+t^3$ are $D-Cr,hr,h^2r^2$. For the last two use $db-\eta=h$, $\det J=h^2$ and $\operatorname{Tr}_B J^{-1}=I/h$. For the quadratic coefficient use $(1-\operatorname{Tr}W^2)/2$, with
$$\operatorname{Tr}W^2=(1-x)^2(d^2+c^2)+x^2(a^2+b^2)+2|\rho_{01}|^2(ad+bc)+2\eta x(1-x),$$
$$D=(c+\eta x)(1-c-\eta x)-\eta|\rho_{01}|^2
=\eta r+gp(1-p)+g\eta(x-p)^2.$$
Integrating log determinants against the receiver padded by two zeros gives (1) by the primitive of $\ln(t+\lambda)$ and equal traces.

Test $\delta=(p/4)(L+\tfrac12\ln L+K)$ for fixed real $K$. Then $C/h=2L+\ln L+2K+2+o(1)$. First, any sequence with $I_c>0$ as $p\to0$ must have $D\to1/4$. Indeed $r/P_D\le 2$. On $0<t<pL$ the integrand is nonnegative since $h/t>C$. On the rest split (1) at the intermediate numerator $P_D-Cr$. Using $hr/(tP_D)=O(1/L)$ and dropping the square gives a uniform lower bound
$$\frac r{P_D(t)}\left((1-o(1))h/t-(1+o(1))C\right).$$
For $D\le D_0<1/4$ with fixed $D_0>0$, the average of $1/t$ under density proportional to $1/P_D$ on $[pL,\infty)$ is at least that at $D_0$ since $P_{D_0}/P_D$ decreases. The latter is asymptotic to $L/(D_0 I(D_0))$, where $I(D)=\int_0^\infty dt/P_D(t)$. This exceeds $2L$ by a fixed factor since $DI(D)$ increases strictly to $1/2$. This excludes every such $D_0$.

Along $D\to1/4$, set $z=hr$, $F=D-Cr$. The split integral gives
$$\frac{-I_c}{z}=-\frac Ch I(D)+\frac1D\ln(1/z)-4\ln4+o(1). \tag{2}$$
The first log, $\ln(1-Cr/P_D)$, contributes the first term with error $O(C^2 r/h)=o(1)$. From the second log divided by $z$ subtract $\mathbf1_{t\ge z}/(tP_F(t))$. Rescaling $t=zu$, the integrated remainder tends to
$$\int_0^\infty [2\ln(1+2/u)-4\mathbf1_{u\ge1}/u]\,du=4(1-\ln2)$$
by dominated convergence (bounds $O(1+|\ln u|)$ below one and $O(u^{-2})$ above). The subtracted integral equals $F^{-1}\ln(1/z)-4(1+\ln2)+o(1)$ by subtracting $1/(Ft)$ on $[z,1]$ and integrating the remaining limit at $F=1/4$. Replacing $F^{-1}$ by $D^{-1}$ costs $O(Cr\ln(1/z))=o(1)$ even for arbitrarily small $r$.

Put $\Delta=1/4-D$. By (2), positivity requires
$$L+\tfrac12\ln L+K+1>
\frac{L+\ln(1/r)}{2DI(D)}+o(1),$$
with the sign determined whenever there is a fixed margin. Here $1/(2DI(D))=1+\tfrac83\Delta+O(\Delta^2)$ by integrating at $D=1/4$. Hence positivity forces $\Delta=O(\ln L/L)$ and $\ln(1/r)=O(\ln L)$. At fixed $r$, $D$ is maximized at $x_+=(1+\sqrt{1-4r})/2$ by convexity and $p\le1/2$. Thus
$$\Delta\ge(1/2-c-\eta x_+)^2\ge r^2/4-O(pL)$$
since $1-x_+\ge r$. The right side of the positivity test is therefore at least
$$L+\ln(1/r)+\tfrac23 Lr^2+o(1).$$
The minimum occurs at $r=\sqrt{3/(4L)}$ and equals $L+\tfrac12\ln L+\tfrac12\ln(4/3)+\tfrac12+o(1)$. It is attained to $o(1)$ by the diagonal input with this determinant and $x=x_+$, since then $\Delta=r^2/4+O(r^3+pL)$. Taking $K$ on either side of $\tfrac12\ln(4/3)-\tfrac12$ proves the expansion.

## Verification

First attempt, no prior filenames in this problem directory. The problem is open with `lean_status: pending`, so there is no frozen statement to check. I used the written unassisted regularization. I checked the equal-letter limit, the symmetric root and the pure-input limit of (1), and kept the small-$r$ estimates uniform. No numerical optimization or formal verification.

## Dead ends

At $g=1/2$ the affinity difference has strictly negative sign for every interior letter parameter and $p>0$. Even approaching the best endpoint leaves a strict interval below $1/2$ where the exponent ordering goes the wrong way. This rules out reaching the boundary by that strict comparison. It does not exclude finite-block gains, other codes or positivity throughout the interval. At $p=1/2$ the channel is the independent bit/phase channel up to axis permutation (Bloch multipliers $\sqrt\eta,\sqrt\eta,\eta$). The bound translates to $q=(1-\sqrt{3/5})/2$, below the reported numerical $0.11277$ in the literature below. Neither an exact threshold nor an exact non-anti-degradable capacity follows.

## References

- Repository comparison with `problems/bb84-channel-quantum-capacity.md` and the block Chernoff argument in `attempts/private-vs-quantum-capacity-gap/2026-12-12-claude-opus-5-5-wigner-yanase-repetition.md`, Claim 1. The latter uses mixed letters for private information.
- [Khatri, Sharma and Wilde](https://arxiv.org/pdf/1903.07747), Prop. 2 and Lemma 3, anti-degradability at and above half damping. [Audenaert et al.](https://arxiv.org/pdf/0708.4282), Theorem 1, Eq. (11), binary testing exponent.
- [Bausch and Leditzky](https://arxiv.org/pdf/1806.08781), discussion around Eq. (10), weighted repetition and neural searches. [Bhalerao and Leditzky](https://arxiv.org/pdf/2508.09978), §§5.1.2, 5.3, Fig. 9 and Table 4, nonorthogonal repetitions at sampled bath parameters. Their table gives an example at $p=0.1,g=0.44035$. Claim 1 gives an analytic region including $g=0.46$ there. [On Error Thresholds for Pauli Channels](https://arxiv.org/pdf/2603.04357), introduction and §4.2, independent X-Z comparisons.
- Web searches combined “generalized amplitude damping” or “GADC” with “quantum capacity”, “threshold”, “low temperature”, “Chernoff”, “non-orthogonal repetition”, “diagonal optimal”, and checked BB84/independent X-Z thresholds. I did not find the affinity identity or the low-temperature separation in the sources checked. No priority or best-known claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
