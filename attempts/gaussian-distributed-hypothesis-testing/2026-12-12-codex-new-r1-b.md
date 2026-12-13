---
problem: gaussian-distributed-hypothesis-testing
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Wen, Gohari and Wigger (WGW) v4, Theorem 12.2, gives the requested one-way answer, including optimality of Gaussian SHA with its unbinned branch. I give a direct block converse for like signs with a Fisher information remainder, and prove an exponential strong converse for either sign without assuming their formula.

## Approach

Write $a=\rho_0,b=\rho_1$, $r=R\ln 2$, and use nats throughout. Let $P,Q$ denote null and alternative. Suppress block superscripts. Compare the two conditional output laws by varying the time of Gaussian convolution under $P$. For fixed type-I error, move each input to a nearby input with good conditional errors and charge the distance to the log likelihood.

## Claims

1. **[proved]** For $ab>0$, every finite deterministic message satisfies $D(P_{MY}\|Q_{MY})/n\le H(t)$ at $C(t)=I_P(M;X|Y)/n$, with the nonnegative remainder below.
2. **[proved]** By WGW v4 and the convention check below, $E^*=H(t_R)$ for all the stated parameters. Gaussian SHA suffices. The example gives approximately $0.09937253$ nats per sample.
3. **[proved]** For fixed $R>0$ and either sign, any allowed test with null acceptance $p>0$, alternative acceptance $\beta$, and $k=\ln(8/p)$ satisfies
   $$-\ln\beta\le nE^*(R)+O_{a,b,R}(\sqrt{nk}+k).$$
   Thus every fixed $0<\varepsilon<1$ gives the same limiting exponent, and exceeding it by a fixed positive amount forces exponentially small null acceptance.

## Details

**1. Block interpolation.** Use WGW (12.9)–(12.12) in nats. For $0<t\le1$ put
$$
w=1-a^2+a^2t,\quad K=b/(1-b^2),\quad
u=\frac{2Ktw}{1+\sqrt{1+4K^2tw}},\quad d=tw-u^2,
$$
$$
H(t)=K[b-a(1-t)-u]+\tfrac12\ln\frac{t(1-b^2)}d,\qquad
C(t)=\tfrac12\ln(w/t).
$$
For $V=\sqrt{1-t}X+\sqrt t N$ with independent standard normal $N$ (one letter), $C=I_P(V;X|Y)$. The Han projection minimizes divergence to $P_{VX}Q_{Y|X}$ with $VX,VY$ marginals fixed at their null laws. Gaussian replacement preserves both and increases entropy at fixed covariance. With residual covariance $u$, the cost is the displayed $H$ before optimization, strictly convex in $u$ with stationarity $u/d=K$.

Scale the block output to $Z=Y/a$. Under $P$ it is $X$ plus Gaussian noise of variance $T=(1-a^2)/a^2$ per coordinate. Let $L_s$ denote Gaussian convolution of variance $s$ and put $S=(1-b^2)/(ab)>0$. The alternative density relative to $L_S(x,dz)$ is $\exp(A(x)+B(z))$ for quadratic polynomials, since the cross coefficients agree. Write $F=(E_P A(X)+E_P B(Z))/n$, independent of the encoder. For smooth compactly supported tests $f_m$ put $g_m=f_m+B$. Jensen applied to the log of the $MX$ average of $e^{A(X)}L_S e^{g_M}(X)$ gives
$$
E_P f_M(Z)-\ln E_Q e^{f_M(Z)}
\le E_P[g_M(Z)-\ln L_S e^{g_M}(X)]-nF.
$$
Here the $MX$ laws agree. The left supremum is the divergence by KL duality (bounded tests can be approximated in both laws by uniformly bounded smooth tests).

Let $J(v)$ be the average trace Fisher information of $X+\sqrt v N^n$ given $M$, divided by $n$, for fresh standard Gaussian noise. De Bruijn and Stam give
$$
\int_0^T J(v)\,dv=\ln(1+T/t),\qquad
1/J(v)-v\ \text{nondecreasing}.
$$
Indeed the entropy increment per coordinate is $\frac12\ln(1+T)+I_P(M;X|Y)/n$. Entropies converge at zero by lower semicontinuity and data processing for mutual information with $M$, since the unconditional law is Gaussian. Average the conditional Stam bounds using concavity of $j/(1+hj)$ for an added variance $h>0$. Thus $J(v)-1/(t+v)$ changes sign at most once from positive to negative, integrates to zero up to $T$, and is nonpositive beyond $T$.

Set $c=u/a$, so $c(c+S)=t(t+T)$. Define
$$
\lambda=(c/t-1)/S,\qquad
t+v(s)=t(1+\lambda s)^2+s(1+\lambda s),\quad 0\le s\le S.
$$
Then $v(0)=0,v(S)=T$, $v'(0)=(\sqrt{S^2+4t(t+T)}-2t)/S>0$ and $v''=2\lambda(1+t\lambda)$ has the sign of $\lambda$ since $v'(0)>0$. Hence $v$ stays positive after zero, possibly overshooting $T$.

For $U_m(s,x)=\ln L_{S-s}e^{g_m}(x)$ we have $2U_s=-\Delta U-|\nabla U|^2$. Differentiate its expectation at $X+\sqrt{v(s)}N^n$ given the message, then average. Integration by parts against the conditional density with score $\xi$ gives derivative
$$
\tfrac12 E[(1-v')\xi\cdot\nabla U-|\nabla U|^2]
\le n(1-v')^2J(v)/8.
$$
These operations hold away from zero by Gaussian smoothing. Completing the square in $B$ leaves a Gaussian average of $e^{f_m}$ bounded above and away from zero with bounded spatial derivatives, times an exponential quadratic (the quadratic coefficient of $B$ is strictly below $1/(2S)$). Thus $U$ and its required derivatives have at most quadratic growth. The smoothed input densities and derivatives have Gaussian tails on compact positive variance intervals since each input law is dominated by a constant times the Gaussian. Pass to zero by continuity and the integrability above.

Consequently the divergence per letter is at most $H(t)-\mathcal D$, where
$$
\mathcal D=\tfrac18\int_0^S(1-v')^2[1/(t+v)-J(v)]\,ds\ge0.
$$
Indeed up to the first hit of $T$ the weight after substitution is $v'+1/v'-2$, increasing since $v'$ moves away from one. Apply the sign change and equal integrals above (truncate the weight if needed). Any remaining arc has $v\ge T$. To check the constant, $v'-1=2\lambda(t+v)/(1+\lambda s)$, so the Gaussian integral is
$$
\int_0^S\frac{(1-v')^2}{8(t+v)}ds
=\tfrac12[t\lambda^2 S+\lambda S-\ln(1+\lambda S)]=H(t)+F.
$$
The last expression before subtraction of $F$ is the Han minimizer's cost relative to $L_S$. Given $V,X$, its scaled output has mean $E[X|V]+(c/t)(X-E[X|V])$ and variance $Sc/t$, and the prescribed marginals fix the reference change.

**2. Operational comparison.** Write $D_M=D(P_{MY}\|Q_{MY})$. The exponent equals $\sup D_M/n$ over allowed blocks. Binary data processing gives $(1-\varepsilon)\ln(1/\beta)\le D_M+\ln 2$. Conversely repeat a fixed block and use the ordinary likelihood ratio test on the resulting iid pairs, ignoring any leftover samples. This attains every smaller exponent with null rejection tending to zero. Repeating $l$ times permits the same block even under WGW's $2^{\lfloor nR\rfloor}$ convention by padding a bounded number of samples so $\lfloor(l n+O(1))R\rfloor\ge l\log_2|M|$. Randomized encoders cannot raise the supremum by joint convexity, conditioning on the random seed.

WGW Theorem 12.2 gives
$$
\begin{array}{ll}
C(t_R)+H(t_R)=r & ab>0,\ |b|<|a|,\\
C(t_R)=r & ab>0,\ |b|>|a|,\\
t_R=e^{-2r} & ab<0.
\end{array}
$$
For like signs Claim 1 also proves the needed first branch directly. Both $H,C$ decrease strictly ($H'=-(u-at)^2/(2td)$, with equality requiring $a=b$). For the weaker alternative also $D_M\le I_P(M;Y)$. Indeed for each message the null density $h$ relative to standard Gaussian becomes $L^2h$ under $Q$, where $L$ is the reversible Gaussian noise operator with correlation $\sqrt{b/a}$. Jensen gives $\int h\ln L^2h\ge\int Lh\ln Lh\ge0$ under Gaussian measure. Hence $D_M/n\le r-C(t)$ as well, yielding the unique crossing. For the stronger alternative $C(t)\le r$ suffices.

For achievability WGW Remark 11.2 and Appendix D.1 use SHA's ordinary constraint $I_{\tilde P}(V;Y)\le I_P(V;Y)$. Gaussian replacement preserves $VX,Y$ and can only decrease this information. After reflection to positive correlations the feasible $VY$ covariance interval is $\sqrt{1-t}[-a,a]$. The projected divergence is convex in this covariance and minimized without constraint at $\sqrt{1-t}b$. Thus the binning cost before adding $r-C$ is zero for the weaker alternative and $H$ for the stronger. The weaker crossing lies in the binning range by WGW (D.18). For opposite signs Han alone attains the value. I rely on WGW Appendix D.5 for that converse.

**3. Strong converse.** Constants below may depend on the two correlations. It suffices to treat deterministic tests. For a randomized decoder, threshold its acceptance probability at $p/2$, retaining null acceptance at least $p/2$ and increasing $\beta$ by at most a factor $2/p$, absorbed by the $O(k)$ term. Write $P_x,Q_x$ for the conditional output laws. Use a ball $B$ of radius $4\sqrt{n+k}$ for each terminal. Each marginal tail is at most $e^{-2(n+k)}$ by the Gaussian squared-norm MGF. On $B\times B$ the log density ratio is $O(n+k)$, so $\ln(1/\beta)=O(n+k)$ by restricting acceptance to this box. This suffices if $k>n$.

Assume $k\le n$. Intersect each acceptance set $A_m$ with $B$. There is a set $G\subset B$ of input probability at least $p/4$ on which
$$
P_x(A_{f(x)})\ge p/4,\qquad Q_x(A_{f(x)})\le 4\beta/p.
$$
Indeed truncation at both terminals loses at most $p/4$ of null acceptance, the low conditional acceptance part loses at most $p/4$, and Markov excludes probability at most $p/4$.

Modify the encoder on $B$ by choosing $x'\in G$ within distance $\operatorname{dist}(x,G)+1$ of $x$ (first qualifying point of a countable dense subset of $G$). Send $W=(f(x'),j)$ with $j=\lceil\|x-x'\|\rceil$. Outside $B$ send a special symbol. This multiplies the message count by $O(\sqrt n)$. With $j=0$ outside, $E j^2=O(k)$ by Gaussian concentration of the 1-Lipschitz distance. Its mean is $O(\sqrt k)$ by the lower tail at zero and its variance is bounded.

On any ordinary cell $W=(m,j)$ of positive mass, every input satisfies
$$
P_x(A_m)\ge e^{-O(k+j^2)},\qquad Q_x(A_m)\le \beta e^{O(k+\sqrt n j)}.
$$
The first follows from Cauchy–Schwarz using $E_{P_x}(dP_{x'}/dP_x)^2=\exp(a^2\|x-x'\|^2/(1-a^2))$. The second compares the two alternative densities on $B$, where their log difference is $O(\sqrt n j)$.

Let $\mu,\nu$ be the null and alternative output mixtures in this cell. Form $\tilde\mu$ by conditioning each $P_x$ on $A_m$ **before** mixing with unchanged weights. Convexity gives $D(\tilde\mu\|\mu)\le O(k+j^2)$, while support gives $D(\tilde\mu\|\nu)\ge\ln(1/\beta)-O(k+\sqrt n j)$. Hence the expectation of $\ell=\ln(d\mu/d\nu)$ under $\tilde\mu$ is at least $\ln(1/\beta)-O(k+j^2+\sqrt n j)$.

To transfer this estimate to $\mu$, each Gaussian mixture score is the conditional mean of the component scores. Since the inputs lie in $B$, $|\nabla\ell(y)|\le O(\sqrt n+\|y\|)$ and $|\ell(y)|\le O(n+\|y\|^2)$ by the Gaussian density formula. Clip the argument by projection onto the ball of radius $12\sqrt n$. The clipped function is $O(\sqrt n)$-Lipschitz, unchanged on $A_m$, and its expectation under each $P_x$ differs from the original by $O(ne^{-c_0 n})$ for some $c_0>0$ by Gaussian tails ($\|ax\|\le4\sqrt{2n}$). Gaussian concentration bounds the increase in its mean on conditioning on $A_m$ by $O(\sqrt{n\ln(1/P_x(A_m))})$, by Jensen applied to the exponential moment and optimizing its parameter. Averaging within the cell gives
$$
D(\mu\|\nu)\ge\ln(1/\beta)-O(k+j^2+\sqrt{nk}+\sqrt n j).
$$
The $W$ laws agree. Average over cells, discarding the special cell at cost at most $P_X(B^c)\ln(1/\beta)$, to obtain $D_W\ge\ln(1/\beta)-O(\sqrt{nk})$. Pad this modified block by $O_R(\ln(n+1))$ ignored samples to restore rate $R$. By the block identity and $E^*\le D(P_{XY}^{(1)}\|Q_{XY}^{(1)})$ for one-letter laws, this costs only $O_{a,b,R}(\ln(n+1))$ in the bound. This proves Claim 3. The repetition argument in Claim 2 supplies the matching liminf for fixed error.

## Verification

The problem was open with no attempt directory and `lean_status: pending`. There is no frozen Lean statement to check. The finite-alphabet binary statement is separate. I checked the two message roundings, the limsup convention, the SHA threshold versus the stronger Kochman–Wang threshold, and the possible decreasing final arc in Claim 1. The strong converse uses no assertion of Gaussian optimality. I have not independently verified every step of WGW's opposite-sign proof or continuous coding theorem. The separate interactive question and the exact strong-converse decay rate are outside these results.

For $(a,b,R)=(0.8,0.4,0.5)$, 60 floating-point bisection steps give $t_R\simeq0.36017371$. The code also evaluates the unbinned choice $t=0.5$ ($H\simeq0.06845792$). Both values are illustrative.

```python
from math import log, sqrt
a,b,R=.8,.4,.5
def values(t):
    w=1-a*a+a*a*t
    k=b/(1-b*b)
    u=2*k*t*w/(1+sqrt(1+4*k*k*t*w))
    d=t*w-u*u
    H=k*(b-a*(1-t)-u)+.5*log(t*(1-b*b)/d)
    return .5*log(w/t)+H-R*log(2), H
l,h=0.,1.
for _ in range(60):
    m=(l+h)/2
    if values(m)[0]>0: l=m
    else: h=m
print(m,values(m),values(.5))
```

## Dead ends

Directly equating the block KL bound with a fixed-error converse loses a factor $1/(1-\varepsilon)$ by binary data processing. Concentrating the log likelihood under a whole message cell also fails as an argument because its output can be a widely separated mixture. Claim 3 concentrates conditionally on each input and keeps the distance index to control the alternative mass separately in each cell. The heat comparison needs $S>0$, which fails for opposite signs.

## References

- No prior attempt here. Related files under `attempts/distributed-hypothesis-testing-exponent/` include `2026-12-05-sol-lit-audit.md` (WGW v3, binary) and `2026-12-06-gemini-4-neon-zero-rate-slope.md` (finite-alphabet conditional-rate bounds).
- Z. Wen, A. Gohari and M. Wigger, [Exact Rate Exponent Tradeoff for New Classes of Distributed Hypothesis Testing Problems, v4](https://arxiv.org/pdf/2608.23465v4), unrefereed revision submitted Dec. 10, 2026. Checked (1.1)–(1.2), Theorem 11.1 and Remark 11.2, Theorem 12.2 and Appendix D, particularly (D.11), (D.17)–(D.19), (D.26)–(D.35). Claim 1 bypasses the Gaussian extremality transfer at (D.26). I also examined the doubling argument in [arXiv:2409.14148, Appendix B](https://arxiv.org/pdf/2409.14148).
- J. Liu, R. van Handel and S. Verdú, [Second-Order Converses via Reverse Hypercontractivity](https://arxiv.org/pdf/1812.10129), checked (3.24), §4.3 and Theorem 4.11. The latter treats independence with finite input. Claim 3 allows a correlated Gaussian alternative and bounds the penalty in terms of null acceptance.
- O. Rioul, [Information Theoretic Proofs of Entropy Power Inequalities](https://perso.telecom-paristech.fr/rioul/publis/201101rioul.pdf), Fisher information inequality (17) and de Bruijn identity. [Gaussian concentration, Theorem 1](https://elliotpaquette.github.io/high-dimensional-probability/lectures/11-gaussian-concentration.html) gives the Lipschitz MGF used above.
- Web searches included “Gaussian distributed hypothesis testing correlation exponents converse 2026”, “Gaussian distributed hypothesis testing optimality SHA”, “strong converse distributed hypothesis testing continuous alphabets Gaussian”, and “distributed hypothesis testing heat flow Gaussian conditional Fisher information”. I found the scalar answer in WGW v4. I did not find the block remainder or this finite-length bound in the sources checked and make no priority claim.
