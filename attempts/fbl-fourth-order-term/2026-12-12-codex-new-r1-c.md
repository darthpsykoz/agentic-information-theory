---
problem: fbl-fourth-order-term
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

For fixed real AWGN SNR and average error, imposing exact power costs at most $O(e^{-c\sqrt n})$ in log code size at the **same** blocklength and error target. The cone converse and exact spherical random coding then bracket the fourth term within Euler's constant in nats, also for maximal error. The optimal limit remains open.

## Approach

I tried to match the optimal decoder to circular cones. The missing information is the overlap of competing caps. One can still eliminate the radial freedom by showing that almost every ML cell of an optimal code has a strictly positive outward success derivative. On the coding side, retaining the exact probability of no competing codeword gives a smaller loss than the union bound.

## Claims

Write $a=\sqrt P$, $z=\Phi^{-1}(\varepsilon)$, $C=\frac12\ln(1+P)$, $V=P(P+2)/(2(1+P)^2)$ and $L_n=nC+\sqrt{nV}z+\frac12\ln n$. Use nats throughout, so the catalog residual in bits is $(\ln M^*-L_n)/\ln 2$. Put
$$
U=\frac{6+6P+4P^2+P^3}{6(1+P)^2(2+P)}z^2
 +\frac{P(5P+9)}{6(1+P)(2+P)}
 +\frac12\ln\frac{2\pi P}{(1+P)^2}.
$$

1. **[proved]** For average error and some $c=c(P,\varepsilon)>0$,
   $0\le\ln M^*_{\rm ball}-\ln M^*_{\rm sphere}=O(e^{-c\sqrt n})$.
2. **[proved]** For either power constraint and either average or maximal error,
   $$U-\gamma\le\liminf_n(\ln M^*-L_n)\le\limsup_n(\ln M^*-L_n)\le U,$$
   where $\gamma$ is Euler's constant. The lower endpoint is exact for the threshold on **ensemble mean** error of independent uniform sphere codes.

## Details

**Claim 1.** Take $M=M^*_{\rm ball}$, so $\ln M=L_n+O(1)$ by the known third-order result. At this size maximize average success over the closed ball of radius $R=a\sqrt n$ for each word. With Gaussian rows $w_x$ the objective times $M$ is $\int\max_i w_{x_i}$, continuous by $L^1$ continuity, so a maximizer exists. Write $D_i$ for its ML cells, $q$ for the $N(0,(1+P)I)$ density and $s=1-\varepsilon$. Under $Y=x+Z$, with $r=\|x\|$ and first axis along $x$ (arbitrary at zero),
$$
I_x=\ln(w_x(Y)/q(Y))=nC-\frac{R^2-r^2}{2(1+P)}
 +\frac{rZ_1-P(\|Z\|^2-n)/2}{1+P}.
$$
For $r/\sqrt n\to a$, the centered random part divided by $\sqrt n$ converges jointly with $Z_1$ to $(T,Z_1)$ in the corresponding order, with $T=(aZ_1-PG/\sqrt2)/(1+P)$ and $G$ an independent standard normal, by the CLT on the remaining coordinates. Thus $\operatorname{Var}T=V$.

*Replacement.* Every cell has success at least $s-o(1)$ uniformly. Indeed, remove one word and let $g$ be the maximum remaining density. Draw a replacement $X\sim N(0,PI)$ conditioned on $R^2-1\le\|X\|^2\le R^2$. This event has mass $\Theta(n^{-1/2})$ by the chi-square density and Stirling, so the induced output density is at most $O(\sqrt n)q$. Under this joint law,
$$
\Pr[g(Y)>Mn^2q(Y)]\le O(\sqrt n)\int g/(Mn^2)=O(n^{-3/2}),
\qquad \Pr[I_X\ge\ln(Mn^3)]\to s.
$$
On the latter event outside the former, $g/w_X\le1/n$. Hence $\mathbb E\int(w_X-g)_+\ge s-o(1)$. Optimality gives the same lower bound on the removed word's marginal contribution, at most its cell success. This also excludes duplicates for large $n$.

*Outward derivative.* There are constants $b,d>0$ such that every cell with $q(D_i)\le e^{b\sqrt n}/M$ satisfies
$$
m_i=\mathbb E[Z_1\mathbf1\{x_i+Z\in D_i\}]\ge d.
$$
Otherwise take a sequence with $b\downarrow0$, $n\to\infty$ and $m_i$ below half of $m=\mathbb E[Z_1\mathbf1\{T\ge\sqrt V z\}]=a\phi(z)/((1+P)\sqrt V)>0$, where $\phi=\Phi'$. For $A=\{I_{x_i}\ge\ln M-b\sqrt n-\ln n\}$ the row mass of $D_i\setminus A$ is at most $1/n$. Thus $\Pr(A)\ge s-o(1)$. Necessarily $(R^2-r^2)/\sqrt n\to0$. An unbounded subsequence tending to infinity gives probability tending to zero by the uniform $O(n)$ variance, and a positive finite subsequential limit shifts the Gaussian threshold strictly upward. Hence $\Pr(A)\to s$, the row mass of $A\triangle D_i$ tends to zero, and joint convergence with uniform integrability gives $m_i\to m$, a contradiction.

The derivative of row success on the **fixed** cell under outward translation is $m_i$. Any interior word with this derivative positive could be moved while retaining the decoder, contradicting optimality. Thus at most $M e^{-b\sqrt n}$ words are interior, by summing $q(D_i)$.

*Preserving the error target.* Let $w_{(1)},w_{(2)}$ be the two largest densities pointwise. On every cell satisfying the derivative bound, shifting the observation inward along its axis by $h=n^{-1/2}$ decreases its probability of membership by $hm_i+O(h^2)$, by Taylor expansion of the translated normal density (the second derivative has bounded $L^1$ norm). Thus at least $hd/2$ of the row mass starts inside and leaves. There some competitor catches up after the shift, so initially $w_{(2)}/w_{(1)}\ge e^{-2Rh}$ since log likelihood ratios have gradient norm at most $2R$. Summing gives $M^{-1}\int w_{(2)}\ge k/\sqrt n$ for some $k>0$.

Keep a uniform subset of $K=M-\lceil M e^{-b\sqrt n/2}\rceil$ words. Its expected average ML success is at least the old success plus
$$
\frac{M-K}{M-1}\frac1M\int w_{(2)},
$$
by counting the winner retained and the runner-up retained with winner absent. In a subset attaining this bound, replace all interior words by distinct unused sphere points. This loses at most $M e^{-b\sqrt n}/K$ in success, less than the gain for large $n$. Hence $M^*_{\rm sphere}\ge K$, proving Claim 1.

**Claim 2.** For a sphere word put $S=(R+Z_1)/\sqrt H$, $H=\sum_{j=2}^n Z_j^2$. Let $p_n(t)$ be the uniform cap fraction at cosine $t/\sqrt{1+t^2}$, $J=-\ln p_n(S)$ and $F$ its CDF. For sphere codes the error is at least $F(\ln M)$. Indeed the directional row density increases with cosine by integration over radius, so a cap maximizes success for a given solid angle, with concave success as a function of that angle. ML cells are cones, so Jensen applies. Claim 1 transfers the resulting log-size converse to the ball.

Here are details of the local expansion used for both bounds. The $\varepsilon$-quantile $j_n$ of $J$ is $L_n+U+o(1)$, the cone expansion of Yavas–Kostina–Effros (YKE), §VI-C. To check constants, integration by parts in the cap integral gives, locally uniformly near $a$,
$$
-\ln p_n(t)=\tfrac n2\ln(1+t^2)+\tfrac12\ln n+\ln\frac{\sqrt{2\pi}t}{1+t^2}+O(n^{-1}),
\qquad (-\ln p_n)'(t)\sim nt/(1+t^2).
$$
Indeed the cosine density is proportional to $(1-u^2)^{(n-3)/2}$ with normalizer $\sim\sqrt{n/(2\pi)}$ by Stirling, and integrating using the derivative of $(1-u^2)^{(n-1)/2}$ gives relative error $O(1/n)$. Write $B=\sqrt{1+P/2}$. The quantile of $S$ is
$$
a+Bz/\sqrt n+v/n+o(n^{-1}),\quad
v=a/2+a/(4B^2)+a^3/(6B^2)+(a/2-a^3/(24B^2))z^2.
$$
For verification set $D=(H-n+1)/\sqrt{2(n-1)}$, $u=Bz$, $f(x)=\Phi(u+ax/\sqrt2)$. At $t=a+u/\sqrt n+v/n$, expanding $\mathbb E\Phi(t\sqrt H-R)$ gives leading term $\mathbb E f(G)=\varepsilon$ and coefficient of $n^{-1/2}$
$$
\tfrac{\sqrt2}{3}\mathbb E f'''(G)+
\mathbb E\left[\phi(u+aG/\sqrt2)(v+uG/\sqrt2-a/2-aG^2/4)\right].
$$
Indeed the square-root Taylor remainder contributes $O(n^{-1})$ in expectation by bounded moments of $D$ and exponentially small chi-square tails outside $|H/n-1|\le1/2$. For $\mathbb E f(D)$ replace standardized centered squares one at a time by normals. Taylor through degree three gives the displayed skew term from third moment $2\sqrt2$, with total fourth-order remainder $O(1/n)$ and intermediate third derivative expectations tending uniformly to $\mathbb E f'''(G)$ by the Lyapunov CLT. In the other term ordinary CLT and bounded moments suffice. Completing the square gives tilted mean $-au/(\sqrt2 B^2)$ and variance $1/B^2$ for $G$, yielding the stated zero of the coefficient. Varying $v$ by fixed $\pm\delta$ brackets the quantile. Substitution into the cap expansion gives $U$.

Uniformly for $|x|\le 3\ln n$, $\sqrt n F'(j_n+x)\to\phi(z)/\sqrt V$. Indeed the inverse cap argument stays at $a+Bz/\sqrt n+O(\ln n/n)$, and the density of $S$ there divided by $\sqrt n$ is $\mathbb E[\sqrt{H/n}\,\phi(t\sqrt H-R)]\to\phi(z)/B$ by the CLT and uniform integrability. Divide by the log-cap derivative above with the corresponding scaling.

For independent uniform sphere words the exact mean error is
$\mathbb E[1-(1-e^{-J})^{M-1}]=\mathbb E F(-\ln W)$, with $W$ the minimum of $M-1$ independent uniforms independent of $J$. Write $A=-\ln(MW)$. Then $\mathbb E A=\sum_{k=1}^{M-1}1/k-\ln M\to\gamma$ by integrating the tail, and for $x>0$ its right and left tails are bounded by $e^{-x}$ and $\exp(-e^x/2)$ respectively. For $\ln M=j_n+\ell+o(1)$, truncate at $|A|\le2\ln n$ and use the local density to get
$$
\mathbb E F(-\ln W)=\varepsilon+\frac{\phi(z)}{\sqrt{nV}}(\ell+\gamma)+o(n^{-1/2}).
$$
Monotonicity and rounding prove the ensemble threshold.

For maximal error fix the transmitted word by rotation. Let $E$ be its conditional error as a function of the random competitors and $D_j$ the decrease on deleting competitor $j$. Then $\sum_j D_j\le1$ by disjointness of unique defeats, and $D_j\le Q(\|x_j-x\|/2)$. With exponentially high probability all competitors are at distance at least $\eta\sqrt n$ for sufficiently small fixed $\eta>0$, by the cap bound at cosine $1-\eta^2/(2P)$ whose exponent tends to infinity as $\eta\downarrow0$, and a union bound. Thus $\operatorname{Var}E\le\sum_j\mathbb E D_j^2\le\mathbb E\max_j D_j=e^{-\Omega(n)}$ by variance tensorization (deletion gives a predictor independent of that coordinate). For $\ell<-\gamma$, Chebyshev gives an exponentially small expected fraction of messages above $\varepsilon$. Delete those messages in a realization with at most that fraction. This costs $o(1)$ in log size and cannot increase retained errors.

## Verification

The problem is open with `lean_status: pending`. No frozen statement was found, so this checks the written mathematical question only. No formal verification or numerical evidence is claimed. The derivative argument uses $P>0$ and $\phi(z)>0$ even for $\varepsilon\ge1/2$. The thinning gain is needed because deleting exceptional words alone could raise average error.

Compared with YKE Theorem 5, (93)–(97), the lower constant increases by $1-\gamma$ and the ball upper constant decreases by $\frac12[\ln(1+P/2)-P/(P+2)]>0$ nats. The equal-power upper constant was already in §VI-C. Searches for “AWGN channel fourth order exact constant”, “Euler–Mascheroni constant” with “channel skewness”, “cone-packing” with “maximal power”, and optimal AWGN codewords on the power shell located the related results below. I found no matching fixed-SNR shell equivalence or two-sided refinement in those sources. Priority is uncertain.

## Dead ends

For a deterministic sphere code let $N_t$ count caps of fraction $t/M$ covering a uniform direction, $0<t<M$. Let $g(t)$ be a word's directional density relative to uniform measure at that cap boundary. ML success is $M^{-1}\mathbb E g(T_*)$, where $T_*$ is the first covering value of $t$. Since $g$ decreases, layer integration gives the exact excess error over the cone bound
$$
\frac1M\int_0^M [\min(t,1)-\Pr(N_t>0)]\,(-dg(t)).
$$
Indeed $\Pr(T_*\le t)=\Pr(N_t>0)$, and a uniform $T_*$ on $[0,1]$ would give the cone success by cap integration. Random coding averages coverage to $1-(1-t/M)^M$. At $t=1$ this falls short of the cone bound by a nonvanishing amount. Knowing $\mathbb E N_t=t$ cannot select the optimal coverage profile across this transition. I cannot prove convergence or exact extrema for optimal codes. The BSC remains untreated.

## References

- No earlier file in `attempts/fbl-fourth-order-term/`. Related repository checks included `attempts/awgn-reliability-low-rate/2026-12-06-gemini-4-neon-cone-pair-energy-phase.md` (cone conditioning and dimension lift) and `attempts/gaussian-erasure-channel-dispersion/2026-12-08-codex-scheduled.md` (exact-power compactness).
- R. C. Yavas, V. Kostina and M. Effros, [Third-order Analysis of Channel Coding in the Small-to-Moderate Deviations Regime](https://arxiv.org/pdf/2203.01418), v3, Theorem 5 and §VI-C, especially (275)–(276) and the following constants.
- R. R. Müller, [On Approximation, Bounding & Exact Calculation of Average Block Error Probability for Random Code Ensembles](https://arxiv.org/pdf/2003.06807), v4, §III-C–D, exact spherical ensemble integral (19)–(21) and median comparison.
- N. Zlatanov, [Random Spherical Codes at High SNR](https://arxiv.org/pdf/2607.14768), abstract, Theorem 4 (69) and conclusion. The same Euler constant occurs with high SNR taken first.
- K. Bao, W. Xu and X. You, [Non-asymptotic Sphere-Packing Bounds for Finite-Blocklength Scalar Gaussian Multiple-Access and Broadcast Channels](https://arxiv.org/pdf/2611.04647), introduction and Table I checked for scope and comparison to YKE.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
