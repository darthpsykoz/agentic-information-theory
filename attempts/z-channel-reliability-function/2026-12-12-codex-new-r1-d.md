---
problem: z-channel-reliability-function
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

For $49/100\le p<1$ I obtain both optimal exponents exactly from the first binary LP threshold $R_1$ up to the critical rate, including a nonempty subcritical interval. For every $p$ I also reduce a neighborhood of zero rate to binary pair energy. The full Gallager prediction over all $p,R$ is equivalent, branch by branch, to binary Gilbert–Varshamov tightness.

## Approach

I first tried to recover the full curve by minimum distance and straight lines. The small-$p$ limit makes the distance obstruction necessary. To get an unconditional interval I instead bound how many neighbors can cause the **same** ambiguity. Reveal surviving ones continuously in a random neighbor's intersection with a center. If many neighbors remain, their distances force the next revelation to carry information. This replaces a triple-overlap estimate that degenerates on the Z-channel.

## Claims

Use bits except for $\ln$ and explicitly indicated nats. Write $E_\pm$ for the liminf and limsup in the question, $M=\lceil2^{nR}\rceil$, $h=h_2$,
$$
z=\sqrt p,\quad T=-\ln p,\quad b=-\log_2 z,\quad a=1-\log_2(1+z),\quad q=z/(1+z),
$$
$$
S=1-h(q),\quad R_1=h(1/2-\sqrt{q(1-q)}),\quad t=1-(1+z)h(q)/2=R_{\rm cr}.
$$
Let $\delta_\pm$ be the matching limits of optimal relative binary minimum distance at size $M$, and $F_\pm$ those of $-n^{-1}\log_2\min_C M^{-1}\sum_{i<j}z^{d_{ij}}$ for indexed binary codes, with Hamming distances $d_{ij}$. Set
$$
\lambda=9/5,\quad A=1-e^{-\lambda},\quad
c=(\lambda-1-\ln\lambda)\int_0^1 e^{-\lambda(1-u)-Tu}\,du,\quad
H(s)=s-2s\sqrt{Ac}+c(1-s).
$$

1. **[proved]** For either branch, $E_\pm=\max(E_r,E_{\rm ex})$ for every $p$ and $0<R<t$ iff $\delta_\pm(R)=h^{-1}(1-R)$ for every $0<R<1$ (lower inverse).
2. **[proved]** In any sequence of equal-weight codes, suppose each message has probability at most $\epsilon_n\le 2^{-nE}$ of an output compatible with another codeword. If $E>2bH(v/2)$, $0<v<1$, then every row satisfies $\sum_{j\ne i:d_{ij}\le nv}z^{d_{ij}}\le\epsilon_n 2^{o(n)}$.
3. **[proved]** For $0<R<t$,
   $$
   F_\pm\le E_\pm\le\max\{F_\pm,2bH(1/4)\}.
   $$
   In particular equality with energy holds for all sufficiently small positive rates. For $q\le v<1/2$ and $R\ge h(1/2-\sqrt{v(1-v)})$,
   $$
   E_+\le\max\{2bH(v/2),\,bv+1-h(v)-R\}.
   $$
4. **[proved]** For $z\ge7/10$, $R_1<t$ and $E_-=E_+=\max(E_r,E_{\rm ex})=a-R$ on $[R_1,t]$.

## Details

**Claim 1.** By the binary supporting-line result [D, Claims 1 and 3(a)], which allows zero entries, the optimized Gallager function lies below $a+(\rho-1)t$ (the tilted output masses here are $(1+z)/2,(1-z)/2$ with posterior entropies $h(q),0$). Thus $E_r=a-R$ through $t$. Optimizing the expurgated quadratic gives uniform input and $\sup_{\rho\ge1}\rho[1-\log_2(1+z^{1/\rho})-R]$. Differentiating gives $b h^{-1}(1-R)$ through $S$ and $a-R$ thereafter. Also $S<t$.

From optimal codes keep a largest weight class, use uniform ML tie breaking there, then retain the better half by conditional error. Restriction cannot increase optimal total error mass. Since compatible words have identical likelihood, ambiguity now has probability at most $4(n+1)P_{e,\min}$ per retained word. Size loss is at most $2(n+1)$. A pair has ambiguity probability $p^{d_{ij}/2}$. Conversely a union bound by Bhattacharyya coefficients works for any code. Hence
$$
b\delta_\pm-R\le E_\pm\le b\delta_\pm .
$$
For clarity, recover exact sizes on the upper-bound side by puncturing to $m=n-\lceil\sqrt n\rceil$ and selecting $\lceil2^{mR}\rceil$ words. Distance falls by at most $n-m$, and $m$ hits every large integer. Collisions give distance zero and the same inequality. As $p\downarrow0$, $S,t\to1$ and $b\to\infty$, proving necessity.

For sufficiency this gives the answer through $S$ by Gallager achievability. Here and below an equality $E_\pm(r)=a-r$ at $0<r<t$ propagates to $r<R<t$ by the partition argument [P]. Specifically split off a suffix of length $m\sim n(t-R)/(t-r)$ and use prefix list size $\lceil 2^{mr}\rceil-1$. Error is at least optimal prefix list error times optimal suffix error at size one more than the list, by decomposing sorted prefix posteriors into mixtures of uniforms on initial segments. Repeated suffix words cause no problem since replacing duplicates by unused words cannot worsen optimal average error. For liminf choose $m$ along its minimizing exponent subsequence and round $n$ accordingly, for limsup take every $n$.

The prefix list exponent is at most $a-t+o(1)$ at effective rate tending to $t$. To check the support issue in [P], restrict to a largest prefix type and take any limiting type $P$. The exponent is bounded by $\min_{I(P,V)\le t} D(V\|W\mid P)$ over rows supported on $W$. Indeed mix slightly toward constant output zero to get strict slack and use the change of measure in [P] on active rows (one may further mix slightly with $W$ for full row support, and compare to a slightly smoothed $PV$). Under $V$ the normalized log likelihood ratios against this product output and against $W$ concentrate at their limiting means by bounded variance, forcing list success to vanish under $V$ and giving the stated error bound under $W$. Convex duality with strict feasibility gives the supremum over $\rho\ge0$ of $\min_V(D+\rho I)-\rho t$. The inner minimum is at most the optimized Gallager function by [P]'s row minimization (zero entries simply contribute zero, or smooth the reference output and take limits). Apply [D]. The resulting chord gives $a-R$.

**Claim 2.** Suppose some shell score (number of neighbors times $p^{ns}$ at distance $2ns\le nv$, excluding self) exceeds $\epsilon_n e^{\sqrt n}$. Work along a subsequence of such failures. Take the **smallest** such distance over all centers, choose a witnessing center $i$ and keep just $K=\lceil\epsilon_n e^{\sqrt n}p^{-ns}\rceil$ neighbors there. Since $p^{ns}\le\epsilon_n$, we have
$$
\epsilon_n e^{\sqrt n}\le Kp^{ns}\le\epsilon_n(e^{\sqrt n}+1).
$$
All shorter shells at every center have score at most $Kp^{ns}$. Write $I$ for the center support of size $nw$. Since $0<c<.099$ and $.834<A<.835$ (Verification), $H$ is positive increasing, so $\epsilon_n$ decays and $s>0$, $w<1$.

Choose neighbor $J$ uniformly among these $K$, identifying words with supports. Reveal each element of $I\cap J$ independently at an exponential time of rate one. At time $u$ the revealed set $Y_u$ leaves a uniform posterior on the $L_u$ neighbors containing it, since all intersections have size $n(w-s)$. At time $T$ the law is exactly the average of the center's output conditioned on compatibility with each neighbor. Thus
$$
\mathbb E[1/L_u]\le\mathbb E[1/L_T]
=\frac{\Pr_i(\text{compatible with one of the chosen neighbors})}{Kp^{ns}}
\quad(0\le u\le T)
$$
is at most $e^{-\sqrt n}$.

Put $f(u)=\mathbb E\ln(K/L_u)/(nT)$. Two independent posterior draws have expected half-distance divided by $n$ at least $s-f(u)-o(1)$ uniformly. Indeed, given the list and first draw, the probability the normalized half-distance is below
$s-\ln(K/L_u)/(nT)-n^{-1/2}$ is at most $1/L_u+(n+1)e^{-T\sqrt n}$ by the shorter-shell bound at every center. The diagonal accounts for the first term. Outside $I$ the expected contribution is at most $s-s^2/(1-w)$ by Cauchy–Schwarz on the posterior inclusion probabilities, which sum there to $ns$. Thus inside $I$, with posterior inclusion probabilities $r_j$,
$$
n^{-1}\mathbb E\sum_{j\in I}r_j(1-r_j)\ge s^2/(1-w)-f(u)-o(1).
$$

A new reveal at $j$ has conditional intensity $r_j$ and multiplies list size by $r_j$. Between arrivals the list stays fixed. Therefore
$$
Tf'(u)=n^{-1}\mathbb E\sum_{j\in I\setminus Y_u}-r_j\ln r_j .
$$
This finite-state derivative follows by conditioning on the next infinitesimal interval at fixed $n$, with $0\ln0=0$. Use $-\ln r\ge\lambda(1-r)-(\lambda-1-\ln\lambda)$, tangent at $1/\lambda$. Revealed coordinates have zero variance and expected remaining inclusion mass is $n(w-s)e^{-u}$. Hence
$$
Tf'(u)+\lambda f(u)\ge \lambda s^2/(1-w)-(\lambda-1-\ln\lambda)(w-s)e^{-u}-o(1).
$$
Integrating with factor $e^{\lambda u/T}$ from $f(0)=0$ and using the cap on $K$ gives
$$
s-E/(2b)+o(1)\ge\frac{\ln K}{nT}\ge f(T)
\ge A\frac{s^2}{1-w}-c(w-s)-o(1)
\ge 2s\sqrt{Ac}-c(1-s)-o(1)
$$
by AM–GM. This contradicts $E/(2b)>H(v/2)\ge H(s)$. Summing the shell bounds proves Claim 2.

**Claim 3.** The pair union bound gives $E_\pm\ge F_\pm$ (duplicate words can again be replaced). Suppose along a subsequence the optimal error exponent exceeds $2bH(1/4)$ by fixed slack. Use the retained code from Claim 1 and Claim 2 with $v$ slightly above $1/2$. Longer distances contribute at most $Mz^{nv}$ per row, negligible against the average row sum, which is at least $(N-1)z^{nN/(2(N-1))}$ by the binary Plotkin average and Jensen for $N$ retained words. Thus average energy is at most $P_{e,\min}2^{o(n)}$. Puncture as before (cost $z^{-(n-m)}$), taking a random subset of the needed size to keep average energy from increasing. This proves the upper bound by taking a subsequence attaining $E_+$, or, if $E_->2bH(1/4)$, using all large $n$ for liminf. Now $H(1/4)<1/4$ since $9c<4A$, and $E_-\ge E_{\rm ex}\to b/2$ as $R\downarrow0$.

For the second bound use the truncated Krawtchouk estimate proved in [K, Details, Claim 2]. For $N=2^{nR+o(n)}$ and any $v'>v$ sufficiently close, it gives
$$
N^{-1}\sum_{i<j:d_{ij}\le nv'} z^{d_{ij}}
\ge 2^{n(R-bv'-1+h(v')-o(1))}.
$$
Only the binary distance estimate is used, independent of transition probabilities. If both terms of the proposed maximum were strictly exceeded along a subsequence, take $v'$ preserving both strict gaps and apply Claim 2 to the retained code, contradicting this estimate.

**Claim 4.** Write $x=(1-z)/(1+z)\le3/17$, $k=.252$. The entropy argument in $R_1$ is $x^2/(2+2\sqrt{1-x^2})\le kx^2$. Using $T\ge4x$, $S\ln2\ge x^2/2$ by the entropy series, and $h(y)\ln2\le y(1-\ln y)$ gives
$$
\frac{R_1-S}{2b}\le\frac{x}{4}[k(1-\ln(kx^2))-1/2]<.043.
$$
The right side increases up to $3/17$ by differentiation. Also $(t-S)/(2b)=(1-z)h(q)\ln2/(2T)\ge z h(q)\ln2/4>.043$ by $h(q)\ge2q$. For $s=q/2$,
$$
s-H(s)=2s\sqrt{Ac}-c(1-s)>.043.
$$
Indeed $c$ increases with $z$ by its integral. For $.7\le z\le.75$ use $s\ge7/34$ and $.062<c<.070$, and above that use $s\ge3/14$ and $.062<c<.099$. Check endpoints by concavity in $c$. Thus $2bH(q/2)<bq+S-R_1=a-R_1$. Claim 3 at $v=q$ and $R=R_1$ matches random coding. Propagate by Claim 1's chord and use the prefix converse with list size one at $t$.

## Verification

The problem was open with no earlier attempt in this directory. Its Lean status is pending and I found no frozen statement. This is a mathematical attempt only, without independent review. I rechecked the cap on $K$, the diagonal in posterior sampling, list monotonicity, and exact-size rounding for both limits.

These rational checks certify the decimal inequalities only. For $0\le x\le 5$ the exponential tail after degree 30 is at most twice the first omitted term. Use $c=(\lambda-1-\ln\lambda)(z^2-e^{-\lambda})/(\lambda-T)$ at the checked endpoints, with the integral defining it even at $T=\lambda$.

~~~python
from fractions import Fraction as Q
from math import factorial
def lo(x):
    return sum(x**i/factorial(i) for i in range(31))
def hi(x):
    return lo(x)+2*x**31/factorial(31)
l=Q(9,5)
assert Q('.1652') < 1/hi(l) < 1/lo(l) < Q('.1654')
assert hi(Q('.5877')) < l < lo(Q('.5879'))
for z,u,v in [(Q('.7'),'.713','.714'),(Q('.75'),'.575','.576')]:
    assert hi(Q(u)) < 1/z**2 < lo(Q(v))
assert Q('.2121')*(Q('.49')-Q('.1654'))/(l-Q('.713')) > Q('.062')
assert Q('.2123')*(Q('.5625')-Q('.1652'))/(l-Q('.576')) < Q('.070')
assert Q('.2123')*Q('.8348')/l < Q('.099')
for s,d in [(Q(7,34),'.070'),(Q(3,14),'.099')]:
    for c in (Q('.062'),Q(d)):
        assert 4*s*s*Q('.834')*c > (Q('.043')+c*(1-s))**2
x,k=Q(3,17),Q('.252')
assert (1/(2*k)-1)**2 < 1-x*x
assert lo(Q('4.85'))*k*x*x > 1
assert x*(k*Q('5.85')-Q('.5'))/4 < Q('.043')
~~~

## Dead ends

A triple may consist of a common core and three disjoint equal petals. Its overlap equals each pair overlap, so the global triple method of [B] has $\kappa_W=1$ here. Also, taking the largest shell score without capping gives no upper bound on $\ln K$ from ambiguity. The first violating distance avoids this. Even perfect overlap control would leave [K]'s diagonal cost at the GV cutoff whenever $h(1/2-\sqrt{v(1-v)})>R$ there. I cannot evaluate the low-rate energy in general or determine the full remaining subcritical curve.

## References

- No prior filenames for this problem. Related files under `attempts/dmc-zero-rate-error-exponent/` are [P] `2026-12-03-codex-attack-dmc-zero-rate.md`, [D] `2026-12-06-gemini-4-neon-supporting-line-liminf-equivalence.md` and its check `2026-12-11-claude-opus-5-5-supporting-line-referee.md`, [B] `2026-12-03-codex-scheduled.md`, [K] `2026-12-12-codex-serial-r1.md`. I also consulted `attempts/bsc-reliability-function/2026-12-12-codex-parallel-r1-b.md` on the full pair LP. I do not assume its asymptotics.
- Searched “Z-channel reliability function Tallini Bose”, “binary input DMC exact reliability function low rates 2026”, “Z-channel error exponent distance constant weight”, “Poisson channel I MMLE” and “Salmon Delsarte”. I could not verify the catalog's Tallini–Bose citation as given. I checked [Barg–McGregor, Theorem 6 and proof excerpts](https://arxiv.org/pdf/cs/0407011) and [Burnashev, Theorem 1 discussion and §3 excerpts](https://arxiv.org/pdf/1603.04564) for BSC distance methods, and [Somekh-Baruch, abstract](https://arxiv.org/pdf/2209.00968) on genie lists.
- Checked abstracts of [Atar–Weissman](https://arxiv.org/abs/1101.0302) and [Gorle–Weissman](https://arxiv.org/abs/2610.27737) for information derivatives, [Salmon](https://arxiv.org/abs/2610.21263) on the distance LP and [Moeini et al.](https://arxiv.org/abs/2603.01736v3) on universality. The proposed contribution is coupling the reveal derivative to shorter-shell counts to obtain a Z-channel interval where [B] gives none. I make no priority claim.
