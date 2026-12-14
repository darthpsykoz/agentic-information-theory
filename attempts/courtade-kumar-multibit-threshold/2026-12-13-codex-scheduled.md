---
problem: courtade-kumar-multibit-threshold
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For every fixed output length $k$, coordinate selection is optimal at sufficiently low noise **uniformly in input length**. I obtain an explicit, very conservative cutoff and a stability bound for arbitrary partitions. In particular even for seven or more bits a counterexample cannot be pushed all the way to zero crossover probability by increasing dimension.

## Approach

[The earlier low-noise argument](2026-12-12-gemini-b1.md) counts edges at $p=0$ and takes a minimum over a finite set of partitions. Its error term can depend on $n$. I instead count edges across which a slightly smoothed indicator still goes almost from zero to one. Entropy production pays for these edges. Integrating a second noise flow, this time up to infinite time, shows they must account for the initial entropy, with a strict loss unless many coordinates are almost fixed on the cell.

Near a subcube I expose the noise on its fixed coordinates first. I bound the additional loss on the free coordinates even though the input to this second step is now soft. This is where a version of the edge estimate for a whole family of functions is useful.

## Claims

Use nats. Put $K=1000k$, $b=2^{-k}$, $L=\ln(1/p)$, $h=-p\ln p-(1-p)\ln(1-p)$, and assume throughout that
$$
n\ge k\ge1,\qquad L\ge K^{16}.
$$
All inputs are uniform on the sign cube, and $0<p<1/2$. Write $P_t$ for cube noise of correlation $e^{-t}$, $\tau=-\ln(1-2p)$, and $d(A)$ for the minimum uniform symmetric-difference distance to a codimension-$k$ subcube. For $F=1_A$, $a=\mathbb E F$, write $D_p(A)=-\mathbb E[(P_\tau F)\ln(P_\tau F)]$ with $0\ln0=0$.

1. **[proved]** If $|a/b-1|\le K^{-14}$, then $D_p(A)\ge h(ka+K^{-14}d(A))$.
2. **[proved]** For every $k$-bit quantizer with cells $A_j$ (including empty labels),
$$
k(\ln 2-h)-I(f(X);Y)\ \ge\ h K^{-14}\sum_j d(A_j).
$$
Equality in the coordinate benchmark occurs exactly for partitions into codimension-$k$ subcubes. Thus failure at noise $p$ requires $k>(\ln(1/p))^{1/16}/1000$.

## Details

### A common edge estimate

Here and below expectations over cubes use uniform probability. Write $\Delta_i u(x)=u(x)-u(x^{\oplus i})$, and
$$
\mathcal E(u,v)=\tfrac14\sum_i\mathbb E[\Delta_i u\,\Delta_i v],\qquad
\operatorname{Ent}(u)=\mathbb E[u\ln u]-(\mathbb E u)\ln(\mathbb E u).
$$
Here $x^{\oplus i}$ flips bit $i$. By the Walsh multipliers $e^{-t|S|}$ of $P_t$, the positive generator has bilinear form $\mathcal E$. In particular
$-\partial_t\operatorname{Ent}(P_t u)=\mathcal E(P_t u,\ln P_t u)$ for nonnegative $u$, $t>0$, with identically zero functions omitted.

Consider a family $F_w$ of indicators on a common cube, indexed by the vertices of a separate $j$-cube, $0\le j\le k$. Write $M$ for BSC noise of crossover $p$ in the index only. All sums over $w$ are **unnormalized**. Set
$$
R=\sum_w[\operatorname{Ent}((MF)_w)-\operatorname{Ent}(P_\tau(MF)_w)].
$$
Suppose $R\le K m h$ for some $m>0$. Take $s\in(0,\tau)$ at which the summed entropy production is at most $R/\tau$ by integration. Write $g=P_s F$, $u=Mg$, $\eta=pL^8$, and
$$
G_w=\min(1,\max(0,(g_w-\eta)/(1-2\eta))).
$$
Call an $i$-edge in slice $w$ a crossing if one value of $g_w$ is at most $\eta$ and the other at least $1-\eta$. Put $B_{wi}=\Pr(\text{crossing})/2$ (both orientations sampled), $B_w=\sum_i B_{wi}$, $B=\sum_w B_w$. Then
$$
B\le (1+K^{-14})R/h. \tag{1}
$$
Indeed $\|u-g\|_\infty\le kp\le\eta$. Each crossing contributes at least $(1-4\eta)\ln((1-2\eta)/(2\eta))$ to the product of differences in the form. Thus $B$ times half this quantity is at most $R/\tau$. Use $\tau\ge2p$, $h\le p(L+1)$ and $(L+1)/(L-10\ln L)\le1+K^{-14}$ for the stated range.

We will also use
$$
\sum_w\mathbb E|G_w-F_w|\le 40R,\quad
\sum_w\mathcal E(G_w,G_w)\le 4KmL,\quad
\sum_w\Pr(\eta<g_w<1-\eta)\le 16KmL^{-7}. \tag{2}
$$
For the first and third bounds, entropy is decreasing from $s$ to $\tau$ and $x\ln x-x^2/2$ is convex on $[0,1]$, so Jensen gives
$$
2R\ge \sum_w(\|(MF)_w\|_2^2-\|(Mg)_w\|_2^2)
\ge \tfrac12\sum_w\mathbb E[g_w(1-g_w)].
$$
For the last step expand in Walsh characters of both cubes. The loss in squared norm for a coefficient of tail degree $d$ is its square times $1-e^{-2sd}$ times the squared multiplier of $M$. The squared multipliers of $M$ are at least $(1-2p)^{2k}\ge1/2$, and $F_w^2=F_w$. Also $\mathbb E|F_w-g_w|=2(\mathbb E F_w-\langle F_w,P_s F_w\rangle)\le2\mathbb E[g_w(1-g_w)]$, and pointwise $|G_w-g_w|\le 2g_w(1-g_w)$. On the intermediate interval $g_w(1-g_w)\ge\eta/2$. Finally the logarithm has derivative at least one, so the summed energies of $u_w$ are at most $R/\tau$. Removing $M$ costs a factor at most two and clipping costs at most $(1-2\eta)^{-2}$, proving (2).

### Recovering entropy from crossings

We may replace $F_w,G_w$ together by their complements in any slices, writing the resulting pair as $F'_w,G'_w$. Put $\delta=2^{-10k}K^{-20}$. Then
$$
\sum_w\operatorname{Ent}(F'_w+\delta)
\le (\ln2)B + mK^{-18}. \tag{3}
$$
Here is a proof that will also keep track of slack. Replacing $F'$ by $G'$ costs at most $40KR$ by (2) and the Lipschitz bound on $x\ln x$ on $[\delta,1+\delta]$ (including the mean term). For $V=G'_w+\delta$,
$$
\operatorname{Ent}(V)=\int_0^\infty \mathcal E(G'_w,P_t\ln P_t V)\,dt. \tag{4}
$$
This follows by moving $P_t$ across the bilinear form in the entropy derivative and using convergence to the mean. Write $r=e^{-t}$ and $\ell(r)=\ln((1+r)/(1-r))$. On any edge the ratio of the two values of $P_t V$ lies between $e^{-\ell(r)}$ and $e^{\ell(r)}$ by mixing the two sections in that bit. Applying $P_t$ to the log costs another factor $r$ in the difference, so each crossing contributes at most $r\ell(r)$ before the factor $1/4$. Its integrated coefficient per unit of $B$ is $\frac12\int_0^1\ell(r)\,dr=\ln2$.

For all remaining edges with nonzero difference at least one endpoint is intermediate. We detail why these contribute negligibly even if the dimension is arbitrarily large. For any $v$,
$$
\sum_i|\Delta_i P_t v(x)|^2\le \frac{4r^2}{1-r^2}\|v\|_\infty^2.
$$
Indeed, at the noisy point $Z$ started from $x$, the functions $(x_i Z_i-r)/\sqrt{1-r^2}$ are orthonormal, and their inner products with $v(Z)$ are $\sqrt{1-r^2}\,\Delta_iP_t v(x)/(2r)$. Restrict to intermediate starting points, doubling to count both orientations. Cauchy–Schwarz, (2), and $\int_0^\infty r/\sqrt{1-r^2}\,dt=\pi/2$ bound the absolute integrated contribution by
$$
32KmL^{-3}\sup_{w,t}\|v_{w,t}\|_\infty
$$
for tests $P_t v_{w,t}$. Here $v_{w,t}=\ln P_t V$ has norm at most $K$. The same bound works for a flow on any subset of coordinates, using only its edges. Since $32K^2L^{-3}m+40KR\le mK^{-18}$, this proves (3).

### Forcing almost fixed coordinates

Assume the mass condition in claim 1 and
$$
D_p(A)\le (k+K^{-13})ah. \tag{5}
$$
Use the common estimate with $j=0$, $m=a$, $R=D_p(A)$, with no complements. Suppress $w$. In particular $B\le(k+2K^{-13})a$. Call a coordinate fixed to within tolerance if its less frequent sign under the uniform law on $A$ has probability at most $1/K$. Let $J$ be the set of such coordinates. We show $|J|\ge k$.

Suppose otherwise, and write $U=J^c$. First we show
$$
\sum_{i\in U:\ B_i\ge e^{-K^3}} B_i\ge a/2. \tag{6}
$$
Indeed the conditional variance averaged over $X_J$ satisfies
$$
\mathbb E\operatorname{Var}(G\mid X_J)\ge a-2^{|J|}a^2-160R>0.4a.
$$
For $F$ use $\mathbb E[F\mid X_J]\le2^{|J|}a$, then (2) for $G$. By differentiating $\langle G,P_t^U G\rangle$, where $P_t^U$ acts on $U$ alone, this variance equals $\int_0^\infty\mathcal E_U(G,P_t^U G)\,dt$. Here the subscript on the form restricts its sum to $U$. The noncrossing terms cost at most $32KaL^{-3}$ as in (4). Each crossing has test difference at most $e^{-t}$, so the part up to $t=1/K$ costs at most $B/(2K)$ and the whole contribution of the indices on the left of (6) is at most $\frac12\sum_{i\in U:\ B_i\ge e^{-K^3}} B_i$.

To bound the other crossings after $1/K$, put $z=1/(2K)$ and $q=1+e^{2z}$. Bonami–Beckner hypercontractivity on $U$ gives, **on each fixed $J$-slice**, the $2$ to $q$ bound for $P_z^U$. We need it on the entire cube. For a function $v$, the passage from the $L^2$ norm of the slice norms to their $L^q$ norm costs at most $2^{|J|(1/2-1/q)}\le2$. Hence
$$
\|\Delta_iP_t^U G\|_q\le 2\|\Delta_i P_{t-z}^U G\|_2,\qquad
\sum_{i\in U}\|\Delta_iP_{t-z}^U G\|_2^2\le 8Ka e^{-2(t-2z)}.
$$
For the first inequality use commutation with bit flips. The second bound uses $\mathbb E G^2\le 2a$ and $d e^{-2zd}\le K$ for degrees $d\ge1$ in $U$. Hölder on crossing events of mass $2B_i$ and Cauchy–Schwarz over indices now bound this part of the integral by
$$
\tfrac12(2e^{-K^3})^{1/(5K)}\sqrt{2B}\sqrt{8Ka}<a/100,
$$
since $1/2-1/q\ge1/(5K)$. These estimates imply (6).

Next we improve the entropy estimate on every index in (6). For $K^{-5}\le r\le 2K^{-5}$ let $V=G+\delta$ and $V_\pm$ be its two sections in bit $i$. Both means lie in $[a/K,3a]$ by (2) and $i\in U$. For either section, with $Q=K^3$,
$$
\|P_t V_\pm-\mathbb E V_\pm\|_Q\le 10K^{-3}a.
$$
To see this, first apply noise of correlation $K^{-1/2}$ from $1+1/K$ to $2$ by hypercontractivity. The initial norm is at most $4a$ since $V_\pm\le1+\delta$ and $a\ge0.999\,2^{-k}$. Subtract the mean in $L^2$, apply correlation $r K^{1/2}\sqrt{Q-1}\le 2K^{-3}$ on this centered part, then use hypercontractivity from $2$ to $Q$ at correlation $1/\sqrt{Q-1}$. All these operators act on the other bits.

Thus except on a set of probability at most $2(20/K^2)^Q\le e^{-2K^3}$, both smoothed sections lie in $[a/(2K),4a]$. The absolute log difference after mixing the bit is then at most
$$
\ell\left(r\frac{|P_t V_+-P_t V_-|}{P_t V_++P_t V_-}\right)
\le (1-1/(10K))\ell(r)
$$
by convexity. Averaging over the crossing event and the outer noise on the other bits in (4) preserves at least half this saving. Indeed the crossing event has probability $2B_i\ge2e^{-K^3}$, depends only on the other bits, and the outer kernel preserves uniform measure. Consequently the coefficient $\ln2$ on $B_i$ in (3) can be decreased by at least
$$
\frac1{40K}\int_{K^{-5}}^{2K^{-5}}\ell(r)\,dr\ge K^{-11}/40.
$$
By (6) this saves at least $aK^{-11}/80$. But
$$
\operatorname{Ent}(F+\delta)\ge a\ln(1/a)-aK^{-18}
$$
by $|(x+\delta)\ln(x+\delta)-x\ln x|\le\delta(2+|\ln\delta|)$ on $[0,1]$. Since $|a/b-1|\le K^{-14}$, we have $a\ln(1/a)\ge ka\ln2-2aK^{-14}$. Putting these estimates into the strengthened (3) would give
$$
K^{-11}/80\le 2(\ln 2)K^{-13}+2K^{-14}+2K^{-18},
$$
which fails for $K\ge1000$. Hence $|J|\ge k$.

### The local comparison

Choose $k$ coordinates from $J$, call them the head, and label their preferred pattern $0$. For the remaining tail write $F_w$ for the section at head pattern $w$. Put
$$
\alpha=\mathbb E(1-F_0),\qquad t_w=\mathbb E F_w\ (w\ne0),\qquad
\beta=\sum_{w\ne0}t_w,\qquad m=\alpha+\beta.
$$
Then $a=b(1-\alpha+\beta)$ and the distance to this particular subcube is $bm$. By the union bound $\beta\le (a/b)k/K$, so $\alpha,\beta\le 1/64$. If $m=0$ the result follows by independence. Otherwise we show
$$
D_p(A)\ge h(ka+bm). \tag{7}
$$

For a fixed tail $x$ put $S=S(x)=\{w:F_w(x)=1\}$ and let $e(S)$ count undirected internal edges of this set in the head cube. With $M$ as above for $j=k$, set $H(S)=-\sum_w (M1_S)_w\ln (M1_S)_w$. Applying head noise and then tail noise gives exactly
$$
D_p(A)/b=\mathbb E_x H(S)+R.
$$
Indeed tail noise preserves each row mean. For a singleton, $M1_S$ is the law of $k$ independent corrupted bits, so $H(S)=kh$, and for the empty set $H(S)=0$. For larger sets each exterior point has probability at most $kp$ of entering, and each neighboring member contributes $p(1-p)^{k-1}$ to this probability. Since $p(1-p)^{k-1}(L-\ln k)\ge (1-1/(16k))h$, counting the $k|S|-2e(S)$ outgoing edges gives
$$
H(S)/h\ge k|S|-2e(S)-|S\setminus\{0\}|/8
$$
in all cases, using $|S|\le2|S\setminus\{0\}|$ for $|S|\ge2$.

If $R>Kmh$, (7) follows already since $e(S)\le k|S\setminus\{0\}|$. Otherwise apply (1)–(3) complementing just row $0$. Write $m_0=\alpha$ and $m_w=t_w$ elsewhere. For a Boolean function $D$ of mean $v$,
$$
\operatorname{Ent}(D+\delta)
\ge v\ln(1/(v+\delta))-v.
$$
Indeed the term at $1+\delta$ is nonnegative and $\delta\ln(1+v/\delta)\le v$. Thus
$$
R/h\ \ge\ \sum_w m_w\big[\min(\log_2(1/m_w),6k)-2\big]-m/8. \tag{8}
$$
Use zero contribution at zero mass. Here $v+\delta\le\max(v,2^{-6k})(1+2^{-4k})$ and $(1+\ln(1+2^{-4k}))/\ln2<2$. Replacing $(1+K^{-14})R/h$ by $R/h$ and absorbing the error in (3) costs at most $m/8$.

To compare with internal edges, call a nonzero row large if $t_w\ge 2^{-6k}$, and write $T$ for the set of large rows. Each small nonzero row pays at most $2kt_w$ towards twice the expected edge count, even charging all its incident edges. Edges joining $0$ to large rows cost at most $2\sum_T t_w$. The remaining cost is at most
$$
2\sum_{\{v,w\}\text{ edge in }T}\min(t_v,t_w)
\le\sum_{w\in T}t_w\log_2(\beta/t_w).
$$
For the inequality integrate over level sets $\{w\in T:t_w\ge z\}$ of size $N_z$. The classical cube edge inequality gives $2e\le N_z\log_2 N_z$ (also proved by induction in [the earlier attempt](2026-12-12-gemini-b1.md)). Jensen for $\log_2$ on $0<z<t_w$ and $\int N_z\,dz\le\beta$ give the display. Empty sums are zero.

Each large row retains at least $t_w(\log_2(1/\beta)-4)\ge2t_w$ in (8) after its charges. Each small nonzero row retains at least $(4k-2)t_w$, and the complemented row contributes at least $4\alpha$ before the common error. Thus $R/h\ge 2\mathbb E e(S)+2m-m/8$. Combining with the head estimate proves (7). This completes claim 1 under (5). If (5) fails, $d(A)\le a+b\le3a$ gives claim 1 immediately.

### Passing to partitions

By reversibility the posterior label probabilities are $P_\tau 1_{A_j}$. Thus $H(f(X)\mid Y)=\sum_j D_p(A_j)$. If all cell masses are in the window of claim 1, sum and use $H(f(X))\le k\ln2$. Otherwise the entropy deficit of the label law from uniform is at least $2b^2K^{-28}$ by binary grouping and Pinsker. This exceeds $(k+2)h$ since $h\le (L+1)e^{-L}$ and $L\ge K^{16}$. Since $\sum_j d(A_j)\le2$, the desired bound follows even discarding the entire conditional entropy. Conversely any such tiling has uniform labels and, given a label, the $k$ fixed positions pass through independent BSCs while the remaining positions stay independent fair bits. This proves claim 2.

## Verification

This is a hand proof, unrefereed. The problem has `lean_status: pending`. The frozen `CourtadeKumar.lean` has a Boolean codomain and does not state this multibit problem. No formal proof is claimed.

Run `python3 attempts/courtade-kumar-multibit-threshold/code/low_noise_cells.py` ([source](code/low_noise_cells.py)). As separate finite checks, the script verifies the squared-norm comparison underlying (2) at $s=\tau$ and bounds the entropy directly. At $p=1/16$ all 14,746 non-subcube sets of size $2^{4-k}$ on four bits, $1\le k\le4$, have $D_p>kah$. It also tests a subcube with six free coordinates after deleting its all-zero point and adding one point outside. For $k=2,3,4$, each nonzero head pattern, each tail weight $0,\ldots,6$ (first positions set), and $p=1/16,1/64$, all 350 checks give $D_p>h(ka+2/2^{k+6})$. These tests use integer BSC convolutions and outward bounds from the log series. They are outside the proved uniform interval and do not justify extrapolation.

## Dead ends

I tried to prove the two-bit bound throughout the noise range by charging the losses on successive coordinate blocks. The raw losses overlap. For parity on two bits each individual bit noise incurs conditional entropy $h$, while the joint loss is the binary entropy at $2p(1-p)$, strictly below $2h$ because the parity of the two errors loses information. The same overlap occurs for one-sided cell losses by symmetry. In (7) only the residual loss after the head noise can be used. At moderate noise the head mixing need not preserve almost full crossings, and (1) no longer gives the edge coefficient needed for rigidity. The threshold $k^*$ remains open.

## References and novelty check

- [2026-12-12-gemini-b1.md](2026-12-12-gemini-b1.md), especially claims 1 and 5. The seven-bit witness and the fixed-dimension low-noise expansion are prior work here. The advance over claim 5 is a common cutoff for **all** dimensions and quantitative stability.
- [2026-12-12-codex-new-r1-c.md](2026-12-12-codex-new-r1-c.md) proves uniform results at the opposite noise endpoint for two and nearly balanced three bits.
- Mahdavifar and Beirami, [The Most Informative Bit and Beyond](https://arxiv.org/pdf/2609.26444), especially the entropy flow and Conjecture 13 in Section VI. Their all-noise scalar theorem and multibit constructions leave open the uniform low-noise regime for general fixed output length.
- Ky and Tran, [Stability of the Courtade–Kumar inequality](https://arxiv.org/pdf/2609.31797), Theorem 1.1 and the entropy production setup. Their stability theorem concerns a single bit.
- O’Donnell, [Analysis of Boolean Functions](https://www.math.tau.ac.il/~amnon/Classes/2016-PRG/Analysis-Of-Boolean-Functions.pdf), Chapter 9, the $(2,q)$ and $(p,2)$ hypercontractivity theorems.
- I searched for multibit Courtade–Kumar low-noise optimality, subcube rigidity, dimension-free noisy indicator entropy, and seven-bit counterexamples. The [multibit high-noise project](https://mathematics.distributed.systems/problems/open-information-hypercube-frontiers.html) also addresses the opposite endpoint. I did not find the all-$k$ low-noise statement in these checks. This is not a priority claim.
