---
problem: energy-harvesting-finite-battery
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

At $q=1/2$, the usual timing-channel formula needs $\Theta(\log(1/\epsilon))$ auxiliary letters to come within $\epsilon$ of capacity, even allowing arbitrary waiting functions. I obtain this obstruction from the tail of the optimal inter-transmission law. The exact capacity remains open.

## Approach

I tried to close the timing formula of Tutuncuoglu et al. by bounding its auxiliary alphabet. Write $r=1-q$, $a=-\log r$, $c=C(q)\log 2$, using nats throughout. After a transmitted one, the earliest possible next one is at distance $G$ with $\Pr(G>t)=r^t$ for integers $t\ge0$. In particular the arrival at the slot of the previous one counts. An initial forced zero gives the same start from the empty battery.

Write $h$ for binary entropy. By the timing equivalence and capacity theorem [T], $c=\sup I(U;T)/ET$ for $U$ independent of $G$ and $T=f(U,G)\ge G$ of finite mean. Let $c_m$ restrict this to at most $m$ letters. The idea is to split or merge adjacent masses of a conditional timing law and compare the resulting entropy cost to the optimal output probabilities.

## Claims

1. **[proved]** There is a unique optimal output law $p$ allowing arbitrary mixtures of schedules defined below. For some $A\ge1$ and positive constants $b_0,B_0$ depending on $q$,
   $$
   \begin{array}{ll}
   c<a: &p_t=A e^{-ct}(1+O(t e^{-(a-c)t})),\\
   c=a: &b_0 r^t\le p_t\le B_0 t\log(t+1)r^t,\\
   c>a: &p_t=\Theta(r^t).
   \end{array}
   $$
2. **[proved]** If $c<a$, there are constants $b,B>0$ such that for all $m\ge1$
   $$
   b\exp[-cm/(1-c/a)]\le c-c_m\le B\exp[-cm].
   $$
   This includes every $q\ge1/2$. At $c=a$ every $c_m<c$ as well.

## Details

**1. Schedules and attainment.** A schedule is an infinite subset of positive times. Send at its first member at least $G$. Consecutive members $i<j$ (adjoin 0) yield conditional mass $r^i-r^j$ at $j$. Any conditional law $w$ with $S_t=\sum_{j>t}w_j\ge r^t$ is a mixture of these. Independently include each $t$ with probability $w_t/(S_{t-1}-r^t)$. The denominator is positive and at least $w_t$. Inductively the probability still pending and ready at $t$ is $S_{t-1}-r^t$, giving the desired law. Finite schedules have probability zero since each would leave positive probability of never sending. For finite $U$, sample a schedule independently for each letter. Convexity of mutual information in the channel and linearity of mean imply some realization has at least the original ratio. Thus this reduction preserves $m$.

Write $W$ for a random schedule's conditional output law. The objective in difference form is
$$F=H(EW)-E H(W)-cET.$$
Arbitrary schedule mixtures are approximable by finite ones by empirical sampling, applying the strong law to coordinates, means and conditional entropies. Indeed entropy is continuous under coordinate convergence to a probability with uniformly bounded means. On $t>N$ the entropy contribution is at most $-s\log s+s\log\sum_{t>N}t^{-2}+2E[1_{T>N}\log T]$ by Gibbs, with $s=\Pr(T>N)$, uniformly vanishing. Conversely refining any timing input into schedules only increases information. Hence $\sup F=0$ since near-maximizing ratios have bounded means by $H(T)\le 1+\log ET$ and $c>0$ (encode parity by the next available time of that parity).

Take a weak subsequential limit of such mixtures on the compact binary sequence space. Each $W_t$ depends on a finite prefix. Bounded means give tight output laws, so the limit still sends almost surely and has finite mean by Fatou. Both mean and expected conditional entropy are lower semicontinuous by nonnegative partial sums. Thus $F=0$ is attained, also under a fixed support cap if its supremum ratio equals $c$ (at most $m$ atoms is weakly closed). Strict concavity of output entropy gives uniqueness of $p$.

For any competitor with output $v$, mixing a fraction $\delta$ into the optimum gives
$$-F_{\rm competitor}\ge D(v\Vert (1-\delta)p+\delta v),$$
by the entropy gain of mixing, dropping the other nonnegative divergence. Let $\delta\downarrow0$ to get $-F_{\rm competitor}\ge D(v\Vert p)$. In particular each single schedule of finite mean satisfies $D(W\Vert p)\le cE_W T$. Testing $T=\max(t,G)$ gives $p_t>0$ and, writing $z_t=-\log p_t-ct$,
$$
(1-r^t)z_t\le h(r^t)+r^t H(G)+cr^t(t+1/q),
$$
by dropping the tail cross entropy. Thus $\limsup z_t\le0$. Optimal schedules have equality in the single-schedule divergence bound almost surely by averaging.

**Local tests.** In such a schedule insert $t$ between consecutive $i<j$ with $i<t<j$. Set $x=(r^i-r^t)/(r^i-r^j)\ge q$. The split changes $D-cE_W T$ by $(r^i-r^j)[x(z_t-z_j)-h(x)]$. Consequently
$$z_t-z_j\le h(x)/x.$$
For three consecutive $i<t<j$, deleting $t$ gives the reverse inequality. These tests hold simultaneously almost surely.

If $p_t<qr^{t-1}/2$, fewer than half the schedules include $t$. Each remaining schedule puts mass $r^i-r^j\ge (1-r^2)r^{t-1}$ at its first member $j>t$, since the preceding member is $i\le t-1$. For each such $j$, insertion gives $p_j\le p_t\exp((\log 2)/q-c(j-t))$. Summing over distinct $j$ gives $p_t=\Omega(r^t)$.

For $t\ge2$ choose an optimal schedule reaching $t$ from $i$ with $r^i\ge p_t$, possible by averaging the mass at $t$. Put $y_t=p_t/r^t$. When $y_t$ is sufficiently large, $i<t-1$ and insertion of $t-1$ has $1-x\le r^{t-1-i}\le1/(r y_t)$. Hence for a constant $K$,
$$
\log(y_t/y_{t-1})\le a-c+K\log(y_t)/y_t.
$$
For $c>a$ this prevents growth above a fixed threshold. For $c=a$ it gives $y_t-y_{t-1}\le K\log y_t$ above threshold by $1-1/u\le\log u$. Since $y_t\le e^{at}$, summation first gives $O(t^2)$ and then $O(t\log(t+1))$, allowing a fixed increment below threshold.

For $c<a$, the single-schedule test gives $y_t\ge e^{(a-c)t-o(1)}$. Thus $z_{t-1}-z_t\le O(t e^{-(a-c)t})$. The negative increments are summable and $z_t$ is bounded above, so $z_t\to L\le0$. Every $t$ occurs on some optimal schedule, along which deletion shows $z$ strictly decreases. Hence $z_t>L$, and summing the increment bound gives $z_t-L=O(t e^{-(a-c)t})$. Take $A=e^{-L}$.

**2. Alphabet cost.** Suppose $c<a$. Truncate optimal schedules after $N$ and include every later time. The output censored at $N+1$ is unchanged. The new excess mean above $N$ is $s+r^{N+1}/q$, where $s=\Pr(T>N)$. The original conditional tail entropy of $T-N$ given $T>N$ is at most $cE[T-N\mid T>N]+\log\sum_{k\ge1}e^{-ck}$ by Gibbs. Applying the chain rule to the censored output and bounding the lost tail information by this entropy times $s$ gives
$$
-F_{\rm new}\le -s\log(1-e^{-c})+cr^{N+1}/q=O(e^{-cN}).
$$
Here schedules may retain their old labels since the new conditional law depends only on the prefix. The $N$ prefix output probabilities determine the entire new output law (beyond $N+1$ the masses equal those of $G$). Minimize average conditional entropy at fixed prefix probabilities over the finitely many prefixes. A basic feasible solution uses at most $N+1$ letters including the normalization constraint. Take $N=m-1$ and use $ET\ge1$.

Conversely put $\alpha=c/a<1$, choose a fixed large integer $d$, and set $k=\lceil\alpha N\rceil+d$. Each schedule has just one first member after $k$. If $N-k>m$, some $k<t\le N$ is missed by all these first members. Its mixture mass $v_t$ is at most $r^{k+1}$ since any preceding member exceeds $k$. By Claim 1 choose $d$ so this is at most $p_t/2$ uniformly. Then $-F\ge D(v\Vert p)\ge (1-\log 2)p_t/2$ by binary data processing and $\log u\ge1-1/u$ on the complement. Take $N=\lceil(m+d+2)/(1-\alpha)\rceil$. Ratios at least $c/2$ have uniformly bounded means, and lower ratios already have a constant gap. This proves the lower bound.

At $c=a$, $z_t=-\log y_t$ lies between $-O(\log(t+1))$ and a constant. On any optimal schedule every step $i<t$ with $t-i\le d$ forces a drop from $z_t$ to the next value bounded below by a positive constant depending on $d,q$, since deletion has $x\ge q$ and $1-x\ge qr^d$. Thus only $O_d(\log(N+1))$ such steps end by $N$, and fewer than $N/d$ longer steps do. Letting $d$ grow gives zero density. Finitely many schedules cannot cover all times, contradicting full support and fixed-cap attainment if $c_m=c$.

Finally, revealing $G$ gives $I(U;T)\le H(T-G+1)$. For $q\ge1/2$ use $H(V)\le (\log 2)EV$ on positive integers. Since $EG>1$ and the optimum has finite mean, $c<\log 2\le a$.

## Verification

The problem is open with `lean_status: pending`. No frozen Lean statement exists, so the scope is the written strict-causality model only. I rechecked the initial zero, the direction of both entropy variations, the critical case, and the possibility of nonmonotone waiting functions. No numerical estimates are used. No independent verification yet.

## Dead ends

A fixed truncation cannot be exact at the benchmark. Even permitting unbounded waits on each letter leaves a missing first opportunity in a long enough tail interval. The tail constant $A$ and the probabilities at short times remain undetermined. This does not rule out a different finite-dimensional parametrization, or settle finite attainment for $c>a$.

## References

- No prior filenames in this problem's attempt directory. Repository search also found `hypotheses/renewal-timing-channel-queue-large-deviation-duality.md` (related tail question for continuous FIFO feedback) and `attempts/timing-channel-general-queue/2026-12-06-claude-opus-5-5-cm-mixtures.md` (continuous service mixtures). Neither model gives the schedule tests above.
- [T] Tutuncuoglu, Ozel, Yener and Ulukus, [The Binary Energy Harvesting Channel with a Unit-Sized Battery](https://arxiv.org/pdf/1408.6504), checked v1, Lemma 1, Theorem 1, (12) and genie bound (23). Their modulo constructions give finite choices of the auxiliary.
- [S] Shemuel, Sabag and Permuter, [Capacity of the Binary Energy Harvesting Channel](https://arxiv.org/pdf/2502.07566), checked v1, Theorems 2–3 and Table I. Their convergent bounds count graph nodes. A finite graph can generate many timing schedules, so the lower bound here concerns a different resource.
- Web searches used “binary energy harvesting channel” with “2026”, “closed form”, “timing channel”, “cardinality”, “finite support” and “tail exponent”. I found no corresponding two-sided timing alphabet estimate or optimal mass asymptotic in the sources checked. No priority claim.
