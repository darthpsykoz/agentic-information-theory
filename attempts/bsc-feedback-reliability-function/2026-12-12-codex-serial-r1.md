---
problem: bsc-feedback-reliability-function
date: 2026-12-12
attempter: codex-serial-r1
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

For four messages, alternating the posterior ranks between the inputs is exactly optimal at every horizon, simultaneously for ordinary decoding and both nontrivial list sizes. This resolves the unrestricted conjecture in `2026-12-08-codex-scheduled.md` and makes its ordinary error prefactor exact. For lists of three I obtain a stretched exponential correction to the exponent. The general positive-rate question remains open.

## Approach

I tried to attain the straight-line converse by contracting a homogeneous function of the likelihoods. Even three equal likelihoods obstruct the pair potential below. I then looked for an exact solution of the four-label Bellman problem that arises on restricting a feedback suffix. The key to commuting questions is to keep **two** optimal rank splits available at every state.

## Claims

Write $q=1-p$, $0<p<1/2$, $z=p/q$, $a=z^{1/3}$, $L=q(a+a^2)$ and $B=2\sqrt{pq}$. Let $P_j(n)$ be the optimal probability of missing the true message with a list of size $j$ for four equiprobable messages.

1. **[proved]** For every prior on four labels and every horizon, the split $13|24$ in descending posterior order, followed recursively and decoded by the top $j$ posteriors, is optimal over all causal encoders for each $j=1,2,3$. One may freely substitute $14|23$ for $j=1,3$ or $12|34$ for $j=2$ at any node. The same rules maximize the sum over output words of the number of labels at or below any mismatch cutoff, capped at $j$, with arbitrary real initial scores and ascending score order.
2. **[proved]** For some $c_p>0$,
   $$
   P_1(n)=L^n\left((1+a+a^{-1})/3+O_p(e^{-c_p n})\right),\qquad
   P_2(n)=\Pr(X>n/2)+\tfrac12\Pr(X=n/2),\quad X\sim\mathrm{Bin}(n,p).
   $$
3. **[proved]** With natural logs and $b=\tfrac14\ln(q/p)$,
   $$
   \ln P_3(n)=n\ln B-\tfrac32(\pi^2 b^2 n)^{1/3}+O_p(\ln(n+2)).
   $$

## Details

**1.** Fix an integer cutoff and integer scores. A question increments one side by one on one output and the other side on the other output. Sum the capped counts with unit weight over leaves. Fix any ordering of ties at the parent. Call the two splits specified for the given $j$ admissible.

With one use left, let $l$ scores be strictly below the cutoff and $k$ equal it. The two counts before capping are $l+s,l+k-s$ where $s$ boundary labels are on one side. If $l\ge j$ or $k\le j-l$, the answer is independent of the split. Otherwise for $j-l=1$ it suffices to separate the first two boundary labels, ranks $j,j+1$. Both admissible splits do so. For $j-l\ge2$ and $k>j-l$, any balanced split distributes the three or four boundary labels as evenly as possible, maximizing the capped sum by concavity.

Induct on the remaining horizon. If a fixed split $T$ is admissible in both children of $S$ (ties may be ordered separately), the optimized value starting with $S$ is at most that starting with $T$. Indeed choose $T$ second by induction, swap the questions and transpose the four continuations. The labeled increments commute. In particular mutual admissibility after each other proves equality.

For $j=1,3$, admissibility means separating the first two ranks and the last two. After asking either admissible split, the two smallest can be chosen as the old top two or one whole side, since order within each side persists. The other admissible split separates all three possible pairs. After $12|34$ the possibilities are $12,34,13$, all separated by $14|23$. After isolating $i$, write the others in score order $u,v,w$. The first two are $u,i$ or $u,v$, both separated by $uw|iv$, also admissible at the parent.

For $j=2$, admissibility means separating the extremes. After $12|34$ the minimum can be chosen in $13$ and the maximum in $24$. After $13|24$ or $14|23$ the minimum can be chosen in $12$ and the maximum in $34$. Thus the two admissible splits commute with each other and dominate the third. For a singleton $i$ use the same $u,v,w$. If $d_i>d_u$, then $u$ stays a minimum and a maximum lies in $\{i,w\}$, so use $uv|iw$. If $d_i<d_w$, use $wv|iu$ by reversal. Integer gaps justify persistence. In the remaining all-tied case any balanced split separates some extremes in both children. These choices are also admissible at the parent for a suitable ordering of ties.

Constant questions preserve order. All arguments allow any parent tie ordering because optimized action values are invariant under permutations of equal labels. This proves the induction, including equality of both admissible choices. The zero horizon is trivial.

For real scores and cutoff $t$, round each $d_i$ to $\lceil d_i-t\rceil$ and use cutoff zero. Order is weakly preserved and rounding commutes with updates. For positive priors use $d_i=\log_z\pi_i$. At each leaf the sum of the $j$ largest joint masses equals $q^n$ times the sum of $z^D$ over the $j$ smallest final scores $D$. This is a nonnegative combination of capped cutoff counts by telescoping over the finite score range. Zero priors may be assigned scores beyond every supported score by more than the horizon, with tied zero labels interchangeable. If support size is at most $j$, success is automatic with the top list.

**2.** Claim 1 makes the $14|23$ calculation of `2026-12-08-codex-scheduled.md`, Claim 2 and Details §2, applicable without restriction. For $j=2$ use $12|34$ and preserve two original pairs through ties. Each pair always has equal internal scores. Transmit the pair index repeatedly and return the more likely pair, giving the stated binomial error.

**3.** Use $14|23$ and count outputs under independent fair bits. At time $t$ sort mismatch scores $d_1\le\cdots\le d_4$ and put $r=d_4-d_1$, $A=2d_4-t$. The sum is $2t$ and $d_3-d_2\le1$. Indeed incrementing the extremes leaves the top numerical value $d_4+1$ and the largest two among $d_1+1,d_2,d_3$ differ by at most one. Reflection and reversal give the middle increment case. Consequently $d_3-d_2=r\bmod 2$ and
$$
 d_2=\lfloor(t-A+r)/2\rfloor,\quad d_3=\lceil(t-A+r)/2\rceil,\quad
 A\in I_r=[\lceil r/2\rceil,\lfloor3r/2\rfloor]\cap\mathbb Z.
$$
At fixed $r$, $A$ attempts a fair step $+1$ (extremes) or $-1$ (middle). The upward step changes the range precisely when $d_1=d_2$, i.e. at the upper endpoint. The downward step does so when $d_3=d_4$, at the lower endpoint. In either exit the new state is $(r+1,A+1)$, within one site of an endpoint of $I_{r+1}$. This includes $I_0=\{0\}$. The omitted likelihood at a leaf gives exactly
$$
 P_3(n)=\tfrac14 B^n\,\mathbb E e^{-2b A_n}.
$$

Here are matching confinement estimates. Let $m_r=|I_r|=2\lfloor r/2\rfloor+1$ and $T_k$ be the first time the range reaches $k$. Index a level of length $m$ by $1,\ldots,m$ with absorbing sites $0,m+1$. For $r\le k$ set $\theta=\pi/(m_k+2)$ and $s=-\ln\cos\theta$. The exit time $H$ starting at $i$ satisfies
$$
 \mathbb E_i e^{sH}\le
 \frac{\cos(\theta(i-(m+1)/2))}{\cos(\theta(m+1)/2)}.
$$
Indeed the cosine times $e^{st}$ is a positive martingale until exit, so stop at $H\wedge t$ and use Fatou. From distance at most two to an absorbing site the ratio is at most $1+2\theta\tan(\theta(m+1)/2)\le1+4/(m_k+1-m)$. Each length occurs at most twice. Multiplying conditional bounds over levels gives $\mathbb E e^{sT_{k+1}}\le C(k+2)^C$ for an absolute $C$. Thus
$$
 \mathbb E e^{-2bA_n}\le
 \sum_{k=0}^n C(k+2)^C\exp\left(-bk-\frac{\pi^2 n}{2(k+3)^2}\right)
$$
by $A_n\ge r_n/2$, $r_n\le k\iff T_{k+1}>n$ and $s\ge\theta^2/2$. Minimizing $bx+\pi^2 n/(2x^2)$ over $x>0$ gives the claimed upper estimate.

Conversely choose $k$ nearest $(\pi^2 n/b)^{1/3}$. The mean exit time $i(m+1-i)$ follows by the second-difference recursion, hence $\mathbb E T_k=O(k^2)$ by the entry locations. With probability at least half for large $n$, $T_k\le n/2$. From any entry site, for $N=n-T_k$ further steps, the probability to stay inside and end at one of the first two sites of $I_k$ is at least
$$
 c m^{-3}\cos(\pi/(m+1))^N,\qquad m=m_k.
$$
To see this, choose the endpoint site among indices 1 and 2 of matching walk parity. The killed transition matrix has orthonormal eigenvectors $\sqrt{2/(m+1)}\sin(\pi ji/(m+1))$ with eigenvalues $\cos(\pi j/(m+1))$, $1\le j\le m$, by substitution and sine orthogonality. The first and last terms add with coefficient at least $c' m^{-3}$. The remainder is bounded by $\cos(2\pi/(m+1))^N$ by Cauchy–Schwarz, negligible since $N/m^2\gg\ln m$. On this event $A_n\le k/2+2$. Using $N\le n$ and $n\ln\cos(\pi/(m+1))=-\pi^2 n/(2k^2)+O_p(1)$ proves the reverse estimate.

## Verification

Sol High (gpt-6.2-sol) formalized the cutoff part of Claim 1 in
[FourMessageExchange.lean](../../lean/InfoTheory/Solutions/BscFeedbackReliabilityFunctionSupport/FourMessageExchange.lean).
`fourMessage_threshold_optimal` compares against every depth-indexed causal tree on four
labels, for every horizon, real initial score vector, real cutoff, and list size 1, 2, or 3.
`Tree.alternatingTree_greedy` certifies that the same alternating policy is admissible for
all three list sizes. The proof clips the adjacent integer score gaps to $0,1,2$ while
preserving the comparisons in both children. Kernel reduction checks the exchange on
the 27 resulting gap patterns and the one-use boundary calculation on four scores classified
as negative, zero, or positive. The induction and ceiling reduction cover the unrestricted
horizons and real scores.

Sol High also formalized the passage from cutoff counts to list likelihoods in
[FourMessageRewards.lean](../../lean/InfoTheory/Solutions/BscFeedbackReliabilityFunctionSupport/FourMessageRewards.lean).
`fourMessage_reward_optimal` applies to every nonincreasing reward on the scores of the
selected labels. `fourMessage_likelihood_optimal` takes reward $s\mapsto z^s$ for
$0<z\le1$. This gives the list success comparison in score coordinates, up to the common
BSC factor $q^n$. Translating between the tree and the frozen encoder API, handling zero
prior weights, and the formulas in Claims 2 and 3 remain analytic.

Both modules passed `lake build` and independent `lake env leanchecker` replay. The axiom
guards passed and `#print axioms` reported only `propext`, `Classical.choice`, and `Quot.sound`
for the main theorems. The frozen positive-rate computability statement remains unverified
in Lean. The four-label exchange does not provide an effective tail bound as the message
count grows exponentially.

The following independent integer check passed for all indicated states through eight uses and all reachable walk transitions through fifty uses. It tests ties, boundary cutoffs and the single-site levels. The proofs cover arbitrary lengths.

```python
from functools import lru_cache
from itertools import combinations_with_replacement as tuples

def child(s,m,b):
    return tuple(sorted(x+(((m>>i)&1)^b) for i,x in enumerate(s)))

@lru_cache(None)
def V(s,h,L):
    if not h: return min(L,sum(x<=0 for x in s))
    return max(Q(s,h,L,m) for m in range(1,16,2))

def Q(s,h,L,m):
    return sum(V(child(s,m,b),h-1,L) for b in (0,1))

for h in range(1,9):
    for s in tuples(range(-h,2),4):
        for L in (1,2,3):
            for m in (5,3 if L==2 else 9):
                assert Q(s,h,L,m)==V(s,h,L)
S={(0,0,0,0)}
for t in range(50):
    T=set()
    for s in S:
        r=s[3]-s[0]
        a=2*s[3]-t
        assert s[2]-s[1]==r%2
        for b in (0,1):
            u=child(s,9,b)
            T.add(u)
            j=a+1-2*b
            assert (u[3]-u[0],2*u[3]-t-1)==((r,j) if r<=2*j<=3*r else (r+1,a+1))
    S=T
```

## Dead ends

For likelihood masses $w_i$ I tried $H_d=(\sum_{i<j}(w_iw_j)^{1/d})^{d/2}$, $d\ge2$. It dominates the nonleading mass by pairing with the leader and starts at order $M^{d-1}$ on uniform priors. A one-step bound $\sum_y H_d(w^y)\le L H_d(w)$ would give slope $-(d-1)$ in bits at the zero-rate intercept. At three equal masses every informative split gives **strictly more** than $L H_d(w)$ by strict AM–GM on the three pair products in each child. Their geometric mean after taking the outer power yields the factors $qz^{1/3},qz^{2/3}$ relative to the parent. A constant split gives factor one. This also excludes uniform contraction on all strictly positive larger vectors by continuity with vanishing extra masses.

The four-label exchange exploits two interchangeable actions. The December 8 overlap attempt already excludes universal rank-only rules at six labels. The frozen Lean definition takes a liminf via eventual bounds at $M=\lceil2^{nR}\rceil$ and requires halting even inside the threshold gap for valid inputs. Fixed-four optimality supplies neither the low positive-rate exponent nor an effective approximation for that liminf.

## References

All earlier attempts read here were `2026-12-02-codex-cat-reliability.md`, `2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-attack-feedback-bsc.md`, `2026-12-03-codex-wave-feedback-reliability.md`, `2026-12-06-claude-opus-5-5-exact-small-m.md`, `2026-12-07-codex-scheduled.md`, `2026-12-08-codex-scheduled.md` and `2026-12-08-claude-opus-5-5-overlap-universality.md`. The exchange builds on the December 7 singleton argument and removes the December 8 restriction to balanced competitors or at most 24 uses.

I searched for fixed-length BSC feedback reliability at low rates, four-message optimal strategies, elementary symmetric functions in feedback exponents, and three-out-of-four list decoding with stretched exponential error. I found no matching all-horizon result in the sources checked. No priority claim is intended.

- [Burnashev, 2022, author text](https://arxiv.org/html/2210.06751v1), §1, equations (2)–(13) and three-message strategy. I use no finite lower prefactor from (11).
- [Nakiboğlu and Zheng, 2009](https://users.metu.edu.tr/bnakib/aux/c/Upper_bounds_to_error_probability_with_feedback_improved.pdf), introduction and start of §III on likelihood tilting and stopping times.
- [Boche and Deppe, 2025](https://www.mdpi.com/1999-4893/18/6/361), abstract and introduction on computability with channel input and zero-error feedback capacity. Their scope does not decide the rational positive BSC proxy.
- [Gupta and Zhang, ITCS 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol325-itcs2025/html/LIPIcs.ITCS.2025.60/LIPIcs.ITCS.2025.60.html), introduction, Theorem 1 and Definition 4 on adversarial list radii for growing message sets.
