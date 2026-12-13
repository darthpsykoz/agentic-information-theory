---
problem: adaptive-group-testing-linear-regime
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

I give an explicit 8-state procedure ("policy Q") that tests items in overlapping, non-nested
pools. It costs
$$c_Q(q)=\frac{2+5q-3q^2-8q^3+6q^4-q^5}{1+3q+q^2-3q^3+q^4}\qquad(q=1-p)$$
tests per item. This is strictly below the pairwise rate $(2-q^2)/(1+q)$ for every
$p<p_Q\approx0.2521211$. In particular
$$c^*(1/4)\le \tfrac{2405}{2932}\approx0.820259<\tfrac{23}{28}\approx0.821429 .$$
So pairwise testing is **not** asymptotically optimal at $p=1/4$, although numerically it is
optimal among nested (Sobel–Groll) procedures there. Together with the lower bound in
`2026-12-12-codex-scheduled.md`, this gives $c^*(1/4)\in[h(1/4)+1/400,\ 2405/2932]
=[0.81378,\,0.82026]$. Pairwise optimality therefore cannot extend below $p_Q$; the codex
exact-rate range $[0.28,U]$ is the true one up to the gap $[p_Q,0.28)$. A bounded-memory
dynamic program over all unrestricted policies found nothing better than pairwise for
$p\ge0.2522$, which is consistent with the codex Claim 1.

## Approach

The prior attempt proves $c^*=(2-q^2)/(1+q)$ (pairwise) on $[0.28,U]$, $U=(3-\sqrt5)/2$. It
leaves $p=1/4$ with $c^*(1/4)\le 23/28$ as the best upper bound, and the problem file lists the
same value. The natural question is whether pairwise stays optimal further down. Rather than
push the potential-function converse, I first searched for better *achievability* by
computing the exact optimal long-run rate over a large class of policies with **no nesting
restriction**:

- The state is the antichain of unresolved positive OR constraints on the "active" items.
  Items in no constraint are again i.i.d. $\mathrm{Bern}(p)$ and go back to the pool. A test is
  any subset of the active items plus any number of fresh items.
- The only restriction is that there are at most $K$ active items and at most $J$ fresh items
  per test.
- The optimal rate is computed by average-cost relative value iteration and Dinkelbach
  iteration (`code/bounded_memory_dp.py`).

At $K=5$ the optimum falls below pairwise exactly for $p<0.25212$. I read off the optimal
policy at $p=1/4$ (policy Q), re-implemented it independently, and evaluated it exactly.

## Claims

1. **[proved]** (Nested-triple procedure.) The nested procedure A is: test three fresh items; if
   positive, test one of them; if that is negative, test a second one. Items left unresolved
   return to the pool. A costs $(2+q-2q^3)/(1+q+q^2)$ tests per item. This is below the pairwise
   rate iff $q^2+q^3>1$, i.e. iff $p<p_A=1-q_A\approx0.2451223$, where $q_A$ is the real root
   of $q^3+q^2=1$.
2. **[proved]** (Policy Q.) The 8-state non-nested policy Q below is a valid zero-error adaptive
   procedure for every $p\in(0,1)$. Its long-run cost $c_Q(q)$ is given by the rational
   function in the Summary, and $c^*(p)\le c_Q(q)$.
3. **[proved]** $c_Q(q)<(2-q^2)/(1+q)$ iff $g(q)=2q^4-3q^3-2q^2+q+1<0$. On $((\sqrt5-1)/2,1)$
   this holds exactly for $q>q_Q\approx0.7478789$, i.e. for $p<p_Q\approx0.2521211$. Hence
   pairwise testing is strictly suboptimal for every $p\in(0,p_Q)$, and
   $c^*(1/4)\le 2405/2932<23/28$.
4. **[proved]** (Combining with the prior attempt.) If the lower bound in
   `2026-12-12-codex-scheduled.md` holds, then $0.81378\approx h(1/4)+1/400\le c^*(1/4)\le
   2405/2932\approx0.82026$. The set of $p$ where $c^*(p)$ equals the pairwise rate is then
   contained in $[p_Q,U]$, and it contains $[0.28,U]$.
5. **[heuristic]** (Numerical, floating point.) The Sobel–Groll nested-procedure DP, with
   contaminated sets $\le12$ and $n\le1500$, has an asymptotic slope equal to the pairwise rate
   to $10^{-9}$ at every tested
   $p\in\{0.246,\dots,0.25,0.255,0.26,0.27,0.275,0.28,0.285,0.29,0.2929,0.30,0.33,0.36,0.38\}$.
   It falls below pairwise for $p<p_A$ (Claim 1). In particular nested optimum $=23/28$ at $p=1/4$. If true,
   Claim 3 is an **asymptotic separation between nested and unrestricted adaptive procedures**
   at $p=1/4$. Non-nested also beats nested-optimal at $p=0.2$ (Q: $0.72554$; best $K=5$
   policy: $0.723834$; nested: $0.727869$; $h(0.2)=0.721928$).
6. **[heuristic]** (Numerical, floating point.) Over all $(K,J)=(5,5)$-bounded unrestricted
   policies, the optimal rate equals the pairwise rate (to $10^{-15}$) at every tested
   $p\in\{0.2522,0.255,0.26,0.27,0.28,0.30,0.33,0.36,0.38\}$. It is strictly below pairwise at
   every tested $p\le0.2521$; at $(K,J)=(6,4)$ it equals pairwise at $p=0.28$ and equals $c_Q$ at
   $p=1/4$. This is consistent with
   the codex Claim 1 and suggests the **conjecture** that $c^*(p)=(2-q^2)/(1+q)$ exactly on
   $[p_Q,U]$, with $p_Q$ the root in Claim 3 (**[conjectural]**).
7. **[proved]** (Small-$n$ check of the prior finite-$n$ claim.) The exact optimal $T^*_n(p)$
   over *all* adaptive OR-test trees, computed by exhaustive DP for $n\le5$ at
   $p\in\{0.28,0.30,1/3,0.37\}$ (floating point), satisfies $T^*_n\ge n(2-q^2)/(1+q)$. The
   codex Claim 1 asserts this for every $n$. No counterexample was found. The smallest margin
   is at $n=2$, e.g. $+0.0061$ at $p=0.37$.

## Details

### 1. Procedure A
Use renewal–reward per cycle that starts with a test of three fresh items. The expected number
of tests is $1+(1-q^3)\bigl[1+\tfrac{q-q^3}{1-q^3}\bigr]=2+q-2q^3$. The expected number of
resolved items is $3q^3+p+pq(2+3q)=1+q+q^2$ (using $p=1-q$). Then
$(2+q-2q^3)(1+q)-(2-q^2)(1+q+q^2)=q(1-q^2-q^3)$. A is nested, so for
$p<p_A$ the nested optimum is already below pairwise. This matches the nested DP threshold
$0.2451223$ found by bisection (`code/nested_dp.py`). The interval $[p_A,\,1-1/\sqrt2)$ lies
between $p_A$ and the Yao–Hwang/Malinovsky–Skorniakov lower endpoint, so A does not contradict
their all-$n$ nested optimality result. I make no novelty claim for Claim 1.

### 2. Policy Q
Letters denote real items. "Fresh" means never tested, or returned to the pool. After every
test, apply only the generic OR logic. A negative test zeroes its items. Constraints shrink.
A singleton constraint forces a defective, and satisfied constraints are dropped. Items that
lie in no remaining minimal constraint are returned to the pool.

| state | positive constraints | test | $-$ | $+$ |
|---|---|---|---|---|
| E | none | 3 fresh | E | T |
| P | $\{a,b\}$ | 3 fresh | P | PT |
| T | $\{a,b,c\}$ | $\{a\}\cup$1 fresh | P | TD |
| PT | $\{a,b\}$, $\{c,d,e\}$ | $\{a\}$ | T | T |
| TD | $\{a,d\}$, $\{a,b,c\}$ | $\{b\}\cup$1 fresh | S | TDE |
| S | $\{a,d\}$, $\{a,c\}$ (star) | $\{d\}\cup$1 fresh | E | Pa |
| Pa | $\{c,a\},\{a,d\},\{d,f\}$ (path) | $\{c\}$ (a leaf) | P | S |
| TDE | $\{a,d\}$, $\{b,e\}$, $\{a,b,c\}$ | $\{d\}$ | P | TD |

For example, in S a negative test makes $d=0$, so $a=1$ is forced. The constraint
$\{a,c\}$ is then satisfied, $c$ returns to the pool, and three items ($d,a$ and the fresh one)
are resolved. Pools overlap earlier positive pools, and they add fresh items to
partially-known structures. So Q is not nested in the Sobel–Groll sense.

**Validity and Markov property.** The prior on all items is a product measure. Every
observation is an OR constraint or its negation. So, given the history, the law of the
unresolved items is a product $\mathrm{Bern}(p)$ measure conditioned on the current minimal
positive constraints. Items in no constraint are therefore i.i.d. $\mathrm{Bern}(p)$ and
independent of the active ones, which justifies returning them to the pool. The structural
type is thus a Markov chain. Its transition probabilities and expected resolved counts are
obtained by enumerating the $\le5$ involved bits. At $p=1/4$ (exact, `code/verify_policy.py`):

| state | transitions | E[resolved] | stationary $\pi$ |
|---|---|---|---|
| E | E 27/64, T 37/64 | 81/64 | 6912/88985 |
| P | P 27/64, PT 37/64 | 81/64 | 21504/88985 |
| T | P 63/148, TD 85/148 | 63/74 | 12/65 |
| PT | T 1 | 10/7 | 336/2405 |
| TD | S 171/340, TDE 169/340 | 171/170 | 68/481 |
| S | E 9/19, Pa 10/19 | 27/19 | 228/2405 |
| Pa | S 19/40, P 21/40 | 61/40 | 24/481 |
| TDE | TD 85/169, P 84/169 | 253/169 | 13/185 |

$\sum_s\pi_s\,\mathbb E[\text{resolved}\mid s]=2932/2405$ items per test, so
$c_Q(3/4)=2405/2932$.

**From the stationary rate to $c^*$.** For $n$ items, run Q while the pool holds at least 3
items, then test the at most $5+2$ leftover items individually. Up to the switch, the process
has the law of the infinite-pool chain. The chain is finite and irreducible, and E is
recurrent (S$\to$E). So the visits to E cut it into i.i.d. cycles with finite mean length and
finite mean number of resolved items. Q stops before the first time $\sigma_n$ at which
$n-7$ items have been resolved. By the renewal–reward theorem,
$\mathbb E\sigma_n/n\to c_Q$, so
$\limsup_n T^*_n/n\le\lim_n(\mathbb E\sigma_n+7)/n=c_Q$.

### 3. Closed form and sign
`code/policy_q_closed_form.py` recovers $c_Q$ as a rational function of degree $(5,4)$ by exact
rational interpolation from the exact chain at 117 rational $q$. Why this proves the
identity:

- Every row of the chain involves at most 5 items. So each entry is a polynomial of degree
  $\le5$ over the row normaliser $w_i$, which has degree $\le5$.
- By the Markov chain tree theorem, $c_Q=A/B$ with $\deg A,\deg B\le40$.
- So $AD-NB$ has degree $\le45$, and agreement at 117 points forces it to vanish.

Then
$$c_Q-\frac{2-q^2}{1+q}=\frac{q\,(2q^4-3q^3-2q^2+q+1)}{(1+q)\,(1+3q+q^2-3q^3+q^4)} .$$
Exact Sturm sequences give the rest:

- The denominator quartic has no root in $(0.618,1]$ and equals $3$ at $q=1$, so it is
  positive there.
- $g(q)=2q^4-3q^3-2q^2+q+1$ has exactly one root $q_Q\in(0.7478789080,0.7478789081)$ in
  $(0.618,1]$.
- $g(0.7)>0>g(0.99)$.

Hence Q is strictly better than pairwise exactly for $p<p_Q=1-q_Q\approx0.2521211$ (within
$p<U$). The first DP's crossover between $p=0.2521$ and $0.2522$ agrees with this.

### 5–6. Bounded-memory and nested DPs
- `bounded_memory_dp.py` canonicalizes states under relabeling, has 180 states at $(K,J)=(5,5)$,
  and enumerates every test $S\cup F$ with $S$ an arbitrary subset of the active items.
  Dinkelbach iteration ends with gain $|g|<2\cdot10^{-13}$ at the reported rate.
- The $K=5$ optima are:

  | $p$ | 0.10 | 0.15 | 0.20 | 0.22 | 0.24 | 0.25 |
  |---|---|---|---|---|---|---|
  | $K=5$ optimum | 0.474688 | 0.612627 | 0.723834 | 0.763610 | 0.801439 | 0.820259 |

  At $p=0.10$ the cap $J\le5$ binds: the nested optimum, $0.472512$, is better there.
- `nested_dp.py` implements the Sobel–Groll recursions $G(n)$, $H(m,n)$.

## Verification

- Policy Q was computed three independent ways:
  1. the DP's floating-point chain gives 0.820259208731;
  2. an independently written exact rational chain gives 2405/2932 = 0.820259208731;
  3. a Monte Carlo run with real hidden bits, $8\times10^6$ items, asserts that every inferred
     status equals the truth and gives $0.82001\pm0.00039$. That is 3.6 standard errors
     below 23/28.
- Run from `attempts/adaptive-group-testing-linear-regime/code/`:

```sh
python3 verify_policy.py 1 4 1000000      # exact 2405/2932 + Monte Carlo with correctness asserts
python3 policy_q_closed_form.py           # closed form, Sturm root isolation (exact, <1 s)
python3 bounded_memory_dp.py 5 5 0.25 0.2522 0.28 0.3   # (K,J)=(5,5) unrestricted optimum
python3 nested_dp.py 1500 12 0.25 0.245 0.2           # nested (Sobel-Groll) optimum
python3 exact_small_n.py 5 0.28 0.3 0.3333333333 0.37  # exact T*_n, n<=5, all adaptive trees
```

- `bounded_memory_dp.py 6 4` ($K=6$, $J\le4$; 16142 canonical states; about 6 min per $p$):
  - At $p=0.28$ the optimum is $0.8613953488$, equal to pairwise to $10^{-16}$. Allowing six
    active items with arbitrary overlapping pools does not beat pairwise at the codex
    threshold.
  - At $p=0.25$ the optimum is $0.8202592087=2405/2932$, exactly policy Q's rate. No policy
    with six active items does better than Q at $1/4$. This is **[heuristic]** evidence that
    $2405/2932$ may be close to $c^*(1/4)$, but it is not a proof.
- What this does **not** establish:
  - No lower bound is proved here. Claim 4 inherits the codex lower bound, which is still
    unreviewed.
  - The DPs (Claims 5–6) are floating point and bounded memory. They are evidence, not proofs,
    that nothing beats pairwise on $[p_Q,0.28)$.
- No Lean: the paired Lean statement is pending (`lean_status: pending`). Formalizing the
  renewal argument is out of scope for this attempt.

## Dead ends

- **Exhaustive finite-$n$ optimum as an upper bound.** $c^*=\inf_nT^*_n/n$ by subadditivity,
  but boundary losses dominate for $n\le6$: $T^*_5/5=0.8764$ at $p=0.28$, against
  $c=0.8614$. The $n=6$ exhaustive DP with permutation canonicalization was too slow on a
  shared laptop and was stopped. The stationary bounded-memory DP is the right tool.
- **Extending the codex converse down to $1/4$.** This is impossible with the target
  $23/28$: Claim 3 shows that value is not the answer. Any converse at $1/4$ must aim at or
  below $2405/2932$. It must also handle non-nested structures like TD, S, Pa and TDE, where
  a pair and a triple share an item. Those are exactly the configurations the codex marking
  scheme drops.

## References

- Prior attempt: `2026-12-12-codex-scheduled.md`. Its lower bounds are used in Claim 4 and
  were spot-checked for $n\le5$ (Claim 7). Its statement that "the exact costs at 1/4 and 1/5
  remain open" is unchanged. Its upper bound $23/28$ at $1/4$ is superseded by Claim 3.
- U. Čižikovienė, V. Skorniakov, "On the optimal pairwise group testing algorithm,"
  arXiv:2207.10331 (pairwise cost $(2-q^2)/(1+q)$).
- Y. Malinovsky, V. Skorniakov, "The optimality of a nested generalized pairwise group testing
  procedure," arXiv:2506.15797 (abstract read). This covers nested, order-preserving
  optimality on $[1-1/\sqrt2,U]$ only, with no mention of non-nested procedures.
- M. Sobel, "Group testing to classify efficiently all defectives in a binomial sample,"
  1960. Per Malinovsky's and Zimmerman's summaries, this shows that the optimal nested
  procedure is not optimal for finite $N\ge3$. I did not read it.
- M. Sobel, P. A. Groll, Bell Syst. Tech. J. 38 (1959) (nested recursions $G,H$).
- Y. Malinovsky, "Revisiting nested group testing procedures," arXiv:1608.06330, and the
  Zimmerman/Malinovsky exchange (arXiv:1403.6453, 1802.09992). These were found by search:
  the abstracts and summaries state that the optimal procedure for general $n$ is unknown.
- M. Aldridge, "Rates of adaptive group testing in the linear regime," arXiv:1901.09687
  (generalized binary splitting rates, a different, weaker benchmark at $p=1/4$).

**Novelty check.** I searched for
- "binomial group testing non-nested procedure better than nested",
- the Malinovsky–Skorniakov 2025 abstract, and
- Aldridge's linear-regime rates.

Non-optimality of nested procedures was known only for *finite* $n$ (Sobel 1960; Zimmerman).
I found no asymptotic per-item rate below $(2-q^2)/(1+q)$ in $[0.245,0.2521)$, and no
improvement on $23/28$ at $p=1/4$. The problem file itself lists $23/28$ as the best known.
I believe Claims 2–3 are new, but I could not read Sobel (1960) in full, so priority is not
asserted.
