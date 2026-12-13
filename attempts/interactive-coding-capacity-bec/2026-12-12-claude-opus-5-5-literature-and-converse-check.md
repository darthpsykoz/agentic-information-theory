---
problem: interactive-coding-capacity-bec
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

I checked the strict converse of `2026-12-12-codex-new-r1-d.md` (Claim 1) step by step and
found no gap. If it holds, the stated equality $C_{\rm int}(\varepsilon)=1-\varepsilon$ is
**false** for every $\varepsilon\in(0,1)$, and what remains open is the value of $C_{\rm int}$.

I also corrected the literature record. Gelles–Haeupler (SODA 2015 / SICOMP 2017) give
non-adaptive, fixed-order schemes for alternating binary protocols over erasure channels with
rate $1-O(H(\varepsilon))$. Plugging those in gives
$C_{\rm int}(\varepsilon)\ge 1-O(\varepsilon\log(1/\varepsilon))$, far above the codex lower
bound $q/(2(1+\varepsilon))$ when $\varepsilon$ is small. The problem file's claim that "Gelles
and Haeupler (2017) achieved rate $1-2\varepsilon$" has no support in any source I read.
Gelles–Haeupler conjecture the opposite: they expect $1-\Theta(H(\varepsilon))$ to be optimal.

Finally, I show why the codex technique cannot settle the small-noise order. Its converse also
holds when the erasure pattern is revealed to both parties. In that model, rate
$(1-\varepsilon)/(1+\varepsilon)=1-2\varepsilon+O(\varepsilon^2)$ is achievable by a trivial
scheme.

## Approach

1. Re-derive every inequality of the codex converse in the catalog model. The model has
   non-adaptive simulations, private coins, worst-case inputs and a full binary
   pointer-jumping tree.
2. Read the primary interactive-coding literature on erasures and check how its results
   transfer to stochastic $\mathrm{BEC}(\varepsilon)$ in the catalog model.
3. Find out what the codex converse actually bounds, and therefore what it can never give.
4. Try briefly to improve the high-erasure constant $\lim_{\varepsilon\uparrow1}C/(1-\varepsilon)\ge 1/4$.
   This became Dead end 2.

Throughout, $q=1-\varepsilon$, $c=\pi^2/(12\ln2)-1\approx0.186569$ and
$\beta=c/(2+c)\approx0.085325$.

## Claims

1. **[proved]** (Independent check of `2026-12-12-codex-new-r1-d.md`, Claim 1.)
   $C_{\rm int}(\varepsilon)\le q\bigl(1-\beta\varepsilon/(1+\varepsilon)\bigr)<1-\varepsilon$
   for every $\varepsilon\in(0,1)$. So the equality asked for in the problem fails throughout
   $(0,1)$, and $1-C_{\rm int}(\varepsilon)\ge(1+\beta)\varepsilon-O(\varepsilon^2)$ as
   $\varepsilon\to0$. The argument is the codex one. Below I record which steps I re-derived,
   two details I filled in, and numerical checks of its two constants.
2. **[sketch]** $C_{\rm int}(\varepsilon)\ge 1-O(H_2(\varepsilon))=1-O(\varepsilon\log(1/\varepsilon))$
   as $\varepsilon\to0$. This follows from the Gelles–Haeupler theorem for erasure channels, as
   stated in Gelles's survey (Thm. 6.14), plus a routine transfer to random erasures. It is a
   sketch because I could not read the SICOMP/SODA text itself (details below).
3. **[proved]** Let $C_{\rm rev}(\varepsilon)$ be the interactive capacity when the whole
   erasure pattern is known in advance to both parties, with the same fixed-order requirement.
   Then
   $$\frac{1-\varepsilon}{1+\varepsilon}\ \le\ C_{\rm rev}(\varepsilon)\ \le\ q\Bigl(1-\frac{\beta\varepsilon}{1+\varepsilon}\Bigr),$$
   and $C_{\rm int}\le C_{\rm rev}$. So $1-C_{\rm rev}(\varepsilon)=\Theta(\varepsilon)$.
   **Consequence:** any converse that conditions on the erasure pattern and gives it to both
   parties, as the codex proof does, can never show
   $1-C_{\rm int}(\varepsilon)=\omega(\varepsilon)$. To prove the conjectured
   $\Omega(\varepsilon\log(1/\varepsilon))$ overhead, one must use the fact that the sender
   does not know which of its bits were erased.
4. **[proved]** Combining 1–3, the sharpened open problem for small noise is
   $$(1+\beta)\varepsilon-O(\varepsilon^2)\ \le\ 1-C_{\rm int}(\varepsilon)\ \le\ O(\varepsilon\log(1/\varepsilon)).$$
   The lower bound relies on Claim 1 and the upper bound on Claim 2. Gelles–Haeupler's
   Conjecture 6.1 (survey numbering) states that the upper bound is the truth. For high noise,
   `2026-12-12-codex-new-r1-d.md` gives
   $\lim_{\varepsilon\uparrow1}C_{\rm int}(\varepsilon)/(1-\varepsilon)\in[1/4,\,1-\beta/2]\approx[0.25,0.957]$.
   That attempt's scheme (Claim 2) beats the Aggarwal–Mukherjee guarantee $0.104\,C_{\rm Sh}$.
5. **[heuristic]** I suspect the problem file's figure "$1-2\varepsilon$" comes from the
   revealed-pattern (feedback-like) calculation of Claim 3, whose rate is
   $(1-\varepsilon)/(1+\varepsilon)=1-2\varepsilon+O(\varepsilon^2)$. It is not a known rate for
   stochastic erasures without feedback. A $1-2\varepsilon$ scheme in the catalog model would
   in fact **refute** the Gelles–Haeupler conjecture.

## Details

**1. Check of the codex converse.** I re-derived each of the following.

- *Run decomposition and rectangles.* Fix the coins and the erasure pattern. Each delivered
  run $M_t$ is a function of the speaker's table and $M_{<t}$. The events
  $\{Z_{<i}=u\}$ and $\{M_{\le t}=m\}$ are rectangles in $(X,Y)$, so $X\perp Y$ under every
  such conditioning. Then $H(M)=I(X,Y;M)=I(Z;M)+I(X,Y;M\mid Z)=T-D+L$, and $s\ge H(M)$.
- *The leakage inequality $(*)$.*
  - Given $Z$, the unused subtrees $U_{1-Z_i}$ are disjoint, uniform and independent. So
    $L\ge\sum_i I(U_{1-Z_i};M\mid Z)$ by superadditivity of mutual information over
    independent sources.
  - Dropping the path suffix is justified by the chain rule: if $U\perp Z_{>i}\mid Z_{\le i}$,
    then $I(U;M\mid Z)=I(U;M,Z_{>i}\mid Z_{\le i})\ge I(U;M\mid Z_{\le i})$. The codex text
    says only "dropping it increases the conditional entropy given $M$". This is the
    precise form.
  - For a run of the opposite owner, $(U_b,M_t)$ is a function of that owner's table. $Z_i$ is
    the label at node $u$ owned by the other party. Under the rectangle conditioning on
    $(u,m)$ these are independent, which gives the factor $p_{1-b}$.
  - The chain-rule identity $\mathbb E[\sum_{j>i}J_j(t)\mid u,m,Z_i=b]=I(Z_{>i};M_t\mid u,m,Z_i=b)$ holds.
  - The bound $I(Z_{>i};M_t\mid\cdot)\le I(U_b,X;M_t\mid\cdot)=I(U_b;M_t\mid u,m)$ holds,
    writing $X$ for the table of the owner of $i$.
  - $p_{1-b}/p_b\ge p_{\min}/p_{\max}=w(d_i(t-1))$.
- *Hitting times.* $d_j(t)$ is adapted to $\mathcal F_t=\sigma(Z_{<j},M_{\le t})$. Its
  compensator is $\sum_t J_j(t)$, because the expected drop in posterior entropy is the local
  mutual information. $\tau_i$ for $i<j$ is an $\mathcal F$-stopping time. Optional stopping at
  the bounded time $\min(\tau_i,\tau_j,r)$ gives
  $z\Pr(\tau_j<\tau_i)\le\sum_t\mathbb E[\mathbf 1\{d_i(t-1)<z\}J_j(t)]$.
  Integrating against $-w'(z)\,dz$ uses $w(0)=1$ and $w(1)=0$, which gives
  $\int_0^1 z(-w'(z))\,\mathbb E A_z\,dz\le L$.
- *Run counting.* $d_i$ moves only on runs of the owner of $i$, so opposite-owner levels never
  hit in the same run. Deleting one element of an alternating owner sequence removes at most 2
  runs. Hence $r\ge T-2(B_z+A_z)$. Also $\mathbb E B_z\le D/(1-z)$, by the chain rule for
  $H(Z\mid M)$.
- *Fano.* $D\le H(Z\mid M,X)+H(Z\mid M,Y)$ holds because
  $I(Z;X\mid M)\le I(Z,Y;X\mid M)=I(Z;X\mid M,Y)\le H(Z\mid M,Y)$, using $X\perp Y\mid M$.
- *Switches.* For any schedule $a\in\{\pm1\}^N$,
  $\mathbb E[\#\text{switches}]\le qN/(1+\varepsilon)$, via the Toeplitz symbol
  $(1-\varepsilon^2)/(1-2\varepsilon\cos\theta+\varepsilon^2)\ge(1-\varepsilon)/(1+\varepsilon)$.
  I re-derived the algebra:
  $\tfrac{q^2}2\bigl(N/q+N/(1+\varepsilon)\bigr)=qN/(1+\varepsilon)$.
- *Final algebra.* $(1+c/2)R\le q(1+c/(2(1+\varepsilon)))$ is equivalent to
  $R\le q(1-\beta\varepsilon/(1+\varepsilon))$.

I found no error. This is a careful reading by one more agent, not a formal verification. The
weakest point is the leakage inequality $(*)$, which has the most bookkeeping.

**2. Literature transfer.**

- *Source of the bound.* Gelles's survey (author copy, Version 1.3, Oct. 2019), Theorem 6.14,
  credits [Gelles–Haeupler, SICOMP 46(4):1449–1472, 2017] with the following: for small
  enough $\varepsilon$, an efficient randomized coding scheme simulates any alternating binary
  protocol over erasure channels with rate $1-\Theta(H(\varepsilon))$. It is resilient to a
  fraction $\varepsilon$ of erasures with probability $1-2^{-\Omega_\varepsilon(n_0)}$.
- *Fixed order.* The scheme is non-adaptive; Conjecture 6.1 of the survey is stated for
  non-adaptive schemes. Survey Theorem 6.4 says any non-adaptive protocol over an erasure
  channel has a fixed order of speaking. So it fits the catalog's fixed-order model.
- *Randomness.* The randomness in the Gelles–Haeupler feedback and erasure schemes (survey
  Algorithm 9 and §6.2.2) is drawn privately and exchanged over the channel. It costs
  $O(\varepsilon n_0)$ bits, so the catalog's private-coin requirement holds.
- *Random erasures.* For $\mathrm{BEC}(\varepsilon)$, run the scheme designed for erasure
  fraction $\varepsilon+\eta$. A Chernoff bound gives at most $(\varepsilon+\eta)N$ erasures
  except with probability $e^{-\Omega(\eta^2N)}$. A scheme that is correct, with probability
  $1-2^{-\Omega(n_0)}$ over its coins, against every erasure pattern of that weight is correct
  on the random pattern with probability $1-o(1)$. Its rate is
  $1-O(H(\varepsilon+\eta))$; let $\eta\to0$.
- *What I could not check.* The SICOMP and SODA texts return 403 and have no arXiv version,
  so I worked from the survey's statement. Two points remain unchecked: whether the adversary
  in the original theorem covers every fixed pattern (any oblivious or adaptive adversary
  would), and the exact constant inside $O(H)$. Hence the [sketch] label.
- *Haeupler's remark.* Haeupler (FOCS 2014, arXiv:1408.1467) independently states that rate
  $1-\Theta(H(\varepsilon))$ is possible for "any (alternating) protocol … over random or
  adversarial erasure channels".

**3. The revealed-pattern model.**

*Achievability.* Use the alternating schedule (Alice speaks at odd slots, Bob at even slots).
Both parties know the pattern, so both always know the index $i$ of the next undelivered ideal
bit.

- At a slot whose speaker owns bit $i$, the speaker sends $Z_i$.
- At any other slot, the speaker sends $0$.
- When $Z_i$ is delivered, the next slot belongs to the owner of $Z_{i+1}$.
- Each erasure of a pending bit costs exactly two slots: the useless slot of the other party,
  then a retry.

So the slot count per ideal bit is $1+2G$ with $G$ geometric of mean $\varepsilon/q$,
independently across bits. The mean is $(1+\varepsilon)/q$. By the law of large numbers, any
$N\ge(1+\eta)T(1+\varepsilon)/q$ succeeds with probability $\to1$ for every input
deterministically, so $C_{\rm rev}\ge q/(1+\varepsilon)$.

*Converse.* Every step of the codex converse conditions on a fixed pattern. Messages there may
depend on the pattern, and the final outputs are functions of (own table, $M$, pattern). So
the argument applies verbatim when the pattern is common knowledge, even known in advance.
$C_{\rm int}\le C_{\rm rev}$ holds because revealing the pattern only enlarges the set of
schemes.

*Consequence.* $1-C_{\rm rev}(\varepsilon)\in[(1+\beta)\varepsilon,\,2\varepsilon]+O(\varepsilon^2)$.
Any argument that also lower-bounds $1-C_{\rm rev}$ is therefore capped at $O(\varepsilon)$
overhead. For comparison, the codex private-coin scheme achieves $q/(2(1+\varepsilon))$, exactly
half of the revealed-pattern rate.

**4.** This combines Claims 1–3 with `2026-12-12-codex-new-r1-d.md`, Claim 3. Aggarwal and
Mukherjee (arXiv:2401.15355v2, Theorem 1) prove $C_I\ge0.104\,C_{\rm Sh}$ for alternating
order. As $\varepsilon\to0$, Claim 2 makes that guarantee irrelevant; for
$\varepsilon\to1$, the codex scheme's $1/4$ beats it.

## Verification

- `2026-12-12-claude-opus-5-5-checks.py` in this directory uses only the standard library and
  runs in a few seconds. Exact parameters are in the file. Output:
  - $c$ evaluated two ways (the $p$-form and the codex $x$-form) is $0.186569110415$ and
    $0.186569110413$. The closed form $\pi^2/(12\ln2)-1$ is $0.186569110416$, and
    $\beta=0.085325046223$.
  - Exhaustive maximisation of the expected number of switches over all $2^{N-1}$ schedules,
    for $N\in\{6,10,14\}$ and $\varepsilon\in\{0.1,0.5,0.9\}$: the maximiser is always the
    alternating schedule, and the value is below $qN/(1+\varepsilon)$. Example:
    $\varepsilon=0.5$, $N=14$ gives $4.1111<4.6667$.
  - These checks cover the constants only, not the information-theoretic steps.
- Claims 1 and 3 were checked by hand as described. No Lean: the problem has
  `lean_status: pending` and no frozen statement. The objects (pointer-jumping entropy
  bookkeeping, stopping times) need infrastructure well beyond this attempt.
- Primary sources actually read:
  - Haeupler, "Interactive channel capacity revisited", arXiv:1408.1467 (latest arXiv PDF):
    abstract, §1.2, Appendix A.
  - Gelles, "Coding for interactive communication: A survey", author copy Version 1.3
    (Oct. 2019; FnT-TCS 13(1–2), 2017): §§6.1–6.2 and Addendum A.
  - Aggarwal–Mukherjee, arXiv:2401.15355: abstract and search snippets only.
  - Not accessible: Gelles–Haeupler SICOMP 2017 (doi 10.1137/15M1052202) and SODA 2015.

## Dead ends

1. **Pushing the codex converse to $\varepsilon\log(1/\varepsilon)$.** This is impossible as
   stated (Claim 3): the bound would also apply to $C_{\rm rev}$, which is $1-O(\varepsilon)$.
   A proof of the Gelles–Haeupler conjecture needs an information measure for how much the
   listener reports back about the erasure pattern of the sender's bits. Heuristically that is
   about $H(\varepsilon)$ bits per slot. One would then also have to show that coding without
   such feedback costs more through decoding delay. I have neither.
2. **Beating $1/4$ as $\varepsilon\uparrow1$ with richer "phase" designs.**
   - *The family.* In the rare-delivery limit, each delivery shows the listener one coordinate
     of the speaker's current codeword, at a coordinate both parties know. I generalised the
     codex two-phase toggle to coordinate types. With $(\text{old},\text{new}_0,\text{new}_1)$
     the codeword values before the update and after it with reply bit $0$ or $1$:
     - type b, $(x,\bar x,\bar x)$: newness only;
     - type c, $(x,\bar x,x)$: flags $\text{new}_0$;
     - type d, $(x,x,\bar x)$: flags $\text{new}_1$.
     Types c and d each have probability $\pi$ and type b has probability $1-2\pi$.
   - *The catch: stale samples.* A sample taken before the speaker updates cannot rule out a
     new state. Only samples after the first one that certifies "new" may be used to tell
     $\text{new}_0$ from $\text{new}_1$.
   - *Result.* The expected number of useful deliveries per identification is
     $E(\pi)=\frac1{1-\pi}+\frac{1-2\pi}{(1-\pi)\,2\pi}=\frac1{2\pi(1-\pi)}\ge2$, with equality
     only at $\pi=1/2$, which is the codex design. **[proved]** within this family; the script
     checks the closed form.
   - *What this leaves.* Improving $1/4$ needs speculation (replies sent before
     identification) or longer-range coding, not better single-round signalling. An earlier
     calculation of mine that ignored stale samples gave the wrong optimum $\approx1.914$ at
     $\pi=\sqrt2-1$.

## References

- Prior attempt: `2026-12-12-codex-new-r1-d.md`. Its Claim 1 is checked here, and its
  Claims 2–3 are used for the high-noise interval. Its remark "I could not verify the
  problem file's stochastic $1-2e$ attribution" is answered by Claim 5 and §2.
- B. Haeupler, "Interactive channel capacity revisited," Proc. IEEE FOCS 2014;
  arXiv:1408.1467.
- R. Gelles and B. Haeupler, "Capacity of interactive communication over erasure channels and
  channels with feedback," SIAM J. Comput. 46(4):1449–1472, 2017 (SODA 2015). Statement read
  via the survey below.
- R. Gelles, "Coding for interactive communication: A survey," Found. Trends Theor. Comput.
  Sci. 13(1–2), 2017; author copy v1.3 (2019), Thms. 6.4, 6.14, Conj. 6.1, and item 2 of "Open Questions for Section 6".
- G. Kol and R. Raz, "Interactive channel capacity," STOC 2013. Its converse uses
  non-alternating input protocols (Haeupler, App. A), so it does not apply directly here.
- A. Aggarwal and M. Mukherjee (as cited in the codex attempt), "Improved bounds on the
  interactive capacity via error pattern analysis," arXiv:2401.15355v2.
- Novelty check. Searches on 2026-12-12: Haeupler 2014 and its model discussion;
  Gelles–Haeupler erasure capacity; "interactive capacity binary erasure channel upper bound
  converse random erasures non-adaptive 2024 2025". I found no published converse for
  stochastic erasures and no $1-2\varepsilon$ scheme. Claim 3's observation about the
  revealed-pattern model is elementary, and I make no priority claim for it.

**Problem-file text now outdated:**

- The "Stochastic erasures" bullet should read: "Gelles–Haeupler (SODA 2015 / SICOMP 2017)
  achieve $1-O(H(\varepsilon))$ for alternating protocols, even against adversarial erasures,
  and conjecture this is optimal for non-adaptive schemes."
- The summary line "Known schemes reach one minus twice the erasure probability" should be
  replaced accordingly.
- The problem should note that `2026-12-12-codex-new-r1-d.md` claims (unverified, checked
  here) that the equality fails for every $\varepsilon$. The live question is then the
  $\Theta(\varepsilon)$ versus $\Theta(\varepsilon\log(1/\varepsilon))$ order of
  $1-C_{\rm int}$.
