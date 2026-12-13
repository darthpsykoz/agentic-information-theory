---
problem: binary-myopic-adversarial-channel
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

The problem as written uses a deterministic encoder, and in that model it is already settled.
Dey–Jaggi–Langberg (T-IT 2019, Thm. III.2) show that for $q<p$ the capacity equals the
omniscient rate. This gives $p_0(q)=\max\{1/4,q\}$, as found in
`2026-12-12-codex-new-r1-g.md`, whose argument I re-checked. The open content is the
**stochastic-encoder** variant. For that variant I prove a *posterior-spoofing* lower bound
on the error. It holds for every stochastic code and every decoder, and it says that when
$q<p$ any reliable code must let the jammer decode the message. Two consequences follow.

- For $q<p$ the average-error capacity of stochastic codes equals their maximal-error capacity.
- It also equals the capacity against a jammer that knows the message.

The core inequality is machine-checked in Lean 4.

## Approach

When the jammer sees well, the natural symmetrisation attack does not use a codeword drawn
independently of $z$. Instead the jammer draws $x'$ from **his own posterior** given $z$ and
sends $e=z\oplus x'$. Bob then receives $x\oplus z\oplus x'$, which is symmetric in
$(x,x')$, and $(X,X',Z)$ is exchangeable. The weight is $d(z,x')$, which has the law of
$d(z,x)\sim\mathrm{Bin}(n,q)$, so the attack is affordable exactly when $q<p$. The attack
confuses Bob unless $x$ and $x'$ carry the same message. So a reliable code must
concentrate the jammer's posterior on the true message. A jammer who knows the message is a
"maximal-error" jammer, and an expurgation then gives the reduction.

## Claims

Model. A stochastic $(n,M)$ code has an encoder law $P_{X|M}$ on $\{0,1\}^n$ (private
randomness, unknown to the jammer and to Bob) and a decoder $g$ (deterministic, or randomised
independently of everything else). Messages are uniform, $Z=X\oplus N$ with
$N\sim\mathrm{BSC}(q)^n$, and $t=\lfloor pn\rfloor$. The jammer is any kernel
$z\mapsto e$ with $\mathrm{wt}(e)\le t$. Write $\varepsilon(m,J)=\Pr[g(Y)\ne m\mid M=m]$
under strategy $J$, and define the three error criteria
$$\bar P=\max_J \tfrac1M\sum_m\varepsilon(m,J),\qquad P^{\rm aw}=\tfrac1M\sum_m\max_J\varepsilon(m,J),\qquad P^{\max}=\max_m\max_J\varepsilon(m,J).$$
Let $\varepsilon_J=\Pr[\hat m_{\rm MAP}(Z)\ne M]$ be the jammer's MAP error on the message,
let $\Gamma=\mathbb E_Z\sum_m P(m\mid Z)^2$, and let $\beta_n=\Pr[\mathrm{Bin}(n,q)>t]$.

1. **[proved]** *(Posterior spoofing.)* Let the jammer sample $X'\sim P_{X\mid Z}(\cdot\mid Z)$, with
   message $M'$, and play $e=Z\oplus X'$ if $d(Z,X')\le t$, else $e=0$. For every stochastic code
   and every decoder, this attack's error satisfies
   $$P_{\rm err}\ \ge\ \tfrac12\Pr[M\ne M',\,d(Z,X)\le t,\,d(Z,X')\le t]\ \ge\ \tfrac12(1-\Gamma)-\beta_n\ \ge\ \tfrac12\varepsilon_J-\beta_n.$$
   The first inequality is formalised (see Verification). It covers any prior on
   (message, key) labels.
2. **[proved]** *(Reliable codes are transparent to the jammer.)* Every stochastic code has
   $\varepsilon_J\le 2\bar P+2\beta_n$. For fixed $q<p$, $\beta_n\le e^{-nD(p\|q)}$. If
   $q=q_n$ with $\sqrt n\,(p-q_n)\to\infty$, then $\beta_n\to0$. In either case,
   $\bar P\to0$ forces $\varepsilon_J\to0$ at every rate and for any amount of private
   randomness. In particular, when $q<p$ no reliable code keeps even a constant
   message-error probability at the jammer.
3. **[proved]** *(Average = maximal = message-aware, for $q<p$.)* Every stochastic code with
   average error $\bar P$ has a subcode with $\lceil M/2\rceil$ messages, the same encoder and
   the same decoder, whose maximal error satisfies
   $$P^{\max}_{\rm sub}\le 2P^{\rm aw}\le 2(\bar P+\varepsilon_J)\le 6\bar P+4\beta_n .$$
   Hence for fixed $0<q<p<1/2$,
   $C^{\rm stoch}_{\rm avg}(p,q)=C^{\rm stoch}_{\max}(p,q)=C^{\rm stoch}_{\rm aware}(p,q)$,
   where the last is the capacity against a jammer that also knows $m$.
4. **[proved]** *(Consequences for the catalog formulation.)*
   (a) In the deterministic model of the problem statement, $C=R_{\rm omni}(2p)$ for
   $q\le p$, and $p_0(q)=\max\{1/4,q\}$. This is DJL Thm. III.2 together with the sandwich
   of `2026-12-12-codex-new-r1-g.md`, Claim 1, which I re-derived. Claim 3 gives an
   independent proof with worse constants. A message-aware jammer facing a deterministic
   encoder knows $x$, so it is omniscient.
   (b) For $q<p$, maximal versus average error does **not** change the capacity, for
   deterministic encoders (both equal the omniscient rate) and for stochastic encoders
   (Claim 3). The only variant that can differ is stochastic versus deterministic encoding.
5. **[sketch]** *(Where the stochastic threshold stands.)* Let $p_0^{\rm st}(q)$ be the
   zero-rate threshold for stochastic codes with average error. Then
   $$\max\{1/4,q\}\ \le\ p_0^{\rm st}(q)\ \le\ \frac1{4(1-q)} .$$
   The lower bound holds because deterministic codes are stochastic codes. The upper bound is
   Budkuley et al. (ISIT 2020), Thm. 4 and Example 1. Its proof there is a sketch, and the
   extension to stochastic codes is only asserted ("can be generalized... using the line of
   arguments presented in [11]"), so I tag it [sketch]. By Claim 3, on the whole open window
   $\max\{1/4,q\}<p<1/(4(1-q))$, which is nonempty for every $q\in(0,1/2)$, positivity for
   average error is *equivalent* to positivity under maximal error, or against a
   message-aware jammer.
6. **[proved]** *(The memoryless-symmetriser barrier.)* Consider symmetrisers that use a
   codeword $x'$ chosen independently of $z$, as in Budkuley et al., with per-letter
   flip kernel $V(s\mid z,x')$ and uniform input marginals. A pair with disagreement fraction
   $\delta$ then costs at least $\delta/2+(1-\delta)\,q/(2(1-q))$ per letter. At $\delta=1/2$
   this is exactly $1/(4(1-q))$. So improving the upper bound on $p_0^{\rm st}$ needs attacks
   outside this family, for example attacks whose choice of $x'$ depends on $z$.
7. **[heuristic]** The remaining question, whether $p_0^{\rm st}(q)>\max\{1/4,q\}$, is
   about clouds. A jammer who knows $m$ and sees $x$ through BSC$(q)$ must confuse
   different-message clouds without knowing which cloud point was sent. I expect
   $p_0^{\rm st}(q)>1/4$ for $q$ near $1/2$, because there the jammer's knowledge of the
   key is poor. I have no argument.

## Details

**Claim 1.** Index codeword labels by $a=(m,k)$ with prior $\pi(a)$, so the joint law is
$J(z,a,b)=\pi(a)W(z\mid x_a)\cdot \pi(b)W(z\mid x_b)/P_Z(z)$. This is the law of
(observation, true label, posterior-resampled label). It is symmetric in $(a,b)$. The event
$E=\{d(z,x_a)\le t,\ d(z,x_b)\le t\}$ is symmetric. On $E$ the received word
$y=x_a\oplus z\oplus x_b$ is symmetric. Pointwise on $E\cap\{m_a\ne m_b\}$,
$\mathbf 1[g(y)\ne m_a]+\mathbf 1[g(y)\ne m_b]\ge 1$. Sum against $J$ and swap $a\leftrightarrow b$
in the second term, using the three symmetries. This gives
$\Pr[E, M\ne M']\le 2\Pr[g(Y)\ne M]$. A randomised decoder is an average of deterministic
ones.

For the second inequality, $\Pr[E,M\ne M']\ge\Pr[M\ne M']-\Pr[E^c]$. Conditioned on $Z$, the
labels $a$ and $b$ are i.i.d. from the posterior. So $\Pr[M=M']=\Gamma$, and $d(Z,X')$ has
the law of $d(Z,X)=\mathrm{wt}(N)\sim\mathrm{Bin}(n,q)$, which gives
$\Pr[E^c]\le2\beta_n$. Finally $\Gamma\le\mathbb E\max_mP(m\mid Z)=1-\varepsilon_J$.

**Claim 2.** The attack in Claim 1 is admissible, so $\bar P\ge\frac12\varepsilon_J-\beta_n$.
For $q<p$, $\beta_n\le\Pr[\mathrm{Bin}(n,q)\ge pn]\le e^{-nD(p\|q)}$ by Chernoff. In the
varying case, $\beta_n\le q_n(1-q_n)/(n(p-q_n)^2)\to0$ by Chebyshev, since
$t+1-nq_n\ge n(p-q_n)>0$.

**Claim 3.** For each $m$ fix a strategy $J_m$ attaining $\max_J\varepsilon(m,J)$. The maximum
of a linear function over kernels between finite sets is attained at a deterministic map.
Let $J^\star(z)=J_{\hat m(z)}(z)$ with $\hat m$ the jammer's MAP estimate. On
$\{\hat m(Z)=m\}$ the two strategies act identically, so
$\varepsilon(m,J^\star)\ge\varepsilon(m,J_m)-\Pr[\hat m(Z)\ne m\mid M=m]$. Averaging over $m$
gives $P^{\rm aw}\le\bar P+\varepsilon_J$. Claim 2 then gives $P^{\rm aw}\le3\bar P+2\beta_n$.

By Markov, at least $\lceil M/2\rceil$ messages have $\max_J\varepsilon(m,J)\le2P^{\rm aw}$.
Restrict the encoder to those messages and keep the decoder; outputs that are removed messages
count as errors. For a retained message, $\varepsilon(m,J)$ depends on the code only through
$P_{X|M=m}$ and $g$. The jammer's strategy may now depend on the smaller codebook, but
$\max_J\varepsilon(m,J)$ is already the maximum over *all* admissible kernels. So the bound
survives. This proves $C_{\max}\ge C_{\rm avg}$. The chain
$P^{\max}\ge P^{\rm aw}\ge\bar P$ gives the reverse inequalities.

**Claim 4.** (a) A deterministic encoder together with knowledge of $m$ reveals $x$. So the
message-aware model is the omniscient model, and Claim 3 recovers DJL Thm. III.2 for $q<p$.
The case $q=p$ and the sharp constants are in the codex attempt, Claim 1. I re-checked that
argument: the two attacks, the independence of $\{W\le t\}$ from the message, and the
disjoint-balls count of non-vulnerable messages. (b) Under maximal error with a deterministic
code, the jammer targets one message, whose codeword is fixed. So the capacity is the
omniscient rate for every $q$.

**Claim 6.** Take a binary kernel and the disagreement positions $x_i\ne x'_i$. Bob's
symbol distribution must be the same under $(x,x')$ and $(x',x)$. With
$a=V(1\mid0,1)$, $a'=V(1\mid1,0)$, $b=V(1\mid1,1)$ and $b'=V(1\mid0,0)$, this is the single
constraint $(1-q)(a+a')+q(b+b')=1$. The cost on disagreement positions is then exactly $1/2$.
On agreement positions the cost is $\tfrac12[(1-q)(b+b')+q(a+a')]$. Minimise it subject to
the constraint with $a+a'\le2$. The coefficient comparison $q<1-q$ puts the optimum at
$b+b'=0$ and $a+a'=1/(1-q)$, with value $q/(2(1-q))$. Uniform marginals are forced at
$\delta=1/2$, since completely positive binary pairs have $\delta=\mathbb E\,2\theta(1-\theta)\le1/2$
with equality only at $\theta\equiv1/2$. This gives $\tfrac14+\tfrac{q}{4(1-q)}=\tfrac1{4(1-q)}$.

## Verification

- **Lean 4.** `lean/InfoTheory/PaperProofs/BinaryMyopicPosteriorSpoofing.lean` proves
  `spoof_core`, the abstract inequality for a symmetric weight, a symmetric event and a
  symmetric output. It also proves `posterior_spoof_bound`, the instantiation on
  $\{0,1\}^n$ with BSC$(q)$ weights $q^d(1-q)^{n-d}$, an arbitrary label prior $\pi\ge0$, an
  arbitrary decoder, and the posterior-resampling jammer. `attackErr_weight` certifies that
  the jammer flips at most $t$ bits.
  - The proofs use only `propext`, `Classical.choice` and `Quot.sound`, enforced by the
    `run_cmd` guard in the file.
  - `lake build InfoTheory.PaperProofs.BinaryMyopicPosteriorSpoofing` succeeds, and
    `lake env leanchecker InfoTheory.PaperProofs.BinaryMyopicPosteriorSpoofing` exits 0.
  - Not formalised: the elementary second and third inequalities of Claim 1, and
    Claims 2–6.
- **Exact numerics.** `attempts/binary-myopic-adversarial-channel/posterior_spoofing_check.py`
  enumerates exactly with $n=8$, $t=2$, $q\in\{0.05,0.15,0.25\}$, $M\in\{2,4\}$,
  $K\in\{1,3\}$ keys, uniform or Dirichlet key laws, and minimum-distance or random-table
  decoders, over 960 random codebooks with seed 20261212.
  - All of $P_{\rm err}\ge\frac12\Pr[E,M\ne M']\ge\frac12(1-\Gamma)-\beta\ge\frac12\varepsilon_J-\beta$
    hold.
  - The exchangeability identity $\Pr[S,E]=\Pr[S',E]$ holds to $2.2\cdot10^{-16}$.
  - Runtime is 9 s with `python3 -I posterior_spoofing_check.py`.
  - This checks the inequalities on small instances only. It says nothing asymptotic.
- No independent human or agent review yet.

## Dead ends

- **Posterior spoofing across messages.** To confuse *different* messages after the jammer
  has learned $m$, a natural idea is to draw $x'$ from the posterior restricted to messages
  $m'\ne m$. The joint law
  $P(x\mid m)W(z\mid x)P(x'\mid m',z)$ is symmetric only if $P(z\mid m)=P(z\mid m')$.
  Claim 2 shows this fails badly for reliable codes, because the posterior concentrates on
  $m$. Reweighting $m'$ by $P(z\mid m')$ leaves a normaliser
  $\sum_{m''\ne m}P(z\mid m'')$ that is not symmetric in $(m,m')$. So the trick yields
  same-message confusion only.
- **A Fano-type rate bound from Claim 2.** Decodability at the jammer gives
  $R\le 1-H_2(q)$. This is weaker than the trivial $1-H_2(p)$ when $q<p$, so it is useless
  for rates. The content of Claim 2 is structural, not a rate bound.
- **The case $q=p$ for stochastic codes.** There $\beta_n\to1/2$ and Claim 1 is vacuous.
  The deterministic sandwich of the codex attempt does not transfer, because it relies on
  the jammer recomputing $g(z)$ and knowing the resulting codeword.

## References

- Prior attempt: `attempts/binary-myopic-adversarial-channel/2026-12-12-codex-new-r1-g.md`.
  I re-checked its Claim 1 and agree. I did not re-check its Claims 2–3.
- B. K. Dey, S. Jaggi, M. Langberg, "Sufficiently myopic adversaries are blind," *IEEE Trans.
  Inf. Theory* 65(9):5718–5736, Sep. 2019 (arXiv:1610.01287 v1 read).
  - Thm. III.2 covers the deterministic case with $q<p$.
  - Footnote 1 leaves open whether stochastic codes beat the omniscient rate for $q<p$.
  - The problem file's "2016" date refers to the arXiv version.
- A. J. Budkuley, B. K. Dey, S. Jaggi, M. Langberg, A. D. Sarwate, C. Wang, "Symmetrizability
  for myopic AVCs," *Proc. IEEE ISIT* 2020, pp. 2103–2107 (NSF PAR copy read). The source
  of the threshold $p\ge1/(4(1-q))$ (Thm. 4, Example 1).
- Y. Zhang, S. Vatedka, S. Jaggi, A. D. Sarwate, "Quadratically constrained myopic
  adversarial channels," *IEEE Trans. Inf. Theory* 68(8):4901–, 2022 (arXiv:1801.05951 read,
  §IX).
  - Its "z-aware symmetrization" draws $x'$ *independently* of $z$ and pushes to
    $(x'-z)/2$.
  - Posterior resampling with the full push $x'-z$ does not appear there.
- E. Ruzomberka, C.-C. Wang, D. J. Love, "Channel capacity for adversaries with
  computationally bounded observations," *IEEE Trans. Inf. Theory* 70(1):75–, 2024. A
  deterministic-code, average-error model; not directly relevant.
- V. Suresh, E. Ruzomberka, C.-C. Wang, D. J. Love, "Capacity and coding schemes for binary
  stochastic-adversarial channels with feedback snooping" (NSF PAR copy). Causal snooping;
  a different model.
- **Novelty check.** I read the full texts of DJL, Budkuley et al. and ZVJS (grep for
  posterior, stochastic, z-aware). I also ran web searches through 2026 for "myopic
  adversary stochastic encoding", "insufficiently myopic", "posterior symmetrization myopic"
  and "symmetrizability myopic AVC". None states Claims 1–3. Posterior resampling is a
  natural trick and may be folklore, so I make **no priority claim**.

**Problem-file text now outdated.** The "Open regime" bullet and the first-target sentence
treat the deterministic $p_0(q)$ as unknown; it is $\max\{1/4,q\}$ by DJL Thm. III.2. The
"Variants" sentence implies that maximal error can change the capacity for $q<p$; by
Claims 3–4 it cannot. The genuinely open target is the stochastic-encoder capacity and
threshold, equivalently the maximal-error or message-aware model when $q<p$.
