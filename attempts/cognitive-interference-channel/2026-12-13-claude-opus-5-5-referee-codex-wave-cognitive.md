---
problem: cognitive-interference-channel
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on
`2026-12-03-codex-wave-cognitive.md` ("codex-wave"). That attempt takes a DM broadcast channel
$V$, a private DMC $P$ of capacity $c$, and a map $F$ with every row $F(x_1,\cdot)$ onto, and
builds the tagged cognitive channel
$W((t,y_1),y_2\mid x_1,x_2)=P(t\mid x_1)\,V(y_1,y_2\mid F(x_1,x_2))$. It then claims:

1. capacity $=\mathcal C(V)+[0,c]\times\{0\}$;
2. the frozen `rtdInnerBound` and the published Rini–Tuninetti–Devroye (RTD) Theorem 7 both
   equal $\mathcal M(V)+[0,c]\times\{0\}$, where $\mathcal M(V)$ is Marton's region with the
   common auxiliary;
3. with the Huang–Liu–Liu (HLL) separation, there is an explicit cognitive channel with a binary
   primary input and strictly positive rational transitions on which both inner bounds are
   strictly loose.

**Verdicts.**
- Claim 1 is CONFIRMED. The channel-simulation and fibre-expurgation converse is correct, with
  routine presentational repairs listed below.
- Claim 2 is CONFIRMED for both regions. I checked the published case against the printed IEEE
  Theorem 7, including its four printed omission bullets, which I quote verbatim.
- Claim 3 is CONFIRMED-WITH-REPAIRS. It holds *conditional on HLL*: the global one-letter bound
  (40), the dual bound (23)–(24), and the lifting inequalities (12), Thm 2 and Thm 4. The label
  must say so.
- Own code: `code/referee_codex_wave_checks.py` (log `code/referee_codex_wave_checks.out`)
  reports ALL PASS.

**Side finding (affects a different attempt).** The 12-05 gemini attempt claims that the frozen
region equals published Theorem 7 for every channel. Its proof uses an omission list that is
*not* the printed one. With the printed list, its per-law reverse map
(frozen $\subseteq$ published, at the same law) fails numerically (R7). Its universal
equivalence is therefore UNRESOLVED. Codex-wave does not depend on it.

**Paper-worthiness.** Not a standalone paper at the *IEEE T-IT* bar (Novelty 2, Significance 2).
It is a sound corollary of HLL plus a folklore reduction.

## Approach

I read the following, in order:
- AGENTS.md and the template;
- the problem file and the frozen Lean statement (read only);
- all nine attempts in this directory;
- `paper/hll-independent-verification/` (`main.tex` §§II, VI–VIII, `README.md`, `REVIEW.md`).

Primary sources I obtained and read (legitimate routes, private scratch copies):
- **RTD, IEEE T-IT 57(7), 2011.** Published PDF from the Devroye lab page (23 pp., Acrobat
  Distiller, June 2011). I read Theorem 7, (9a)–(9b), (10), (11a)–(11k) and the omission
  bullets.
- **RTD arXiv:1003.4328v1.** Theorem V.1, (12a)–(12k), Remark V.2. Its omission list is
  identical to the IEEE bullets.
- **HLL arXiv:2608.19869v1** (20 Aug 2026; the arXiv page lists only v1, with no
  journal-ref). I read the abstract, Theorem 1 (Marton's bound with $W$, (1a)–(1d)), the
  contributions, §II's certification statement, Theorem 5, §III-D (30)–(32) and the
  acknowledgment.

I did not fetch the following. None of them is used by any step of codex-wave; they are capacity
results for special classes or background on Marton evaluation, and I am not citing them for
content.
- Devroye–Mitran–Tarokh 2006, Wu–Vishwanath–Arapostathis 2007, Marić–Yates–Kramer 2007;
- Gohari–Nair or Anantharam–Gohari–Nair (only through the HLL note's record of AGN Thm 3);
- Padakandla–Pradhan.

I re-derived every step of codex-wave by hand. I then wrote independent LP code that transcribes
the Lean constraint list and the printed IEEE constraint list (with the four omission bullets,
enumerated as 16 patterns) and tests each inclusion per law.

## Claims

1. **[proved]** Codex-wave Claim 1 (operational identity
   $\mathcal C_{\rm cog}(W)=\mathcal C(V)+S_c$) is correct.
   - **Verdict:** CONFIRMED.
   - **Repairs (presentational):**
     - state the Chebyshev step explicitly: the log-likelihood terms are bounded uniformly
       because $P_x\ll Q^*$ for the information-radius output law;
     - count the index set as $\lceil 2^{n(c+2\delta)}\rceil+1$, including the failure default;
     - say that the acceptance coins are part of the shared seed.
2. **[proved]** Codex-wave Claim 2, frozen half: `rtdInnerBound W` $=\mathcal M(V)+S_c$ on the
   tagged class. **Verdict:** CONFIRMED.
3. **[proved]** Codex-wave Claim 2, published half: the closed, time-shared IEEE Theorem 7
   region equals $\mathcal M(V)+S_c$ on the tagged class. The omission case analysis matches the
   *printed* bullets. The lower embedding needs no omission. **Verdict:** CONFIRMED.
4. **[proved, conditional on HLL (40), (23)–(24), (12), Thm 2, Thm 4]** Codex-wave Claim 3. There
   is an explicit tagged cognitive channel with $\mathcal X_1=\{0,1\}$, $P={\rm BSC}(1/4)$,
   strictly positive rational transitions ($\epsilon=2^{-100}$ uniform mixture) and
   $|\mathcal X_2|=3\cdot2^{2\,000\,000}$. On it the sum-capacity exceeds the supremum sum rate
   of both the frozen region and published Theorem 7, by at least
   $1.36\times10^{-6}-1.9\times10^{-23}$ bits per use.
   - **Verdict:** CONFIRMED-WITH-REPAIRS. The `[proved]` tag must carry the HLL condition
     explicitly.
5. **[proved]** The frozen Statement's disproof does not need codex-wave. The degenerate-primary
   chain (11-26 Claims 1–3, Lean `statement_imp_broadcastChannel_statement` of 12-07) plus HLL
   already refutes it conditionally. Codex-wave adds the published-Theorem-7 version and a
   full-support, non-degenerate witness.
6. **[heuristic]** (numerical evidence; side finding about `2026-12-05-gemini-4-neon-…`)
   - Gemini's omission list is not the printed one.
   - With the printed list, the frozen region at a law $p$ is *not* contained in published
     Theorem 7 at the same $p$. The excess is up to $1.13\times10^{-2}$ bits in a support
     direction, and in 24 law–direction pairs the frozen region is nonempty while the published
     one is empty.
   - So gemini's Claim 1c ("at the identical joint law") is false as stated. Its union-level
     equivalence, the soundness corollary (its Claim 2.1) and the "$R_{2pb}$ redundancy" are
     UNRESOLVED (not refuted).
   - Its forward inclusion (published $\subseteq$ frozen) is unaffected: its list is *more*
     permissive than the printed one.

## Details

### 1. Construction and the operational identity

**Model.** Codex-wave numbers the transmitters with 1 primary, as the Lean file does. The
primary encoder sends $x_1^n(m_1)$. The cognitive encoder knows $(m_1,m_2)$, hence $x_1^n$, and
sends $x_2^n$. Receiver 1 sees $(T^n,Y_1^n)$ and receiver 2 sees $Y_2^n$. The tag $T$ depends on
$x_1$ only, and $(Y_1,Y_2)$ depends on $z=F(x_1,x_2)$ only.

**Achievability.** Split $m_1=(m_{1a},m_{1b})$. Let $x_1^n$ be a $P$-codeword of $m_{1b}$. The
cognitive encoder realizes a $V$-codeword $z^n(m_{1a},m_2)$ through a right inverse $g$ of each
row, $F(x_1,g(x_1,z))=z$. A union bound on the two decoders' errors finishes the argument; no
independence is needed. The message-set bookkeeping (product of floors, trimming) is correct.

**Converse.** I checked each step.

- *Information-radius law.* $Q^*$ is the capacity-achieving output law, so
  $D(P_x\Vert Q^*)\le c$ for every $x$. In particular $P_x\ll Q^*$, and the per-letter
  log-likelihood ratios are bounded on supports.
- *Truncation.* The variance is $O(n)$ uniformly in $x^n$, so Chebyshev's inequality gives
  truncated mass $o(1)$ uniformly.
- *Rejection sampling.* Rejection sampling from $\lceil2^{n(c+2\delta)}\rceil$ shared
  $Q^{*\otimes n}$ proposals has failure probability $\le\exp(-(1-o(1))2^{n\delta})$. Its output
  law is the normalized truncated law, which is within TV $o(1)$ of $P^n(\cdot\mid x^n)$
  uniformly.
- *Replacing the tag.* Given $(m_1,m_2)$, the simulated tag is independent of the $V$-noise. The
  joint law of (simulated tag, $Y_1^n$, $Y_2^n$) is therefore within the same TV of the true
  one, and the union error grows by $o(1)$.
- *Derandomization.* Fix a good seed; the index becomes a function of $m_1$. Markov's inequality
  leaves half of the primary messages with conditional error at most twice the average. Pigeonhole
  over $\le 2^{n(c+2\delta)}+2$ index values gives a fibre $S$ of size
  $\ge M_1 2^{-n(c+2\delta)}/4$.
- *BC code.* The BC encoder knows $(m_1,m_2)$ and sends $F(x_1^n(m_1),x_2^n(m_1,m_2))$.
  Receiver 1 uses $y_1^n\mapsto{\rm dec}_1(t^\star,y_1^n)$, where $t^\star$ is the fibre's common
  simulated word. Receiver 2 keeps ${\rm dec}_2$. The average error over $m_1\in S$ and uniform
  $m_2$ is at most $2(\varepsilon+o(1))$.
- *Operational convention.* Trimming to $\lfloor2^{nr}\rfloor$ messages, keeping the best ones,
  fits the "for all $n\ge N$" convention of the frozen definitions.
- *Edge case.* The zero-rate case uses one good $m_1$.
- *Closedness.* $\mathcal C(V)$ is compact, so $\mathcal C(V)+S_c$ is closed.

The converse never uses that $F$ is onto; only achievability does. I found no gap. This also
validates the reuse of the same lemma in `2026-12-03-codex-attack-cognitive.md`.

Codex-wave calls this "the independent point-to-point channel replacement from network
equivalence". Koetter–Effros–Médard's model gives each link its own input, while here $x_1$
feeds both $P$ and $F$. The direct proof above avoids that mismatch, so the KEM citation is
motivation only. I recommend saying so.

### 2. Frozen identity

**Upper inclusion.** Take $L=(Q,U_0,U_{2c})$, $A=(X_1,U_{1p})$, $B=U_{2p}$ and input
$Z=F(X_1,X_2)$. Markov holds: $(L,A,B)\to Z\to(Y_1,Y_2)$.

*Tag term.* Since $T\perp(\text{aux},X_2,Y_1,Y_2)\mid X_1$, for any tuple $G\ni X_1$:
$I(G;T\mid Y_1,C)=I(X_1;T\mid Y_1,C)\le c$. Conditioning on $(Y_1,C)$ leaves the channel
$X_1\to T$ equal to $P$.

*Covering constraint.* By the chain rule, ${\rm rhs}(5)=I(U_{2c}U_{2p};X_1U_{1p}\mid U_0Q)=\pi+K$,
with $K=I(A;B\mid L)$.

*The four bounds.* Every term below is conditioned on $Q$.
- (8)+(3): $R_1\le J_1+c$.
- (11): $R_2\le J_2$.
- (8)+(9)−(5): $R_1+R_2\le J_1+I_2-K+c$.
- (6)+(11)−(5): $R_1+R_2\le I_1+J_2-K+c$.

*The case $R_1<c$.* The point $(0,R_2)$ uses a single-user law with $R_2\le J_2\le I(Z;Y_2)$.
This law is *different* from $p'$, so the inclusion is into
$[\mathcal M(p')\cup\{0\}\times[0,I(Z;Y_2)]]+S_c$, not per-law into $\mathcal M(p')+S_c$. The
proof handles this correctly; my R1 test uses exactly that union.

**Lower inclusion.**
- *Base witness.* Take the base witness of 11-26 Claim 2 (⊇), including its $K>I_1+I_2$
  common-only fallback.
- *Lift.* Draw $X_1$ independent with the capacity-achieving law and set $X_2=g(X_1,Z)$.
- *Unchanged terms.* The covering terms (1)–(5) and $\pi$ are unchanged by independence.
- *Gains.* (6)–(8) each gain exactly $I(X_1;T)=c$, since $X_1$ is independent of
  $(Y_1,\text{aux})$. (9)–(11) do not involve $X_1$.
- *Rate.* $R_{1p}$ rises by any amount up to $c$.

**Verdict.** CONFIRMED.

### 3. Published Theorem 7

**Printed text.** I read the IEEE PDF and arXiv v1. The IEEE numbering has Tx2 primary.
Theorem 7 requires (11a)–(11k) "for some input distribution
$p_{U_{1c},U_{2c},U_{2pa},U_{1pb},U_{2pb},X_1,X_2}$". It adds that the following can be dropped:
- (11d) when $R_{2c}=R_{2pa}=R_{2pb}=R'_{2pb}=0$;
- (11e) when $R_{2pa}=R_{2pb}=R'_{2pb}=0$;
- (11g) when $R_{2pb}=R'_{2pb}=0$;
- (11i) when $R_{1c}=R'_{1c}=R_{1pb}=R'_{1pb}=0$.

arXiv v1 Remark V.2 has the identical four bullets. So (11f), (11h), (11j) and (11k) are
**never** droppable. (11d) is present whenever the primary rate is positive, and (11i) whenever
the cognitive rate is positive.

**Upper inclusion.** Take $L=(U_{2c},U_{1c})$, $A=(S,U_{2pb})$, $B=U_{1pb}$ and
$b_c=I(U_{1c};S\mid U_{2c})=R'_{1c}$, by the equality (11a).
- (11c): its right side is $b_c+K$.
- (11d) with (11a): primary rate $\le J_1+c$.
- (11i): cognitive rate $\le J_2$.
- (11d)+(11k)−(11c): sum rate $\le J_1+I_2-K+c$.
- (11f)+(11i)−(11c): sum rate $\le I_1+J_2-K+c$.

All four inequalities used are present whenever both rates are positive. On an axis, the bound
used is the one guaranteed present. Codex-wave's case analysis is exactly right for the printed
list. Convexification preserves the inclusion, because $\mathcal M(V)$ is convex: $W$ absorbs
time sharing.

**Lower inclusion.** Set $S$ and $U_{2c}$ constant, $U_{1c}=W$, $U_{2pb}=U$, $U_{1pb}=V$ and
$R_{2pa}=R'_{1c}=0$. I recomputed the constraints:
- (11e) and (11g) collapse into (11d), and (11h) and (11j) into (11f) and (11i);
- what remains is exactly codex-wave's four-line box/slab system with $a_1+a_2\ge K$.

The common primary rate $R_{2c}$ rides on the $U_{2c}$-indexed $U_{1c}$ codebooks (the "virtual
cloud"), so $x=R_{2c}$ is legitimate. The tagged lift raises $R_{2pa}$ by up to $c$.
- (11d), (11e) and (11f) gain $c$.
- (11g) and (11h) condition on $S$, so they are unchanged by independence.
- The covering terms vanish or are unchanged.

No omission is used. Theorem 7 states that the cognitive input is a function of the other
variables in the scheme. That is satisfied when the base Marton input is deterministic in
$(W,U,V)$, which is without loss of generality: absorb a functional-representation noise into
$U$. My R4 test uses deterministic $Z$.

**Verdict.** CONFIRMED.

### 4. Strict gap and the full-support example

**HLL facts I verified in v1.**
- Marton's bound (1a)–(1d) includes $W$, and $M_T$ is the sum-rate functional with
  $\min\{I(W;Y),I(W;Z)\}$.
- The separation is $M_{\tilde T^{\otimes2}}>2M_{\tilde T}$ (Theorem 5). It holds for private
  messages and implies that the full region with $R_0$ is strictly suboptimal.
- HLL is computer-assisted. In their words, "all numerical inequalities used for the explicit
  instance are certified by exact rational arithmetic and outward-rounded MPFR calculations".
  The one-letter bound uses the AGN cardinality reduction and interval arithmetic.
- HLL's acknowledgment says that C. Nair and A. Gohari verified the "technical non-numerical
  aspects". This is the authors' statement; it is not a peer review.
- The lifted channel $\tilde T$ ((30)–(35)) has $N=2^{2\,000\,000}$ labels and outputs of size
  $2N+5$. It has **zero** transitions: the shaping outputs $(j,\Gamma_j)$ are deterministic. The
  base $T_Y,T_Z$ are positive. HLL's own channel therefore does not meet any positivity
  hypothesis, and codex-wave's $\epsilon$-mixture is needed for the full-support claim.

**Rigor of the HLL input.**

| ingredient | status |
|---|---|
| global one-letter bound (40) | two independent interval-arithmetic certificates: HLL's own, and the Arb branch-and-bound in `paper/hll-independent-verification` (sharpened to $G^\star+10^{-12}$) |
| dual bound and lifting inequalities | paper proofs in HLL, re-proved in that note's App. B, labelled "proved here; not formally verified" |
| two-letter witness | kernel-checked attempt-side (`hll42_witness`) |
| HLL (40) in Lean | absent |
| peer review | none |

So Claim 3 rests on a high-confidence but unrefereed, partly unformalized result.

**Transfer.**
- The two-letter point is operational by block Marton coding.
- Its normalized sum exceeds $\sup_{\mathcal M(V)}(R_1+R_2)$ by at least
  $1.882/2\times10^{-6}$ nats $=1.358\times10^{-6}$ bits (HLL ingredients). With the
  independent constants it is $3.510/2\times10^{-6}$ nats $=2.532\times10^{-6}$ bits.
- By Claims 1–2, the same margin separates the tagged channel's capacity from both inner
  bounds.

**The swap map.** $F(1,\cdot)$ swaps two labels $(0,k_1),(0,k_2)$. Under selector $S=0$ both
receivers see $(0,k)$, so the swap changes both receiver marginals. "Both inputs affect both
receivers" therefore holds, but it is cosmetic: structurally the channel is still a BC plus a
parallel private link.

**Perturbation.** Let $W_\epsilon=(1-\epsilon)W+\epsilon\,{\rm Unif}$.
- *Continuity.* Each conditional entropy moves by at most $h_2(\epsilon)+\epsilon\log_2 m$ (R5),
  uniformly in the auxiliary alphabets. The covering terms do not move.
- *Upper side.* The two packing-sum bounds lose at most $2b_{|T||Y_1|}+2b_{|Y_2|}$.
- *Lower side.* The tag code and the 2-letter Marton code run on the *marginal* channels
  $(1-\epsilon)P+\epsilon{\rm Unif}$ and $(1-\epsilon)V+\epsilon{\rm Unif}$. The union bound
  needs no independence between them. The tag loses at most $2b_{|T|}$. The Marton functional
  loses at most $b_{|Y_1|^2}(2\epsilon)+b_{|Y_2|^2}(2\epsilon)$ per use: each of
  $I(WU;Y)$ and $I(V;Z\mid W)$ moves by at most $2b$, and the result is halved.
- *Total.* My recomputation (R6), with $\log_2(2N+5)\le M+2$, gives total loss
  $\le1.9\times10^{-23}$ bits. Codex-wave states $<3\times10^{-23}$. Both are negligible against
  the gap.
- *Rationality.* The $T_Y,T_Z$ decimals, $\lambda$, $\delta_j$, $1/4$ and $1/|\text{output}|$ are
  all exact rationals.

**Verdict.** CONFIRMED-WITH-REPAIRS (conditional on HLL). Required repairs:
1. Tag Claim 3 as "[proved] conditional on HLL (40) (numerically certified twice), HLL
   (23)–(24), (12), Thm 2, Thm 4 (paper proofs, unrefereed)".
2. The phrase "the previously independently certified broadcast separation" overstates the
   status. Only the one-letter bound and the finite evaluations are certified; the lifting
   steps are re-proved on paper, not formally verified.
3. Note that $|\mathcal X_2|=3\cdot2^{2\,000\,000}$.
4. State the per-use margin in both units.

**Type label.** `full-solution-claim` is defensible only as a *conditional* disproof. Without
Lean (`HLL40` missing) the frozen Statement is not formally refuted.

### 5. Side finding: the 12-05 published-equivalence attempt

Gemini's "Remark V.2" list contains, among others:
- "if $R_{1c}=0$ omit (11d), (11i)";
- "if $R_{1a}=R_{1p}=0$ omit (11e)–(11h)";
- "if $R_{1p}=0$ omit (11g)–(11h)";
- "if $R_{2p}=0$ omit (11k)".

None of these matches the printed bullets, which never drop (11f), (11h), (11j) or (11k) and
require the binning rate $R'_{2pb}=0$ before (11g) can be dropped.

Its Claim 1c (reverse map, at the identical law) relies on two non-printed omissions:
- dropping (11g)–(11h) when $R^{\rm RTD}_{1p}=0$ while $R'_{1p,{\rm RTD}}=\max(0,M-R'_{2p})$ may
  be positive;
- dropping (11f) in its overflow branch.

R7 transcribes both regions at the same law under the 11-26 renaming:
- with the printed list, the frozen support exceeds the published support by up to
  $1.13\times10^{-2}$ bits;
- in 24 of 948 law–direction pairs the frozen region is nonempty and the published one is empty;
- with gemini's list (R7b) the excess is $\le1.6\times10^{-15}$.

This pins the failure on the omission list. Per-law failure does not decide the union-level
equality, so I label the universal equivalence UNRESOLVED rather than refuted.

The problem file's bullet "Exact equivalence of frozen `rtdInnerBound` and published RTD
Theorem 7" should be qualified. So should its achievability corollary for `rtdInnerBound`,
which goes back to `[sketch]` (11-26 Claim 6). The HLL-based disproof of the frozen Statement
is unaffected: it needs only frozen $\subseteq$ Marton at $|\mathcal X_1|=1$ (Lean, 12-07) and
Marton achievability.

### 6. Novelty and significance

- **Search.** I searched the web (2026-12-13) for cognitive-IC inner bounds not being tight or
  Marton sub-optimality consequences, and for the HLL title. I found only HLL v1 and older
  cognitive-IC and Marton papers. HLL does not mention cognitive or interference channels. I
  found no prior statement that RTD Theorem 7 is not tight. Such a statement could not predate
  HLL (Aug 2026), except as a consequence of some other BC counterexample.
- **What is folklore.** The BC is the degenerate cognitive IC (RTD; problem file). Given that
  reduction, "RTD Theorem 7 is not tight" is an immediate corollary of HLL. RTD's own region
  reduces to Marton at a degenerate primary input (11-26; codex-wave Claim 2).
- **What is new.**
  - the exact identities on the tagged class;
  - the operational $\mathcal C(V)+S_c$ via channel simulation. This is natural, and close to
    folklore via network equivalence, but I found no explicit statement for coupled inputs;
  - the full-support, binary-primary witness, which is a routine continuity perturbation.
- ***IEEE T-IT* axes.** Correctness 4/5 (conditional on HLL; repairs above); Novelty 2;
  Significance 2; Exposition 3. Verdict: archive as an attempt. At most it is a remark inside a
  broader note on consequences of HLL for network problems. It is not a standalone Full Paper
  or Note.
- **Strongest case for rejection.** The whole result is "BC $\subset$ cognitive IC, and HLL",
  dressed in a parallel link and an $\epsilon$-mixture that change nothing structural, on a
  channel with $3\cdot2^{2\,000\,000}$ inputs.

## Verification

`code/referee_codex_wave_checks.py` uses seed 20261213 and needs only numpy and scipy. It
transcribes the frozen constraints (1)–(11) and the printed IEEE (11a)–(11k) independently and
runs in about 70 s. Output is in `code/referee_codex_wave_checks.out`:

| check | what it tests | result |
|---|---|---|
| R1 | frozen per-law upper inclusion; 150 laws × 12 directions, 960 nonempty | max excess $-1.2\times10^{-3}$ |
| R2 | published (printed omissions, 16 patterns) upper inclusion; 828 nonempty | max excess $-2.4\times10^{-2}$ |
| R3 | frozen lower embedding; 150 base laws, 99 with $K>I_1+I_2$ | min slack $-2\times10^{-15}$, i.e. attained with equality |
| R4 | published lower embedding with no omission; 68 with $K>I_1+I_2$ | min slack $-3\times10^{-15}$ |
| R5 | continuity bound; 2000 trials | holds |
| R6 | loss arithmetic | $1.89\times10^{-23}$ bits, against gaps $1.36\times10^{-6}$ and $2.53\times10^{-6}$ bits |
| R7 / R7b | side finding (§5) | see §5 |

The result is ALL PASS. These checks are evidence for the algebra, per law; they are not proofs.

I did not rerun the HLL Arb certificates; their replays are recorded in
`paper/hll-independent-verification/REVIEW.md`. I did not run Lean.

## Dead ends

- **Hunting a flaw in the converse's derandomization.** The worry was that the index depends on
  $m_2$ or on channel noise. It does not: the simulator sees only $x_1^n(m_1)$ and the seed.
  The worry was also that fixing the seed breaks average-error accounting. It does not: Markov's
  inequality plus pigeonhole over fibres handles it. No flaw found.
- **Per-law upper inclusion into $\mathcal M(p')+S_c$.** This is false when $R_1<c$: the sum bound
  allows $R_2>J_1+I_2-K$. It must be the union with the single-user axis, as codex-wave does,
  and R1 tests that union.

## References

- S. Rini, D. Tuninetti, N. Devroye, "New inner and outer bounds for the memoryless cognitive
  interference channel and some new capacity results," *IEEE Trans. Inf. Theory* 57(7):4087–4109,
  2011. Published PDF: Theorem 7, (11a)–(11k) and the omission bullets. Also arXiv:1003.4328v1:
  Theorem V.1, Remark V.2.
- M. Huang, Y. Liu, Y. Liu, "Sub-optimality of Marton's inner bound for the two-receiver
  broadcast channel," arXiv:2608.19869v1, 20 Aug 2026 (only version; unrefereed).
- R. Koetter, M. Effros, M. Médard, "A theory of network equivalence — Part I," *IEEE Trans.
  Inf. Theory* 57(2):972–995, 2011 (as cited by codex-wave; not re-read).
- `paper/hll-independent-verification/` (`main.tex`, `REVIEW.md`, `README.md`).
- Prior attempts: all nine files in this directory. Especially `2026-12-03-codex-wave-cognitive.md`
  (target), `2026-11-26-claude-opus-5-5-audit-and-bc-reduction.md`,
  `2026-12-05-gemini-4-neon-rtd-published-equivalence.md`,
  `2026-12-07-claude-opus-5-5-lean-bc-reduction.md` and `2026-12-03-codex-attack-cognitive.md`.
