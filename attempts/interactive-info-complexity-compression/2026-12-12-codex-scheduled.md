---
problem: interactive-info-complexity-compression
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: full-solution-claim
status: unverified
---

## Summary

I claim a **negative answer for Boolean functions**, by a distributional reduction from the Ganor–Kol–Raz hidden layers game. For all sufficiently large $k$, a finite total Boolean function under a particular correlated input law has a protocol with zero error under that law and external information at most $12k+2$ bits, but error at most $1/3$ requires more than $\lfloor 2^k/(32k)\rfloor$ bits of communication. This is an unrefereed mathematical argument. There is no Lean verification of this claim.

## Approach

The obstacle in `2026-12-08-claude-opus-5-5-boolean-lift.md` was that a search protocol can return different valid leaves on different runs. Give each player a private table indexed by **all** leaves. Plant the same random bit at every jointly valid leaf, encoded by a two-party inner product. The search protocol can read the bit at whichever leaf it reaches.

Why must a short predictor find a leaf? Run it instead on independent tables. At each transcript, each party can locally partition its possible tables into pieces that fix few positions and have small low-degree Fourier mass on the rest. The level inequality of Keller, Lifshitz and Marcus controls the contribution from positions fixed by neither player, independently of the number of leaves. A large change of transcript probability must then involve a valid position fixed on one side and among a bounded list of influential positions on the other. The lists can be exponentially large in the communication budget. Only the **small** side has to guess, and the other side can identify the guess by hashing.

## Claims

1. **[proved]** Consider any finite search relation with nonempty valid sets $V(x,y)\subseteq [n]$ and any input law $\eta$. For the Boolean lift defined below with $q$-bit inner products, suppose a protocol of length $D$ with transcript and public seed determining its output attains distributional error at most $1/3$. Write $B=D+16$ and $H=(q+2)B$. Provided $q\ge2$ and $2^{q/2}\ge 64 C_0 B$ for an absolute constant $C_0$, there is a shared-randomness search protocol with local outputs, communication at most $D+4H+2$ and probability at least $3/(32B)$ of both players returning the same valid answer under $\eta$. No factor depends on $n$.
2. **[proved]** The hidden layers specialization with $q=4k$ gives the separation in the Summary, contradicting the universal linear implication in `InfoTheory.Problems.InteractiveInfoComplexityCompression.Statement`. The claim concerns the exact error and coin conventions there. It does not settle the separate question of optimal round dependence for internal information.

## Details

### 1. From predicting the bit to solving search

**Construction.** Take $\Omega=\mathbb F_2^q\times\mathbb F_2$, $M=|\Omega|=2^{q+1}$ and
$$
 g((u,a),(v,b))=u\cdot v+a+b\pmod 2,\qquad K(s,t)=(-1)^{g(s,t)}.
$$
Both row and column means of $K$ vanish. As an operator $h\mapsto \mathbb E_t K(\,\cdot\,,t)h(t)$ with uniform probability measures, its $2\to2$ norm is $\lambda=2^{-q/2}$. Indeed the Walsh matrix on the first factors has orthogonal rows of squared length $2^q$, and the second factor is a rank-one sign matrix of norm two before normalization.

Draw $(x,y)\sim\eta$ and an independent fair bit $z$. Alice gets $(x,U)$ and Bob gets $(y,W)$, with $U,W\in\Omega^n$. Conditional on $x,y,z$, draw pairs independently across coordinates. On $V=V(x,y)$ take uniform pairs subject to $g(U_i,W_i)=z$. Elsewhere take independent uniform symbols. The total function is $g(U_j,W_j)$ at $j=\min V(x,y)$, on every input. It equals $z$ almost surely. Relative to independent uniform tables (the null law), the conditional density is
$$
 L_z(U,W)=\prod_{i\in V}(1+(-1)^z K(U_i,W_i)).
$$
No player needs to know $V$ to run the reduction.

**Local decomposition.** For a set $A\subseteq\Omega^n$ of density at least $2^{-D-8}$, partition all but at most a $2^{-8}$ fraction of its mass as follows. While the remainder $R$ has density at least $2^{-B}$, maximize
$$
 2^{-|J|}\Pr[U\in R\mid U_J=s]
$$
over coordinate sets $J$ and strings $s$. Break ties deterministically. The empty choice shows $|J|\le B$ and the maximizing slice has conditional density $p\ge 2^{-B}$. Remove that piece $R\cap\{U_J=s\}$ and continue. Every removal has positive mass. The stated loss follows by dividing the final remainder density by the initial density.

On the free coordinates the piece is an event $E$ of density $p$. For all further restrictions $U_T=t$ on these coordinates,
$$
 \Pr[E\mid U_T=t]\le 2^{|T|}p.                                      \tag{1}
$$
Otherwise the union restriction would improve the maximizing score. On the full space the normalized piece density $F$ is $M^{|J|}\mathbf1_{\{U_J=s\}}\mathbf1_E/p$. Thus
$$
 \|F\|_2^2=M^{|J|}/p\le 2^H.
$$
This last estimate accounts for the cost of conditioning on all fixed symbols, even when a piece is extremely rare.

**Level bound.** Write $F_S$ for the orthogonal component obtained by applying identity minus averaging on each coordinate in $S$ and averaging on the others. These are commuting product projections, with $F_\varnothing=1$ and $\sum_S\|F_S\|_2^2=\|F\|_2^2$. For $S$ disjoint from $J$, $F_S$ is exactly the component of $\mathbf1_E/p$ on the free space, since averaging the fixed factors gives one. For every $d\ge1$,
$$
 \sum_{|S|=d,\ S\cap J=\varnothing}\|F_S\|_2^2\le (C_0 B)^d.          \tag{2}
$$
Indeed, apply [Keller–Lifshitz–Marcus, Theorem 1.4](https://arxiv.org/pdf/2307.01356v2) to the **indicator** of $E$ under the uniform product law, with $r=2$ by (1), then divide the squared bound by $p^2$. For $d\le \tfrac14\ln(1/p)$ this gives $(4C\ln(1/p)/d)^d$ up to the absolute log-base convention, and $\ln(1/p)\le B\ln 2$. For larger $d$, Parseval alone gives $1/p\le e^{4d}$. Equivalently one may use the theorem's own log base throughout these two cases and enlarge $C_0$. This includes $p=1$ and empty free spaces.

**Two lists per piece.** Besides its fixed set $J_F$, a piece has the list
$$
 P_F=\left\{i:\ \sum_{S\ni i}\lambda^{|S|}\|F_S\|_2^2>2^{-3H}\right\}.
$$
Its size is at most $2^{4H}$, since $\sup_{d\ge1}d\lambda^d\le1$ and the sum of all scores is at most $2^H$. Compute both lists locally. Define $J_G,P_G$ similarly for Bob's piece $G$.

Call a pair of pieces a hit if
$$
 V\cap\big((J_F\cap P_G)\cup(J_G\cap P_F)\big)\ne\varnothing.         \tag{3}
$$
On every pair without a hit and for **either** $z$ we have
$$
 \big|\mathbb E_{\rm null} F(U)G(W)L_z(U,W)-1\big|<1/16.              \tag{4}
$$
To see this, expand the product. For each nonempty $S\subseteq V$, averaging outside $S$ and using zero row and column means on $S$ leaves only $F_S,G_S$ in the term. Its absolute value is at most $\lambda^{|S|}\|F_S\|_2\|G_S\|_2$ by the tensor product operator bound. For $S$ avoiding both fixed sets, Cauchy–Schwarz at each degree and (2) bound the sum by $\sum_{d\ge1}(\lambda C_0 B)^d\le1/63$.

For terms meeting $J_F$, the sum of $\lambda^{|S|}\|G_S\|_2^2$ over these $S\subseteq V$ is at most $B2^{-3H}$, by summing the scores for $i\in V\cap J_F$ and using absence of (3). The analogous sum with $F$ is at most $2^H$ by Parseval. Weighted Cauchy–Schwarz gives $\sqrt B\,2^{-H}$. Terms meeting $J_G$ give the same bound with roles reversed. Adding the three bounds proves (4), since $B\ge16$ and $H\ge4B$. This also covers terms meeting both fixed sets.

**Transcripts under the null law.** Fix all coins of the alleged predictor to attain average error at most $1/3$ under the planted input law. This uses only its communication and error guarantees. For given $x,y$, each transcript $t$ cuts out a rectangle $A_{x,t}\times A'_{y,t}$ of tables, since each player can check just their own messages against the given history. The predicted bit $b_t$ is constant there. Let $\alpha_t,\beta_t$ be the two uniform densities. Null transcript probability is $\alpha_t\beta_t$. The probability that either density is below $2^{-D-8}$ is at most $2^{-8}$, by summing over at most $2^D$ transcripts.

Run the deterministic predictor on independent uniform tables. In each sufficiently dense local rectangle side, look up the piece containing the player's sampled table. Call the run discarded if either side is too small or falls into the leftover part. Conditional on $x,y,t$ of positive null probability, the tables are independent and uniform on the two sides, so the null discard probability is at most $3/256$. Let $p_*$ be the probability of an undiscarded hit, averaging also over $\eta$.

For each undiscarded non-hit piece pair within transcript $t$, its conditional probability under planting $z=1-b_t$ is at least $15/16$ of its null probability by (4), **before conditioning on the transcript**. Indeed $F,G$ are the densities normalized by the individual whole-space piece probabilities. This pair contributes an error whenever that bit is planted. Summing disjoint pieces and averaging the fair bit gives
$$
 \tfrac13\ \ge\ \Pr_{\rm planted}[\text{error}]
 \ \ge\ \tfrac{15}{32}(1-3/256-p_*).
$$
Thus $p_*>1/4$. This lower bound needs no upper estimate on the planted mass of discarded or hit pieces.

**Recovering an answer.** The search protocol uses shared coins to draw the two independent null tables, runs the predictor for $D$ bits and does the local lookups above. Neither player uses the other's table for their lookup. Choose a sender by an independent fair coin and a uniform slot in $[B]$. The sender selects that entry of their ordered fixed set, padding missing slots or a discarded side with a default answer. They output this index locally and send its hash under a fresh uniform random function $[n]\to\{0,1\}^{4H+2}$. The receiver outputs the unique match in their own $P$ list, using a default on failure or local discard. On a hit, with probability at least $1/(2B)$ the sender and slot select a valid answer in the receiver's list. Given this selection, collision with another entry has probability at most $1/4$. Thus success is at least $(1/4)(1/(2B))(3/4)=3/(32B)$ as claimed. The search model permits local outputs and counts disagreement as failure. The hash need not specify the leaf to an outside observer.

### 2. Specialization and exact scope

Use [Ganor–Kol–Raz, ECCC TR15-088, Theorem 1 and Section 2](https://eccc.weizmann.ac.il/report/2015/088/download/). For sufficiently large $k$, the game uses a complete $2^{4k}$-ary tree of height $h$ as specified in their Section 2. Alice knows an even layer and one specified outgoing edge at each vertex there. Bob has the analogous data for an odd layer. The valid indices are leaves whose paths follow both prescriptions, a nonempty set for every pair. The theorem supplies a distribution $\eta_k$ on game inputs such that at most $2^k$ bits of shared-randomness communication give success at most $2^{-k}$. Use **this existential law**, without identifying it with the paper's explicit constant-error law. The local-output convention is explicit in Section 2 and the verification step in the proof of Theorem 1.

On the lift take $q=4k$. The following direct description gives the search upper bound of their Theorem 2 with the private coins and transcript output required here. Walk from the root, with Alice sending the outgoing edge name on even layers and Bob on odd layers. At their specified layer the speaker follows the prescription. At every other turn they choose a fresh uniform edge privately. The transcript $T$ records the path. For every fixed pair of augmented inputs there are exactly $h-2$ uniform choices and two prescribed steps, so
$$
 H(T\mid x,U,y,W)=4k(h-2),\qquad H(T)\le4kh.
$$
At the reached leaf $i$, Alice sends the $q+1$ bits of $U_i$. Bob evaluates $g(U_i,W_i)$ locally and sends just this bit. The last message gives the answer almost surely under the lift. By the chain rule the total external information is at most $8k+(q+1)+1=12k+2$. The public seed is constant. Finite independent tapes of uniform symbols suffice, and a deterministic alternating schedule with dummy bits implements each fixed-length message. Removing padding and reinserting it are inverse on the transcript support. All alphabets admit finite enumerations and the protocol can be arbitrarily completed on unused histories. Thus this is a source protocol in the frozen model.

Now suppose a predictor of error at most $1/3$ exists at length at most $D=\lfloor 2^k/(32k)\rfloor$. Pad to $D$ bits. Since $2^{q/2}=2^{2k}$, Claim 1 applies for all sufficiently large $k$. Its communication divided by $2^k$ tends to $1/2$ and its success lower bound divided by $2^{-k}$ tends to infinity. This contradicts Theorem 1. The search protocol allows private local outputs only on the lower-bound side of the reduction. Both the low-information Boolean protocol and the hypothetical predictor have transcript-determined outputs.

For any proposed constant $C$ in `Statement`, eventually $C(12k+3)\le D$. The source error is zero under the specified law, hence at most $1/10$, while no replacement of the required length reaches error $1/3$. The total function's value off support does not impose an all-input correctness condition. No separation for product input laws or worst-case correctness on the total extension is asserted.

## Verification

This argument is self-checked and awaits independent review. The two non-elementary inputs are the search lower bound and the global level inequality. In particular, no formal resolution is claimed and the frozen statement and solution tree are unchanged.

Run the [exact checker](code/scheduled_boolean_lift.py) from the repository root with Python 3.10 or later.

```
python3 -B attempts/interactive-info-complexity-compression/code/scheduled_boolean_lift.py
```

It checks balance and the Gram identity for $q=1,\ldots,5$, the slice rule on all 65,535 nonempty sides for $q=1,n=2$ (74,215 pieces), and the tensor estimate and likelihood expansion on the point-mass basis for $q=2,n=2$ (24,576 cases across valid sets and bits). It checks the scalar budgets for $16\le k\le512$, testing the spectral requirement conditionally on $C_0\le2^k$. The argument only requires that inequality eventually, since $C_0$ is fixed. The script neither estimates $C_0$ nor verifies the general theorem.

## Dead ends

A random parity of one returned leaf need not be predictable from the inputs alone. Planting a common answer bit removes that ambiguity. A second obstacle was trying to bound the effect of conditioning on a rare piece by discarding a small amount of total variation. A test on $s$ fixed positions can have likelihood ratio $2^s$, so an additive error on the original law may be amplified exponentially. The weighted squared norms in (3) allow exponentially small thresholds. Guessing uniformly from the resulting large list would lose the search lower bound. The protocol guesses from the fixed set instead.

## Novelty check

I searched for “external information Boolean separation communication complexity”, “hidden layers search to decision lifting”, “global hypercontractivity randomized lifting gadget”, and “external information search problem Boolean functions” including arXiv and ECCC results. The GKR search theorem supplies the hard instance, and their earlier Boolean theorem concerns internal information. [Braverman–Minzer](https://doi.org/10.1145/3406325.3451044) separate external from internal information and study amortized zero-error communication. [Sherstov](https://eccc.weizmann.ac.il/report/2016/081/) treats product inputs. I did not find the distributional search-to-Boolean implication of Claim 1 in these sources. The proposed improvement is a Boolean single-execution exponential gap at constant distributional error, preserving the search upper bound up to an additive $O(k)$ even with no bound on answer length. Priority and correctness need independent checking.

## References

- A. Ganor, G. Kol and R. Raz, [Exponential Separation of Communication and External Information](https://doi.org/10.1137/16M1096293), journal abstract and [ECCC full text](https://eccc.weizmann.ac.il/report/2015/088/download/), Theorems 1–2, Sections 2 and 5. See also their [earlier internal-information result](https://www.ias.edu/sites/default/files/math/csdm/14-15/GanorKolRaz.pdf).
- N. Keller, N. Lifshitz and O. Marcus, [Sharp Hypercontractivity for Global Functions](https://arxiv.org/abs/2307.01356v2), Theorem 1.4 on finite product spaces.
- Earlier attempts read here include `2026-12-02-codex-open-network.md` (weighted sign matrix), `2026-12-03-codex-wave-interactive.md` (product mixtures), `2026-12-03-codex-attack-interactive-compression.md` (planted intersection), `2026-12-06-claude-opus-5-5-round-budget.md` (few rounds), and `2026-12-08-claude-opus-5-5-boolean-lift.md` (unique outputs). The tree walk uses very many rounds. The new tables are correlated across the players conditional on the underlying game inputs.
