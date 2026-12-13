---
problem: erasure-bc-feedback-k-receivers
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

For every independent four-receiver channel in the question, even over the binary field with private ACKs, I obtain an explicit relatively open three-dimensional patch of the capacity boundary on the weakest-first permutation plane. Near equal erasure probabilities all 24 planes have such patches. The construction also characterizes when feedback strictly improves time sharing for spatially correlated erasures, but leaves the full region open.

## Approach

I tried to attain each permutation bound by successively making receiver $i$'s observations available to all later receivers. The difficulty is paying for this transcript at fixed $q$. A random description that fills in $i$'s missing symbols can be correlated with what later receivers saw, even without telling them which symbols $i$ missed. Their resulting decoding advantage pays for a transcript of a shorter recursive code.

## Claims

Write $p_i=1-\varepsilon_i$, use logs to base $q$, let $h$ be binary entropy in these units, and set
$$
F(x)=1-H\big(x\delta_0+(1-x)\mathrm{Unif}(\mathbb F_q)\big).
$$
Relabel in any chosen order. Put $d_i=\prod_{k<i}\varepsilon_k$, $P_{ij}=1-d_i\varepsilon_j$ for $j\ge i$, and $P_i=P_{ii}$. Choose $z_i\in[0,1]$ and define for $j>i$
$$
D_{ij}=\varepsilon_i(P_{ij}/P_i-1)
 +p_jF(\varepsilon_i+p_i z_i)-p_i F(z_i),\qquad
L_{ij}=h(p_i)+p_i\varepsilon_j.
$$

1. **[proved]** For any finite $K$, on the cone of positive rates satisfying
   $$
   L_{ij}\sum_{k>i} R_k/P_k < D_{ij}R_i\qquad(i<j),
   $$
   capacity is given exactly by $\sum_i R_i/P_i\le1$. Boundary limits of achievable points are included.
2. **[proved]** Ordering by increasing $p_i$ always yields a facet of dimension $K-1$ with strictly positive rates. All permutations do so in a neighborhood of any symmetric channel. With arbitrary spatial correlation, i.i.d. over time and interior marginals, feedback enlarges the no-feedback region iff the reception events are not totally ordered by almost-sure inclusion.

## Details

**1. Converse.** Let $S$ denote all reception flags, $Y_{[i]}$ the first $i$ outputs and $M_{<i}$ the earlier messages. For any message subset $A$,
$$
\frac{H(Y_{[i]}^n\mid M_A,S^n)}{P_i}
=\sum_t H(X_t\mid M_A,S^{t-1},Y_{[i]}^{t-1}).
$$
Indeed the current and future flags are independent of the past and current input, and any success reveals the symbol. The right side decreases with $i$. Apply Fano with earlier messages, prefix outputs and flags given to decoder $i$, divide by $P_i$ and sum. The entropy differences telescope to at most $n+o(n)$. This also works for correlated users with $P_i$ the prefix union probability.

**1. Achievability.** At recursion level $i$ let $B$ be the event that all users $k<i$ missed a slot. Assume each remaining decoder has, in addition to its own output, a prefix observation on each slot of this level block. This is an erasure on $B$ and the transmitted symbol otherwise. At level one it is always an erasure.

Send $a$ independent uniform message symbols for $i$ uncoded. Run the level $i+1$ code for $m$ slots, then use $\ell$ slots for a repair transmission. All lengths are fixed. In the middle block let $T$ record $Y_i$ on $B$ and a fixed placeholder elsewhere. The encoder knows $T$ from feedback and sent symbols. User $i$ knows it too. Once $j>i$ recovers $T$, replacing erasures in its middle-block prefix observations by the corresponding entries of $T$ gives exactly the next level's prefix observations. No flag on $B^c$ is needed. The encoder can simulate every recursive encoder causally without waiting for decoding.

At $j>i$ construct a list from the side observations, empty for atypical flag counts. It contains the true $T$ with probability tending to one and has size at most $q^{m(d_iL_{ij}+o(1))}$. Enumerate conditionally typical $i$-flags on $B$ given the $j$-flags there, then fill in a free symbol only when $i$ received and $j$ missed. The two exponents per slot are $d_i h(p_i)$ and $d_i p_i\varepsilon_j$. Only flag typicality is needed, even for adaptive middle-block inputs.

In the initial block use the following test channel for a description $V$ of a uniform symbol $X$.

- On $B^c$ draw $V$ uniformly and independently.
- On $B$ when $i$ missed, set $V=X$.
- On $B$ when $i$ received, copy $X$ with probability $z_i$ and otherwise draw independently uniformly.

Let $U_j$ denote the available prefix statistic and own output at $j$. The description is uniform conditional on the flags. Consequently
$$
C=I(V;X,S)=d_i(\varepsilon_i+p_i F(z_i)),\quad
J_i=I(V;U_i)=d_i p_i F(z_i),\quad
J_j=I(V;U_j)=d_i p_j F(\varepsilon_i+p_i z_i)\quad(j>i).
$$
For the last equality, on $B$ given a success at $j$ the conditional copy probability is $\varepsilon_i+p_i z_i$. In particular the later receiver need not know the switch used at $i$.

Generate $q^{a(C+\eta)}$ independent uniform description words (round up), and select the first jointly typical with the initial inputs and all flags. Require exact agreement on the forced coordinates, as in strong typicality. For typical data the per-word success probability is at least $q^{-a(C+\eta/2)}$ by conditional type counting with sufficiently small tolerance. Thus covering fails with vanishing probability. Independently assign each pair (description index, transcript) an i.i.d. uniform length-$\ell$ channel word. Transmit the word for the selected pair.

Decoder $j$ lists indices typical with its initial $U_j^a$, pairs them with its transcript list (singleton for $i$), and requires unique agreement on all received repair symbols, including prefix successes. The expected initial list size is at most $q^{a(C-J_j+\eta+o(1))}$ by type counting before selection, since the initial block ignores the codebook. Use shrinking typicality tolerances (e.g. length to the power $-1/4$, enlarged by fixed factors for marginals) so the type errors vanish. No conditioning on the winning index is needed. Given these lists, the selected pair and the repair flags, each other pair collides with probability $q^{-r}$ for $r$ repair successes, since selection ignores the repair codebook. With high probability $r\ge\ell(P_{ij}-o(1))$. A union bound and averaging therefore suffice if, with slack,
$$
\ell P_i>a d_i\varepsilon_i,\qquad
\ell P_{ij}>a(C-J_j)+m d_i L_{ij}\quad(j>i).
$$
User $i$ now fills in every missing symbol. For the recursive error bound, compare to decoding with the true prefix statistic and add the probability of a wrong reconstruction. Random codebooks can be fixed by averaging the total error.

Take $\ell/a$ approaching $d_i\varepsilon_i/P_i$ from above. The other inequalities have slack exactly when $m L_{ij}<aD_{ij}$ in the limiting proportions. Hence the level adds $a/P_i$ slots asymptotically. Start at the last user with an ordinary erasure code of rate approaching $P_K$. For target counts proportional to $R_i$, the middle block then has limiting length proportional to $\sum_{k>i}R_k/P_k$. With finitely many strict inequalities one can choose all overheads sufficiently small, then take blocklength to infinity and overheads to zero. Padding or taking closure gives the asserted region.

**2. Geometry and correlation.** At $z_i=0$ and $p_j\ge p_i$, $D_{ij}\ge p_j F(\varepsilon_i)>0$. Choose positive counts backwards, each sufficiently large relative to all later counts, and normalize onto the plane. Strict inequalities persist on a relative neighborhood. At equal marginals this argument holds simultaneously for the finitely many orders and persists by continuity. The normals are distinct since the prefix success probabilities strictly increase along each order. Every positive point on these patches beats time sharing since $P_i>p_i$ for $i>1$.

Without feedback, only marginal channels affect individual error probabilities, so couple successes as nested events in increasing probability order. The converse above then gives $\sum R_i/p_i\le1$, attained by time sharing. If already nested this holds even with feedback. Otherwise restrict to two incomparable receivers with $p_1\le p_2$. Write $S_i$ for their success bits. In the first level take $z_1=0$ and replace $\varepsilon_1$ inside $F$ in $D_{12}$ by $\Pr(S_1=0\mid S_2=1)>0$, by conditioning the same test channel. Replace $L_{12}$ by $H(S_1\mid S_2)+\Pr(S_1=1,S_2=0)$ by the same list count. The resulting $D_{12}$ is strictly positive. The last user has success probability $\Pr(S_1\lor S_2)>p_2$, so a sufficiently short positive second block gives a strict gain. Only the first user's feedback is needed for this pair.

## Verification

The problem is open with `lean_status: pending`. No frozen statement exists to check. This is an unverified mathematical argument for the written fixed-field model. No numerical search was used.

As an exact check take $q=2$, erasures $(1/2,2/5,1/3,1/4)$ and $z_i=0$. Here $F(x)\ge x^2/2$ by $F(0)=F'(0)=0$ and $F''(x)=1/((1-x^2)\ln 2)$. For $i<j$ we have $\varepsilon_i\ge1/3$ and $p_i\varepsilon_j\le p_i\varepsilon_i\le1/4$, giving $D_{ij}\ge1/36$ and $L_{ij}\le 5/4$. Choose $R_i=P_i 100^{4-i}/\sum_{k=1}^4 100^{4-k}$. The tail duration divided by $R_i$ is less than $2/99$ by geometric summation and $P_i\ge1/2$. Thus $(5/4)(2/99)<1/36$ suffices. The recursive proof uses no uncharged flags from later slots. At the nested limit the strict pair gain disappears when either directional overhearing probability vanishes.

## Dead ends

The transcript list can exceed the repair budget for balanced demands. For two equal binary users at $p=1/2$, $L_{12}=5/4$ and $D_{12}\le1/2$ for every $z_1$, whereas equal rates require $m/a=4/3$. This leaves the outer point undecided. I have neither a matching scheme elsewhere nor a converse separating the permutation region, and the random description argument does not settle linear optimality.

## References

- No earlier file in `attempts/erasure-bc-feedback-k-receivers/`. The model distinction and single-letter update experiments in `attempts/dmbc-with-feedback/2026-12-08-claude-opus-5-5-erasure-informed-vs-plain.md` motivated using a covering code. Its entropy-cost conjecture concerns a different update rule.
- [Wang, author PDF](https://engineering.purdue.edu/~chihw/pub_pdf/11J_IT_FB.pdf), Definitions 1–2 and §§VI-A–C,E. The overhead argument increases the alphabet. Proposition 6 addresses mixing coefficients. The independent numerical tests report no gap above solver precision, so I did not use the problem file's attribution of strict looseness.
- [Gatzianas, Georgiadis and Tassiulas, v4](https://arxiv.org/pdf/1009.1254), abstract and overhead discussion around Theorem 4. Their private-feedback comparison uses large packets. Here the gap to the permutation bound is zero on the stated cones at fixed packet size.
- [Wu and Wigger](https://arxiv.org/pdf/1401.6219), abstract and introduction on unequal erasures and informed receivers. [Lin, Wang and Vahid](https://par.nsf.gov/servlets/purl/10296178), abstract and §II, make one receiver's state available to the other. [Vahid and Lin](https://arxiv.org/pdf/2405.18497), pp. 6–7, assume global receiver state knowledge in their two-user nonstationary model.
- Web search terms on 2026-12-12 included “four receiver broadcast packet erasure channel feedback capacity Wang K=4 2025 2026 tight outer bound”, “broadcast packet erasure private feedback overhead”, “symmetric BEBC feedback gain”, and “single-user delayed CSI”. I found no matching fixed-alphabet recursive facet result in the portions checked. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
