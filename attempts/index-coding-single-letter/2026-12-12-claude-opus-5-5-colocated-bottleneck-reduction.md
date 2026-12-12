---
problem: index-coding-single-letter
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

This attempt does three things.

- **Correction.** In `2026-12-06-gemini-4-neon-entropic-equivalence-and-exact-undecidability.md`,
  Claim 4 uses the step (e) ⇒ (a): computability of $C_{\rm asymp}$ on co-located-source
  networks implies the frozen `Statement`. The network $\mathcal N_G$ used for that step does
  not satisfy $C_{\rm asymp}(\mathcal N_G)=1/\beta(G)$. Already for $G=K_2$ we get
  $C_{\rm asymp}(\mathcal N_G)\ge 3/2$, while $1/\beta(K_2)=1$.
- **Repair with an explicit gap.** I give a different co-located-source unit-edge network
  $\mathcal N_{G,p,q}$ in the frozen `MultiSourceDAG` model of `network-coding-capacity-decidability`.
  It satisfies
  $$\min\Bigl(q,\tfrac p{\beta(G)}\Bigr)\;\le\;C_{\rm asymp}(\mathcal N_{G,p,q})\;\le\;\min\Bigl(q,\tfrac{p+nq}{\beta(G)+n}\Bigr).$$
  So $C_{\rm asymp}=q$ iff $\beta(G)\le p/q$, and the deficit is at least $(q\beta-p)/(2n)$
  otherwise. The proof is elementary: a pigeonhole and AM–GM count on confusion graphs. It
  uses no Chan–Grant theory and no $\overline{\Gamma^*}$.
  - Consequence: the network-coding `Statement`, even restricted to co-located unit-edge DAGs,
    implies the index-coding `Statement`.
  - This restores the (e) ⇒ (a) step with a correct proof.
- **Lean certificates.** I prove in Lean, for the exact Core definition of $\beta$:
  - the MAIS lower bound;
  - $\beta=n$ for acyclic graphs;
  - $\beta(\vec C_{m+2})=m+1$ for directed cycles.

  These are the first machine-checked values beyond the perfect-graph regressions $1$ and $n$.

The frozen `Statement` remains open.

## Approach

**Direct attempt.** The prior files settle where the open question sits:
- 12-06 Claim 4: the `Statement` is equivalent to uniform Hausdorff computability of
  $\overline{\Gamma^*_n}$, i.e. to $\mathsf{SIIP}\in\Sigma^0_1$;
- 12-08: the exact rate $\beta=K$ admits no algebraic characterization;
- 12-06 Dead end 1 and 12-08 Dead end 1: the polarity obstruction to a disproof.

I did not find a new mechanism that would supply a computable gap in either direction (Dead
ends 1–2). I therefore audited the reduction chain that the problem file now cites as
"unconditional". Its one elementary-looking step, (e) ⇒ (a), is wrong as written. Repairing it
gives a clean, self-contained index-coding-to-network reduction with an explicit gap.

## Claims

Notation:
- $G=([n],E)$ is loopless, and $A_i$ is the side-information set of receiver $i$.
- $\Gamma_{[M]}(G)$ is the confusion graph on $[M]^n$: $x\sim x'$ iff for some $i$,
  $x_{A_i}=x'_{A_i}$ and $x_i\ne x'_i$. We write $\Gamma_t=\Gamma_{[2^t]}$.
- $C_{\rm asymp}$ is the vanishing-error symmetric capacity of the frozen `MultiSourceDAG`
  model (`lean/InfoTheory/Problems/NetworkCodingCapacityDecidability.lean`):
  - unit edges, each carrying one symbol of $[2^t]$ per block;
  - messages in $[M]$ with $M=\max(1,\lfloor 2^{tR}\rfloor)$;
  - block error at most $\varepsilon$, averaged over all $M^K$ message tuples, for all large $t$.

1. **[proved]** *(The 12-06 step (e) ⇒ (a) fails.)* Let $\mathcal N_G$ be the network from the
   proof of 12-06 Claim 4, "(b) ⇒ (e) ⇒ (a)":
   - all sources sit at $s_0$;
   - there is a unit edge $s_0\to b_0$ and unit edges $b_0\to t_i$;
   - each arc $(i,j)$ gets a path $s_0\to r_{ij}\to t_i$.

   For $G=K_2$, every rate $R<3/2$ is achievable with zero error for all large $t$, so
   $C_{\rm asymp}(\mathcal N_{K_2})\ge 3/2$. But $1/\beta(K_2)=1$. The asserted converse
   "$R\le 1/\beta(G)$" is therefore false: the relay path can carry an arbitrary function of
   all messages, not the side-information message $X_j$.
2. **[proved]** *(Bottleneck network.)* Let $p,q\ge1$ be integers. The network
   $\mathcal N_{G,p,q}$, defined below, is a unit-edge DAG with all $n$ sources at one vertex
   and with non-local demands. It satisfies
   $$\min\Bigl(q,\frac p{\beta(G)}\Bigr)\le C_{\rm asymp}(\mathcal N_{G,p,q})\le
     \min\Bigl(q,\frac{p+nq}{\beta(G)+n}\Bigr).$$
   In particular:
   - $C_{\rm asymp}(\mathcal N_{G,p,q})=q$ iff $\beta(G)\le p/q$;
   - if $\beta(G)>p/q$, then $q-C_{\rm asymp}\ge (q\beta(G)-p)/(\beta(G)+n)\ge (q\beta(G)-p)/(2n)$.

   The same bounds hold for the zero-error capacity. The lower bound is attained by
   zero-error codes, and the upper bound holds for any $\varepsilon$-error codes with
   $\varepsilon\to0$.
3. **[proved, from Claim 2]** *(Transfer of computability.)* Assume the frozen
   `NetworkCodingCapacityDecidability.Statement`, even with its guarantee only for co-located
   unit-edge DAGs. Then `IndexCodingSingleLetter.Statement` holds. Precisely, the index query
   $(G,p,q,\mathrm{prec})$ with $p\ge1$ is answered by the network query
   $$\bigl(\mathcal N_{G,p,q},\ q(4n\,\mathrm{prec}-1),\ 4n\,\mathrm{prec},\ 4n\,\mathrm{prec}\bigr).$$
   For $p=0$, output `false`; this is correct because $\beta\ge1$.
   This gives a correct proof of 12-06's (e) ⇒ (a), so the conclusion of 12-06 Claim 4 for item
   (e) stands, with this proof replacing the flawed one. Its other direction, (b) ⇒ (e), is
   still taken from the cited, unrefereed network-coding attempts.
4. **[proved, Lean]** For the Core quantity `indexCodingBroadcastRate`:
   - (a) if $G[S]$ is acyclic, then $|S|\le\beta(G)$ (the MAIS bound);
   - (b) if $G$ is acyclic, then $\beta(G)=n$;
   - (c) the directed cycle $i\to i+1 \pmod{m+2}$ has $\beta=m+1$.

   These are in `lean/InfoTheory/PaperProofs/IndexCodingMAIS.lean`.

## Details

### Claim 1

Put $X_j=(L_j,H_j)$ by writing $x_j=H_j2^t+L_j$ with $L_j<2^t$ and
$H_j<Q:=\lceil M/2^t\rceil$. The code is:
- $s_0\to r_{12}$ carries $L_1$, and $s_0\to r_{21}$ carries $L_2$; this is legal because $s_0$
  holds every source;
- $s_0\to b_0$ carries $H_1Q+H_2<Q^2$;
- the relays and $b_0$ forward their inputs;
- $t_1$ reads $H_1=\lfloor\cdot/Q\rfloor$ and $L_1$ from its relay, and $t_2$ does the same
  symmetrically.

This is valid whenever $Q^2\le 2^t$. Since $Q\le 2^{t(R-1)}+1$ and $R<3/2$, this holds for
all large $t$. So every $R<3/2$ is achievable with zero error, and
$C_{\rm asymp}(\mathcal N_{K_2})\ge3/2>1=1/\beta(K_2)$.

The 12-06 converse applies Claim 1 "to the normalized entropy vector of
$(X,Y_{s_0\to b_0})$" and ignores what the relay edges carry. The same smuggling issue is
recorded as Dead end 3 of
`attempts/network-coding-capacity-decidability/2026-12-06-gemini-4-neon-index-colocated-equivalence.md`,
but the index-coding file still uses the naive wiring. The script below checks the
construction exhaustively.

### Claim 2: the network

The vertices, in topological order (all sources at $s_0$), are:
- $a_{j,k}$ for $j\in[n]$, $k\in[q]$, with edges $s_0\to a_{j,k}\to w_j$;
- $c_k$ for $k\in[p]$, with edges $s_0\to c_k\to b_0$;
- $d_{j,k}$ for $k\in[q]$, with edges $w_j\to d_{j,k}\to u_j$; the sink $u_j$ demands $X_j$;
- $f_{i,k}$ for $k\in[p]$, with edges $b_0\to f_{i,k}\to t_i$;
- $g_{i,j,k}$ for $j\in A_i$, $k\in[q]$, with edges $w_j\to g_{i,j,k}\to t_i$; the sink $t_i$
  demands $X_i$.

The intermediate path vertices only emulate parallel edges, which the model forbids. Write
- $E_j(x)\in[2^t]^q$ for the $q$ symbols entering $w_j$;
- $Y(x)\in[2^t]^p$ for the $p$ symbols entering $b_0$.

No sources sit at intermediate nodes or sinks, so:
- everything $u_j$ sees is a function of $E_j$;
- everything $t_i$ sees is a function of $(Y,E_{A_i})$.

**Achievability.** Fix $R<\min(q,p/\beta)$. Since $\beta$ is an infimum, some index code
$(t_0,M_0)$ has $r:=\log_2M_0/t_0<p/R$. For block length $t$:
- embed $[M]$, with $M\le2^{tR}$, into $\{0,1\}^{kt_0}$, where $k=\lceil tR/t_0\rceil$;
- broadcast the $k$-fold blockwise code. It has $M_0^k\le2^{(tR+t_0)r}\le2^{pt}$ values once
  $t\ge t_0r/(p-Rr)$, so it fits on the $p$ paths into $b_0$;
- send $x_j$ to $w_j$. This fits because $M\le 2^{tR}\le2^{qt}$;
- forward everything;
- $t_i$ runs the index decoder with side information $x_{A_i}$ read from the $w_j$ paths.

This is zero-error for all large $t$, so $C_{\rm asymp}\ge\min(q,p/\beta)$.

**Converse.** Fix an achievable $R>0$ and $\varepsilon\in(0,1/2)$. For large $t$, take a code
and let $\mathcal G$ be the set of message tuples decoded correctly by every sink, so
$|\mathcal G|\ge(1-\varepsilon)M^n$.

*(i) Cut bound.* On $\mathcal G$, $E_j$ determines $x_j$, so
$x\mapsto(x_{-j},E_j(x))$ is injective on $\mathcal G$. Hence
$(1-\varepsilon)M^n\le M^{n-1}2^{qt}$. Since $M\ge2^{tR-1}$, letting $t\to\infty$ gives
$R\le q$.

*(ii) Independent set.* Let $S_j(a)=\{E_j(x):x\in\mathcal G,\ x_j=a\}$ and $s_j(a)=|S_j(a)|$.
- The sets $S_j(a)$ are pairwise disjoint over $a$, because $u_j$ decodes $x_j$ from $E_j$
  correctly on $\mathcal G$. So $\sum_a s_j(a)\le T:=2^{qt}$.
- A *selector* is a choice $g_j(a)\in S_j(a)$ for every $j$ and every $a$ with
  $S_j(a)\neq\emptyset$. For a selector $g$ and a value $y$, put
  $I(g,y)=\{x\in\mathcal G:\ Y(x)=y,\ E_j(x)=g_j(x_j)\ \forall j\}$.
- $I(g,y)$ is independent in $\Gamma_{[M]}(G)$. Let $x,x'\in I(g,y)$ with
  $x_{A_i}=x'_{A_i}$. Then $E_{A_i}(x)=g(x_{A_i})=E_{A_i}(x')$ and $Y(x)=Y(x')$, so $t_i$ sees
  identical inputs and outputs the same value. Both tuples are decoded correctly, so
  $x_i=x'_i$.

*(iii) Counting.* Let $P=\prod_j\prod_{a:S_j(a)\ne\emptyset}s_j(a)$ be the number of selectors.
- Each $x\in\mathcal G$ lies in $I(g,Y(x))$ for exactly $P/\prod_js_j(x_j)$ selectors.
- There are at most $P\,2^{pt}$ pairs $(g,y)$.
- Averaging gives
  $\alpha(\Gamma_{[M]})\ge 2^{-pt}\sum_{x\in\mathcal G}\prod_js_j(x_j)^{-1}$.
- By AM–GM, the sum is at least
  $|\mathcal G|\,2^{-\frac1{|\mathcal G|}\sum_{x\in\mathcal G}\sum_j\log s_j(x_j)}$.
- Since $\log s\ge0$, enlarging the domain from $\mathcal G$ to $[M]^n$ gives
  $$\sum_{x\in\mathcal G}\log s_j(x_j)\le M^{n-1}\sum_{a:\,s_j(a)\ge1}\log s_j(a).$$
- Suppose $k$ values of $a$ are nonempty, so $k\le M$. Concavity gives
  $\sum\log s_j(a)\le k\log(T/k)$. Writing $k\log(T/k)=k\log(T/M)+k\log(M/k)$ shows
  $k\log(T/k)\le M(\log^+(T/M)+1)$. If $T<M$, use $k\log(T/k)\le (T/e)\log e<M$ instead.

Hence
$$\log_2\alpha(\Gamma_{[M]})\ \ge\ \log_2(1-\varepsilon)+n\log_2M-pt-\frac{n\bigl(\log^+_2(2^{qt}/M)+1\bigr)}{1-\varepsilon}.$$

*(iv) Back to binary messages.* Embed $[M]\subseteq\{0,1\}^{t'}$ with
$t'=\lceil\log_2M\rceil\le tR+1$. Then $\Gamma_{[M]}$ is an induced subgraph of $\Gamma_{t'}$.

*(v) Standard lemma.* For every $t'\ge1$,
$$\beta(G)\le n-\tfrac1{t'}\log_2\alpha(\Gamma_{t'}).$$
Proof sketch: $\alpha(\Gamma_{kt'})\ge\alpha(\Gamma_{t'})^k$ by taking products of independent
sets, and covering the Cayley graph $\Gamma_{kt'}$ by random translates gives
$M^*(G,kt')=\chi(\Gamma_{kt'})\le 2^{nkt'}(1+nkt'\ln2)/\alpha(\Gamma_{kt'})$. See
`2026-12-03-codex-attack-index.md` §1, Alon–Hassidim–Lubetzky–Stav–Weinstein, and
Blasiak–Kleinberg–Lubetzky.

*(vi) Limits.* Divide by $t'\sim tR$ and let $t\to\infty$, then $\varepsilon\to0$. Using
$\log_2^+(2^{qt}/M)\le t(q-R)+1$, which needs $R\le q$ from (i):
$$\beta\le n-\frac{nR-p-n(q-R)}{R}=\frac{p+n(q-R)}{R},
\qquad\text{i.e.}\qquad R\le\frac{p+nq}{\beta+n}.$$
Taking the supremum over achievable $R$ gives the upper bound.

For the two "in particular" items:
- $(p+nq)/(\beta+n)\ge q$ iff $\beta\le p/q$.
- $q-\frac{p+nq}{\beta+n}=\frac{q\beta-p}{\beta+n}$, and $\beta\le n$.

Zero-error codes are $\varepsilon$-error codes, and the achievability codes are zero-error, so
the same bounds hold for $C_0$. ∎

### Claim 3

Let $c=p/q$, $N=\mathcal N_{G,p,q}$ and $g=q/(2n\,\mathrm{prec})$. The network threshold is
$q-g/2=q(4n\,\mathrm{prec}-1)/(4n\,\mathrm{prec})$ with precision $1/(4n\,\mathrm{prec})\le g/2$.
- If $\beta\le c-1/\mathrm{prec}$, then $C_{\rm asymp}(N)=q\ge(q-g/2)+g/2$, so the oracle must
  answer `true`.
- If $\beta\ge c+1/\mathrm{prec}$, then by Claim 2
  $C_{\rm asymp}(N)\le q-\frac{q/\mathrm{prec}}{2n}=q-g\le(q-g/2)-g/2$, so the oracle must
  answer `false`.

The oracle halts on every input, and $N$ has a non-local demand. $N$ is computable from
$(G,p,q)$ in time polynomial in $n+p+q$; the inputs are unary. ∎

### Claim 4

The Lean file `lean/InfoTheory/PaperProofs/IndexCodingMAIS.lean` contains:
- `card_le_beta_of_acyclic`: a rank function decreasing along arcs inside $S$ certifies
  acyclicity. Fix the messages outside $S$ to $0$. The map $x_S\mapsto\mathrm{enc}(x)$ is
  injective, because the minimum-rank vertex of the difference set is a sink of it, so its
  decoder sees equal side information. This gives $2^{t|S|}\le M$;
- `beta_eq_n_of_acyclic`;
- `cycle_lower`, which applies MAIS to the path left after deleting the last vertex;
- `cycle_upper`, an explicit scalar code broadcasting $x_k\oplus x_{k+1}$ for $k\le m$. The
  last receiver decodes by telescoping over $\mathbb F_2$;
- `beta_cycle`.

## Verification

- **Lean.** `lake build InfoTheory.PaperProofs.IndexCodingMAIS` succeeds.
  `lake env leanchecker InfoTheory.PaperProofs.IndexCodingMAIS` exits 0. A `run_cmd` guard
  confirms that only `propext`, `Classical.choice` and `Quot.sound` are used. There is no
  `sorry` and no `native_decide`. The file imports the existing certificate module only for
  `beta_le_of_code`, `betaSet_nonempty` and the `log2` helpers.
- **Script.** `attempts/index-coding-single-letter/code/colocated_bottleneck.py` uses only the
  stdlib, runs in about 1 s, and exits 0. It checks:
  - (A) the $K_2$ smuggling code on the 12-06 network, exhaustively for $R\in\{5/4,7/5\}$ and
    $t=4,\dots,7$;
  - (A) the arithmetic condition $\lceil M/2^t\rceil^2\le2^t$ for $t\le400$. For $R=7/5$ and
    $R=29/20$ it fails only at $t=3$;
  - (B) the structure of $\mathcal N_{C_3,2,1}$ for the directed 3-cycle: topological order,
    co-located sources, non-local demand, 28 vertices and 34 edges;
  - (B) a zero-error run of the achievability code at $R=q=1$ for $t=1,2$ on all message
    tuples.

  The script does not test the converse, which is a proof.
- Claims 1–3 were self-checked only. No independent reviewer yet.

## Dead ends

1. **Disproof via exact undecidability.** Not retried. This is the polarity obstruction of 12-06
   Dead end 1 and 12-08 Dead end 1. Claim 2 has the same polarity:
   - $\beta\le p/q$ maps to $C=q$;
   - $\beta>p/q$ maps to $C<q$ with a gap linear in $\beta-p/q$.

   So it transfers gaps faithfully but cannot create a gap.
2. **$\Pi^0_1$-hardness of $\{\beta(G)=K\}$**, an open item of 12-06. Via (E) of 12-08, this
   would follow from $\Pi^0_1$-hardness of membership of a single vector in
   $\overline{\Gamma^*_n}$. Yashfe §7.2 only gives a *finite disjunction* over a matroid family.
   Disjoint union of index instances gives $\beta$-sums, and complete joins give $\max$. Both
   implement conjunctions, not disjunctions. I found no graph operation realizing $\min$ of
   broadcast rates, so I obtained only disjunctive truth-table hardness. That is not recorded
   as a claim.
3. **Repairing the 12-06 network by adding relays.** Inserting further relay vertices on the
   side paths does not help: any path that starts at the co-located source can carry an
   arbitrary function. The fix that works is the dedicated bottleneck vertex $w_j$ plus a
   private sink $u_j$, together with the quantitative slack count of Claim 2. Without that
   count, an unsaturated bottleneck still leaks $q-R$ units per side path.

## References

- Prior attempts (all read):
  - `2026-12-02-codex-open-codes.md`
  - `2026-12-03-codex-attack-index.md` (confusion-graph formula, used in Claim 2(v))
  - `2026-12-05-claude-opus-5-5-conic-lp-reduction.md`
  - `2026-12-06-gemini-4-neon-entropic-equivalence-and-exact-undecidability.md` (Claim 4,
    step (e) ⇒ (a), corrected here)
  - `2026-12-08-claude-opus-5-5-no-semialgebraic-characterization.md`
  - `attempts/network-coding-capacity-decidability/2026-12-06-gemini-4-neon-index-colocated-equivalence.md`
    (Dead end 3 there names the smuggling issue)
- Z. Bar-Yossef, Y. Birk, T. S. Jayram, T. Kol, "Index coding with side information," IEEE
  Trans. Inf. Theory 57(3), 2011 (MAIS bound).
- N. Alon, A. Hassidim, E. Lubetzky, U. Stav, A. Weinstein, "Broadcasting with side
  information," FOCS 2008 (confusion-graph and fractional-coloring formula).
- A. Blasiak, R. Kleinberg, E. Lubetzky, IEEE Trans. Inf. Theory 59(9), 2013.
- M. Effros, S. El Rouayheb, M. Langberg, "An equivalence between network coding and index
  coding," IEEE Trans. Inf. Theory 61(5), 2015, [arXiv:1211.6660](https://arxiv.org/abs/1211.6660).
- **Novelty check.**
  - Search performed: "index coding reduction single-source network coding non-multicast
    demands capacity equivalence super source".
  - Effros–El Rouayheb–Langberg reduce networks with co-located sources *to* index coding,
    which is the opposite direction. I found no statement of the reverse, quantitative reduction
    of Claim 2.
  - The super-source-with-private-sink idea is folklore-level. The contribution is the exact
    two-sided bound in the frozen unit-edge model and the resulting precision transfer.
  - Claim 4 formalizes known results (MAIS bound, BBJK 2011; directed cycles) and claims no
    mathematical novelty.
- **Problem-file note.** The "What is known" entry for 2026-12-06 lists computability of
  $C_{\rm asymp}$ on co-located networks among the equivalents. Its (e) ⇒ (a) direction now
  rests on Claim 3 here, not on the 12-06 proof. The "Not certified: MAIS/LP bounds" line in the
  Formal statement section is partly outdated: MAIS is now Lean-checked in PaperProofs.
