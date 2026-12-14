---
problem: graph-entropy-splitting-deficit
date: 2026-12-14
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

We perform an independent, line-by-line mathematical and computational audit of
`2026-12-13-codex-scheduled.md` (together with `2026-12-12-codex-new-r1-g.md` and
`2026-12-12-gemini-b1.md`) and strictly sharpen both the universal upper bounds and the
finite and constructive lower bounds for the Kneser-graph entropy splitting deficit
$\Delta(KG(n, k))$. Every mathematical claim in all three prior attempts is verified as
sound (with three minor LaTeX typesetting corruptions `$ ar$` for `$\bar$` in
`2026-12-13-codex-scheduled.md`). We then prove a strictly stronger universal upper bound
on $2^{\Delta(KG(n, k))}$ for all $n \ge 2k \ge 4$ that halves the diagonal bound at $n = k^2$
from $k$ to $(k+1)/2$ (saving nearly $1$ bit), upgrade the uniform-law inequality to an
exact identity strictly below $\log_2(3/2)$ bits, give one-line cyclic-translate
certificates beating all prior finite lower bounds at ranks $k = 3, 4, 5, 6$ (including the
first explicit finite witnesses with $\Delta(KG(n, k)) \ge 1$ bit at $KG(40, 5)$ and
$KG(41, 6)$), tighten rank-lifting ground-set thresholds via color-class sharing, and give
an explicit non-probabilistic polynomial lower bound via co-normal graph powers.

## Approach

Our audit first re-checks every proof step, quantifier, and exact-arithmetic certificate
in `2026-12-13-codex-scheduled.md` and the two earlier attempts from first principles, and
checks primary literature (Simonyi 2000/2001, Gerke–McDiarmid 2001, Füredi–Kahn–Seymour
1993, Chan–Lau 2012, Frieze–Reed 1995, Bollobás 1988, Füredi–Kantor 2018). To push
strictly beyond `2026-12-13-codex-scheduled.md`, we exploit four independent mechanisms:

1. **Tighter universal upper bounds via fractional local ratio and high-weight
   intersecting-family thresholding.** Using the bilinear representation
   $2^{\Delta(G)} = \max\{x \cdot y : x \in Q(G),\, y \in Q(\bar G)\}$ on
   $G = KG(n, k)$:
   - Applying the extreme-point / fractional local-ratio induction of Füredi–Kahn–Seymour
     (1993) and Chan–Lau (2012) to the star relaxation
     $P_{\mathrm{star}}(K_n^{(k)}) \supseteq Q(\bar G)$ sharpens the greedy bound $k$ to
     $k - 1 + 1/k$ for all $n \ge 2k \ge 2$.
   - Partitioning vertices according to $x_A > 1/2$ forces the heavy set $S = \{A : x_A > 1/2\}$
     to be an intersecting family (a clique of $\bar G$, so $\sum_{A \in S} y_A \le 1$) and
     forces $x_B \le 1 - \max_A x_A$ on sets disjoint from an argmax $A^*$. An exact affine
     convex-combination identity cuts the $n/k$ upper bound down to
     $\max\bigl(\frac{n}{2k}, \frac{1 + \min(k, n/k)}{2}\bigr)$—nearly halving the bound
     throughout $2k \le n \le k^2 + k$ (in particular giving $(k+1)/2$ instead of $k$ at
     $n = k^2$).
2. **Exact uniform-law deficit via Erdős–Ko–Rado.** Combining vertex-transitivity of
   $KG(n, k)$ and $\overline{KG(n, k)}$ with Erdős–Ko–Rado ($\alpha(KG(n, k)) = \binom{n-1}{k-1}$)
   turns the uniform-law upper bound into an exact equality strictly below $\log_2(3/2)$.
3. **One-line cyclic-translate Kneser embeddings and color-class rank lifting.** For any
   non-periodic $k$-subset $S \subset \mathbb{Z}_n$, its $n$ cyclic translates
   $S + j \pmod{n}$ realize a vertex-transitive circulant induced subgraph $J_S \hookrightarrow KG(n, k)$
   whose non-edges are the difference set $S - S \setminus \{0\}$. Exhaustive exact
   branch-and-bound on $\alpha(J_S)$ and $\omega(J_S)$ yields dramatic one-line improvements
   at $k = 3, 4, 5, 6$, and sharing remainder labels across color classes of an optimal
   $\chi(J)$-coloring tightens rank lifting from $+|V(J)|(k \bmod k_0)$ to
   $+\chi(J)(k \bmod k_0)$.
4. **Explicit non-probabilistic polynomial lower bounds via co-normal powers.** Taking
   Cartesian products $A_{u_1} \times \dots \times A_{u_r} \subseteq [n_0]^r$ embeds the
   $r$-fold co-normal power $G^{*r} = \overline{\bar G^{\boxtimes r}}$ into
   $KG(n_0^r, k_0^r)$, where Lovász's $\vartheta$-multiplicativity yields explicit
   exponential-in-$r$ (polynomial-in-$k$) growth without invoking Frieze–Reed or Bollobás.

## Claims

1. **[proved]** *(Independent audit verdict on prior attempts.)* All numbered claims and
   proofs in `2026-12-13-codex-scheduled.md` (Claims 1–3), `2026-12-12-codex-new-r1-g.md`
   (Claims 1–3), and `2026-12-12-gemini-b1.md` (Claims 1–6), together with the three
   exact Paley certificates in `code/verify_kneser_covers.py`, are mathematically valid.
   In `2026-12-13-codex-scheduled.md`, three minor typesetting corruptions appear
   (`$ ar J$` at lines 64 and 130, `$ ar F$` at line 120, missing the `\b` of `\bar`),
   without affecting mathematical validity.

2. **[proved]** *(Sharpened universal upper bound for Kneser graphs.)* For all integers
   $n \ge 2k \ge 2$, writing $s = \min(k, n/k)$,
   $$2^{\Delta(KG(n, k))} = \mathrm{imp}(KG(n, k)) \le \min\!\left(k - 1 + \frac{1}{k},\; \max\!\left(\frac{n}{2k},\; \frac{1 + s}{2}\right)\right).$$
   In particular:
   - This strictly improves the bound $2^{\Delta(KG(n, k))} \le s$ of
     `2026-12-13-codex-scheduled.md` for every $n \ge 2k \ge 4$ (and matches $1$ at $k = 1$).
   - Along the balanced diagonal $n = k^2$ (and throughout $k^2 \le n \le k^2 + k$),
     $2^{\Delta(KG(n, k))} \le \frac{k + 1}{2}$, cutting the previous bound $k$ nearly in half
     (a gain of $1 - \log_2(1 + 1/k)$ bits).
   - Throughout $2k \le n \le k^2$, $2^{\Delta(KG(n, k))} \le \frac{n + k}{2k}$.

3. **[proved]** *(Exact uniform-law deficit on Kneser graphs.)* For every $n \ge 2k \ge 2$,
   the splitting deficit of $KG(n, k)$ under the uniform distribution $u$ on $\binom{[n]}{k}$
   satisfies the exact identity
   $$D_{KG(n, k)}(u) = \log_2 \frac{n}{k \lfloor n/k \rfloor} < \log_2 \frac{3}{2} \approx 0.584963\text{ bits},$$
   with $D_{KG(n, k)}(u) = 0$ whenever $k \mid n$. (Upgrading the upper bound in
   `2026-12-13-codex-scheduled.md` Claim 2 to equality and establishing a universal
   sub-$0.585$-bit ceiling for the uniform law across all Kneser graphs.)

4. **[proved]** *(Color-class rank-lifting lemma and tightened Paley(17) extension.)* If a
   graph $J$ embeds as an induced subgraph of $KG(n_0, k_0)$ via distinct $k_0$-subsets
   and admits a proper $c$-coloring ($\chi(J) \le c$), then for every $k \ge k_0$ and every
   $$n \ge n_0 \left\lfloor \frac{k}{k_0} \right\rfloor + c (k \bmod k_0),$$
   $J$ embeds as an induced subgraph of $KG(n, k)$, hence $\Delta(KG(n, k)) \ge \Delta(J)$.
   Since $\chi(\mathrm{Paley}(17)) = 6$, the lower bound $2^{\Delta(KG(n, k))} \ge 17/9$
   holds for all $k \ge 5$ and $n \ge 29\lfloor k/5 \rfloor + 6(k \bmod 5)$ (tightening
   `2026-12-13-codex-scheduled.md`'s $29\lfloor k/5 \rfloor + 17(k \bmod 5)$).

5. **[proved]** *(Sharpened finite Kneser lower bounds via one-line cyclic translates;
   exact integer-arithmetic verified.)* Assigning $A_j = S + j \pmod{n}$ for $j \in \mathbb{Z}_n$
   yields the following exact lower bounds on $2^{\Delta(KG(n, k))}$ (each strictly exceeding
   the $(3k-1)/(2k)$ bound of `2026-12-12-gemini-b1.md`, and strictly improving
   `2026-12-13-codex-scheduled.md` at ranks $k = 3, 4, 5, 6$):
   - $k = 3$: $2^{\Delta(KG(11, 3))} \ge \frac{11}{8} = 1.375$ via $S = \{0, 1, 3\} \subset \mathbb{Z}_{11}$;
     $2^{\Delta(KG(18, 3))} \ge \frac{3}{2} = 1.5$ via $S = \{0, 1, 4\} \subset \mathbb{Z}_{18}$;
     $2^{\Delta(KG(19, 3))} \ge \frac{19}{12} > 1.583333$ via $S = \{0, 1, 8\} \subset \mathbb{Z}_{19}$
     (beating $13/9 < 1.444445$ at rank $3$; lifts with $\chi = 7$).
   - $k = 4$: $2^{\Delta(KG(12, 4))} \ge \frac{3}{2}$ via $S = \{0, 1, 5, 6\} \subset \mathbb{Z}_{12}$;
     $2^{\Delta(KG(13, 4))} \ge \frac{13}{8} = 1.625$ via $S = \{0, 2, 6, 9\} \subset \mathbb{Z}_{13}$
     (realizing the unique triangle-free $R(3, 5)$ graph $C_{13}(1, 5)$);
     $2^{\Delta(KG(21, 4))} \ge \frac{7}{4} = 1.75$ via $S = \{0, 1, 3, 8\} \subset \mathbb{Z}_{21}$
     (strictly beating $5/3 < 1.666667$ on the exact same graph $KG(21, 4)$; lifts with $\chi = 6$);
     $2^{\Delta(KG(31, 4))} \ge \frac{31}{16} = 1.9375$ via $S = \{0, 1, 5, 25\} \subset \mathbb{Z}_{31}$
     (lifts with $\chi = 8$).
   - $k = 5$: $2^{\Delta(KG(40, 5))} \ge 2$ ($\Delta(KG(40, 5)) \ge 1$ full bit!) via
     $S = \{0, 3, 6, 10, 24\} \subset \mathbb{Z}_{40}$, lifting to $\Delta(KG(n, k)) \ge 1$ bit
     for all $k \ge 5$ and $n \ge 40\lfloor k/5 \rfloor + 8(k \bmod 5)$.
   - $k = 6$: $2^{\Delta(KG(41, 6))} \ge \frac{41}{20} = 2.05$
     ($\Delta(KG(41, 6)) \ge \log_2(41/20) > 1.035623$ bits) via
     $S = \{0, 1, 10, 16, 18, 37\} \subset \mathbb{Z}_{41}$ (triangle-free, $\alpha = 10$,
     $\omega = 2$, $\chi = 5$), lifting to $2^{\Delta(KG(n, k))} \ge 41/20$ for all $k \ge 6$
     and $n \ge 41\lfloor k/6 \rfloor + 5(k \bmod 6)$.

6. **[proved]** *(Explicit non-probabilistic polynomial lower bound via co-normal powers.)*
   If a finite graph $G$ embeds as an induced subgraph of $KG(n_0, k_0)$ ($k_0 \ge 1$),
   then for every integer $r \ge 1$ its $r$-fold co-normal power
   $G^{*r} := \overline{\bar G^{\boxtimes r}}$ embeds as an induced subgraph of
   $KG(n_0^r, k_0^r)$ and satisfies
   $$2^{\Delta(KG(n_0^r, k_0^r))} \ge 2^{\Delta(G^{*r})} \ge \left(\frac{|V(G)|}{\alpha(G)\,\vartheta(\bar G)}\right)^r,$$
   where $\vartheta$ is the Lovász theta number. In particular, taking $G = C_5 \hookrightarrow KG(5, 2)$
   and $G = \mathrm{Paley}(17) \hookrightarrow KG(29, 5)$ gives the completely explicit bounds
   $$2^{\Delta(KG(5^r, 2^r))} \ge \left(\frac{\sqrt{5}}{2}\right)^r = (2^r)^{\frac{1}{2}\log_2 5 - 1}, \qquad 2^{\Delta(KG(29^r, 5^r))} \ge \left(\frac{\sqrt{17}}{3}\right)^r = (5^r)^{\log_5(\sqrt{17}/3)}$$
   for all $r \ge 1$ (exponents $> 0.160964$ and $> 0.197565$, respectively), certifying
   unbounded polynomial growth in $s = \min(k, n/k)$ without Frieze–Reed or Bollobás.

## Details

### 1. Line-by-Line Audit of Prior Attempts

**Audit of `2026-12-13-codex-scheduled.md`:**
- *Preliminaries (lines 51–66):* The variational formula for Körner's graph entropy,
  Simonyi's identity $2^{\Delta(G)} = \mathrm{imp}(G) = \min\{t : Q(G) \subseteq t S(G)\} = \max_{x \in Q(G),\, y \in Q(\bar G)} x \cdot y$,
  and induced-subgraph invariance of $H(G, P)$ and $H(\bar G, P)$ are all correct.
  Minor typo: `$ ar J$` at lines 64 and 130 and `$ ar F$` at line 120 (missing `\b` of `\bar`).
- *Claim 1 (lines 29–31, 68–73):* Correctly cites Gerke–McDiarmid (2001) Proposition 3.2
  ($\mathrm{imp}(H) = m/(m-1)$ for every minimally imperfect graph $H$ of order $m$,
  verified against primary source) and Simonyi (2001) Theorem 6 ($\Delta(G) = \log_2 \mathrm{imp}(G)$),
  yielding $\Delta(C_{2k+1}) = \log_2\frac{2k+1}{2k}$ and $\delta^* = 0$ unattained.
- *Claim 2 upper bounds (lines 75–100):*
  - The greedy peeling argument on $H = \overline{KG(n, k)}$ selects pairwise disjoint sets
    $A_1, \dots, A_r$ in decreasing order of $y_A$, removing all remaining intersecting sets
    at each step. Each step removes $x$-mass at most $\sum_{i \in A_j}\sum_{B \ni i} x_B \le k$
    with weights $\le y_{A_j}$, and $\sum_j y_{A_j} \le 1$ since $\{A_1, \dots, A_r\}$ is a
    matching, giving $x \cdot y \le k$. Completely sound (and sharpened below to $k - 1 + 1/k$).
  - Averaging star independent sets gives $\frac{k}{n}\mathbf{1} \in S(KG(n, k))$, hence
    $H(KG(n, k), p) \le \log_2(n/k)$ and $\Delta(KG(n, k)) \le \log_2(n/k)$. Sound (and
    sharpened below to $\max(n/(2k), (1+s)/2)$). Edge cases $k = 1$ ($KG(n, 1) = K_n$,
    perfect, $\Delta = 0 \le \log_2 1$) and $n = 2k$ (matching, bipartite, $\Delta = 0$) both
    hold.
- *Claim 2 lower bound (lines 102–155):* Every step was checked carefully:
  1. Equation (1): Jensen's inequality on $H(J, u_J)$ and $H(\bar J, u_J)$ gives
     $D_J(u_J) \ge \log_2\bigl(|V(J)| / (\alpha(J)\omega(J))\bigr)$. Valid.
  2. Random graph events on $F \sim G(m, 1/2)$ with $L = \log_2 m$, $R = m/L$:
     - With $r = \lceil 3L \rceil$, $2\binom{m}{r} 2^{-\binom{r}{2}} \le 2 \cdot 2^{r(L - (r-1)/2)} \to 0$,
       so whp $\alpha(F), \omega(F) \le 3L$.
     - By Bollobás (1988), whp $\chi(F) = (1 + o(1)) m / (2\log_2 m) \le R$.
     - By Frieze–Reed (1995) Theorem 1 applied to $\bar F \sim G(m, 1/2)$, there is a
       constant $D \ge 1$ such that whp $\theta_1(\bar F) \le D m^2 / (\log_2 m)^2 = D R^2$.
  3. Pruning: each cover clique is an independent set of $F$ of size $\le 3L$, so total
     vertex-clique load is $\le 3L \cdot D R^2 = 3 D m R$. By Markov's inequality, fewer than
     $m/2$ vertices exceed load $6 D R$, leaving $|V(J)| \ge m/2$ vertices with $|A_v| \le 6 D R$.
  4. Color-class shared padding: assuming $6 D R \le k - 1$, each $v \in V(J)$ receives one
     private label (guaranteeing distinctness of all $|V(J)|$ sets) plus the first
     $k - 1 - |A_v| \ge 0$ labels from its color class's dedicated list of $k - 1$ labels.
     Shared padding occurs only within an independent set of $J$ (already pairwise adjacent
     in $\bar J$, hence already sharing a cover label), while adjacent vertices in $J$ have
     distinct colors, so disjointness is preserved identically. Total labels
     $\le D R^2 + m + (k - 1) R = (D R + L + k - 1) R$.
  5. Parameter choice: for $0 < a \le \frac{1}{24(D + 2)}$ and $m = \lfloor a s \log_2 s \rfloor$,
     as $s \to \infty$ (uniformly in $(n, k)$ because $m$ depends only on $s$), we have
     $m \ge (a/2) s \log_2 s$, $L = (1 + o(1))\log_2 s \le 2\log_2 s \le s \le k$,
     $R = (a + o(1))s \le 2 a s \le k$, $6 D R \le 12 a D s < s/2 \le k/2 \le k - 1$, and
     $(D R + L + k - 1) R \le (D + 2) k R \le 2 a (D + 2) k s \le k s / 12 \le n/12 \le n$.
     Hence $J \hookrightarrow KG(n, k)$ and
     $2^{\Delta(KG(n, k))} \ge \frac{m/2}{(3L)^2} = \frac{m}{18 L^2} \ge \frac{a s}{144 \log_2 s}$.
     Every inequality is airtight.
- *Claim 3 (lines 157–171):* All three Paley covers ($KG(13, 3)$, $KG(21, 4)$, $KG(29, 5)$)
  and their exact $\alpha = \omega = 3$ values were independently re-verified from scratch
  in `code/verify_splitting_deficit_audit.py`. The rank-lifting formula
  $n \ge 29\lfloor k/5\rfloor + 17(k \bmod 5)$ is valid (and sharpened in Claim 4 below).

**Audit of `2026-12-12-codex-new-r1-g.md` and `2026-12-12-gemini-b1.md`:**
- In `2026-12-12-codex-new-r1-g.md`, all three claims are sound: the single-uniform coupling
  proving $\sum_{i \neq j} z_i \le 1$ on $C_n \setminus \{j\}$ is rigorous and concise;
  mixing deletion inequalities with weights $1 - q_i/c$ cleanly yields the exact constrained
  maximum $\max_{\min_i p_i = m} F_{C_n}(p) = h_2(m) - m\log_2(n-1)$ and the least concave
  majorant $B(p)$ (with the $F_{C_5}$ non-concavity witness verified to $10^{-14}$ in our
  audit script); and the $h$-perfect maximizer characterization (mixtures of uniform laws on
  shortest odd holes whose union is triangle-free) is complete for imperfect $h$-perfect graphs.
- In `2026-12-12-gemini-b1.md`, Lemmas A–C and Claims 1–6 (Simonyi's identity, exact
  bilinear characterization of maximizing distributions $p_v = w^*_v y^*_v / \mathrm{imp}(G)$,
  odd-cycle unique maximizer, $\delta^* = 0$, triangle-free and $KG(n, 2)$ exact values via
  half-integrality and Edmonds' matching polytope, and lexicographic-product additivity
  $\Delta(G[H]) = \Delta(G) + \Delta(H)$) are all verified as mathematically sound.

---

### 2. Proof of Claim 2 (Sharpened Universal Upper Bound for $KG(n, k)$)

Fix integers $n \ge 2k \ge 2$, let $G = KG(n, k)$ and $H = \bar G = \overline{KG(n, k)}$,
and write $s = \min(k, n/k)$. By Simonyi's identity and antiblocking duality,
$$2^{\Delta(G)} = \mathrm{imp}(G) = \mathrm{imp}(H) = \max_{\substack{x \in Q(G) \\ y \in Q(H)}} x \cdot y.$$
We prove both upper bounds separately.

**Part A: $2^{\Delta(KG(n, k))} \le k - 1 + \frac{1}{k}$ (fractional local ratio / FKS bound).**
Notice that $Q(H) \subseteq P_{\mathrm{star}}(\mathcal{H})$, where $\mathcal{H} = ([n], \binom{[n]}{k})$
is the complete $k$-uniform hypergraph and
$$P_{\mathrm{star}}(\mathcal{H}) := \left\{y \in \mathbb{R}_+^{E(\mathcal{H})} : \sum_{e \ni i} y_e \le 1 \;\forall i \in [n]\right\}.$$
We prove the stronger statement (following the Chan–Lau 2012 algorithmic proof of the
Füredi–Kahn–Seymour 1993 theorem for $k$-uniform hypergraphs): for *every* finite
$k$-uniform hypergraph $\mathcal{H} = (V, E)$ ($k \ge 1$) and *every* weight vector
$w \in \mathbb{R}_+^E$,
$$\max_{y \in P_{\mathrm{star}}(\mathcal{H})} y \cdot w \le \alpha_k \max_{M \text{ matching of } \mathcal{H}} \sum_{e \in M} w_e, \qquad \alpha_k := k - 1 + \frac{1}{k}.$$
We proceed by strong induction on $|E|$. The case $|E| = 0$ is trivial. For $|E| \ge 1$,
let $y^*$ be an extreme point of the compact polytope $P_{\mathrm{star}}(\mathcal{H})$
maximizing $y \cdot w$. If $y^*_e = 0$ or $w_e = 0$ for some $e \in E$, restricting to
$E \setminus \{e\}$ preserves feasibility of $y^*|_{E \setminus \{e\}}$ and the value
$y^* \cdot w$, so the induction hypothesis applies immediately. Thus assume $y^*_e > 0$
and $w_e > 0$ for all $e \in E$.

Because no nonnegativity inequality $y_e \ge 0$ is tight at the extreme point
$y^* \in \mathbb{R}^{|E|}$, the set of tight vertex constraints
$V' := \{v \in V : \sum_{e \ni v} y^*_e = 1\}$ must have size $|V'| \ge |E|$. Double
counting incidences between $V'$ and $E$ gives
$$|E| \le |V'| = \sum_{v \in V'} \sum_{e \ni v} y^*_e = \sum_{e \in E} |e \cap V'| y^*_e \le k \sum_{e \in E} y^*_e,$$
so $\frac{1}{|E|}\sum_{e \in E} y^*_e \ge \frac{1}{k}$. Hence there exists $e_0 \in E$
with $y^*_{e_0} \ge \frac{1}{k}$. For the closed neighborhood
$N[e_0] := \{e \in E : e \cap e_0 \neq \emptyset\}$ (note $e_0 \in N[e_0]$ as $k \ge 1$),
$$\sum_{e \in N[e_0]} y^*_e \le y^*_{e_0} + \sum_{v \in e_0} \sum_{\substack{e \ni v \\ e \neq e_0}} y^*_e = \sum_{v \in e_0} \sum_{e \ni v} y^*_e - (k - 1) y^*_{e_0} \le k - \frac{k - 1}{k} = \alpha_k.$$
Set $\delta := w_{e_0} > 0$, define $w_1 := \delta\,\mathbf{1}_{N[e_0]}$ and
$w_2 := w - w_1$, and let $E' := \{e \in E : (w_2)_e > 0\}$. Since $(w_2)_{e_0} = 0$,
$|E'| < |E|$. By the induction hypothesis on $\mathcal{H}' = (V, E')$ with weights
$w_2|_{E'} \in \mathbb{R}_+^{E'}$, there exists a matching $M' \subseteq E'$ such that
$$\alpha_k \sum_{e \in M'} (w_2)_e \ge \max_{z \in P_{\mathrm{star}}(\mathcal{H}')} \sum_{e \in E'} z_e (w_2)_e \ge \sum_{e \in E'} y^*_e (w_2)_e \ge \sum_{e \in E} y^*_e (w_2)_e,$$
where the second inequality holds because $y^*|_{E'} \in P_{\mathrm{star}}(\mathcal{H}')$
and the third because $y^*_e > 0$ while $(w_2)_e \le 0$ on $E \setminus E'$. Now set
$M := M'$ if $M' \cap N[e_0] \neq \emptyset$, and $M := M' \cup \{e_0\}$ otherwise. Then
$M$ is a matching of $\mathcal{H}$ meeting $N[e_0]$, so $\sum_{e \in M} (w_1)_e \ge \delta$
and $\sum_{e \in M} (w_2)_e = \sum_{e \in M'} (w_2)_e$ (as $(w_2)_{e_0} = 0$). Therefore
$$\alpha_k \sum_{e \in M} w_e = \alpha_k \sum_{e \in M} (w_1)_e + \alpha_k \sum_{e \in M} (w_2)_e \ge \alpha_k \delta + \sum_{e \in E} y^*_e (w_2)_e \ge \delta \sum_{e \in N[e_0]} y^*_e + \sum_{e \in E} y^*_e (w_2)_e = y^* \cdot w.$$
Applying this to $\mathcal{H} = ([n], \binom{[n]}{k})$ and any $w = x \in Q(G)$ (for which
$\sum_{e \in M} x_e \le 1$ on every matching $M$, as matchings are cliques of $G$) and
$y \in Q(H) \subseteq P_{\mathrm{star}}(\mathcal{H})$ yields $x \cdot y \le k - 1 + \frac{1}{k}$.

**Part B: $2^{\Delta(KG(n, k))} \le \max\!\left(\frac{n}{2k}, \frac{1 + s}{2}\right)$ (intersecting-family threshold bound).**
Let $x \in Q(G)$ and $y \in Q(H)$. Recall two basic constraints on $y$:
1. Since $a := \frac{k}{n}\mathbf{1} = \frac{1}{n}\sum_{i=1}^n \mathbf{1}_{\{B \ni i\}} \in S(G)$
   and $y \in Q(H) = S(G)^*$, we have $\sum_{B} y_B = \frac{n}{k}(a \cdot y) \le \frac{n}{k}$.
2. For any fixed $A^* \in \binom{[n]}{k}$, writing $\mathcal{I} := \{B : B \cap A^* \neq \emptyset\}$,
   each star $\{B : i \in B\}$ ($i \in A^*$) is an intersecting family (a clique of $H$), so
   $Y_{\mathcal{I}} := \sum_{B \in \mathcal{I}} y_B \le \sum_{i \in A^*} \sum_{B \ni i} y_B \le k$.
   Combining with (1) gives $Y_{\mathcal{I}} \le \min(k, n/k) = s$.

Let $M := \max_{B} x_B \in [0, 1]$ (since singletons are cliques of $G$).
- If $M \le \frac{1}{2}$, then $x \cdot y \le \frac{1}{2}\sum_B y_B \le \frac{n}{2k}$.
- If $M > \frac{1}{2}$, choose $A^*$ with $x_{A^*} = M$, and define
  $S := \{B : x_B > \frac{1}{2}\}$, $\mathcal{I} := \{B : B \cap A^* \neq \emptyset\}$, and
  $\mathcal{D} := \{B : B \cap A^* = \emptyset\}$.
  - For any $B_1, B_2 \in S$, $x_{B_1} + x_{B_2} > 1$, so $\{B_1, B_2\}$ cannot be an edge
    of $G = KG(n, k)$; hence $B_1 \cap B_2 \neq \emptyset$. Thus $S$ is an intersecting
    family (a clique of $H$), giving $Y_S := \sum_{B \in S} y_B \le 1$.
  - Since $A^* \in S$, every $B \in S$ intersects $A^*$, so $S \subseteq \mathcal{I}$.
  - Every $B \in \mathcal{I} \setminus S$ has $x_B \le \frac{1}{2}$.
  - Every $B \in \mathcal{D}$ is adjacent to $A^*$ in $G$, so $x_{A^*} + x_B \le 1$, i.e.,
    $x_B \le 1 - M$.

  Writing $Y_{\mathcal{D}} := \sum_{B \in \mathcal{D}} y_B$, we have
  $Y_{\mathcal{I}} + Y_{\mathcal{D}} = \sum_B y_B \le \frac{n}{k}$, $Y_{\mathcal{I}} \le s$,
  $Y_S \le 1$, and
  $$x \cdot y = \sum_{B \in S} x_B y_B + \sum_{B \in \mathcal{I} \setminus S} x_B y_B + \sum_{B \in \mathcal{D}} x_B y_B \le M Y_S + \frac{1}{2}(Y_{\mathcal{I}} - Y_S) + (1 - M) Y_{\mathcal{D}}.$$
  Setting $\theta := 2M - 1 \in (0, 1]$, we have $M - \frac{1}{2} = \frac{\theta}{2}$ and
  $1 - M = \frac{1 - \theta}{2}$, so the right-hand side equals the exact convex combination
  $$(1 - \theta) \frac{Y_{\mathcal{I}} + Y_{\mathcal{D}}}{2} + \theta \frac{Y_S + Y_{\mathcal{I}}}{2} \le \max\!\left(\frac{Y_{\mathcal{I}} + Y_{\mathcal{D}}}{2},\; \frac{Y_S + Y_{\mathcal{I}}}{2}\right) \le \max\!\left(\frac{n}{2k},\; \frac{1 + s}{2}\right).$$

Combining Parts A and B establishes Claim 2. To verify strict improvement over $s = \min(k, n/k)$
for all $n \ge 2k \ge 4$:
- If $s = k$ (so $k \ge 2$), $k - 1 + \frac{1}{k} = k - \frac{k - 1}{k} < k = s$.
- If $s = n/k < k$ (so $s \ge 2$), $\frac{n}{2k} = \frac{s}{2} < s$ and
  $\frac{1 + s}{2} < s$ (since $s \ge 2 > 1$).
At $n = k^2$ (and throughout $k^2 \le n \le k^2 + k$), $s = k$ and $\frac{n}{2k} \le \frac{k + 1}{2} \le k - 1 + \frac{1}{k}$
(for all $k \ge 2$), giving $2^{\Delta(KG(n, k))} \le \frac{k + 1}{2}$. $\square$

---

### 3. Proof of Claim 3 (Exact Uniform-Law Deficit)

For $n \ge 2k \ge 2$, the symmetric group $S_n$ acts transitively on $\binom{[n]}{k}$ by
automorphisms of both $G = KG(n, k)$ and $\bar G = \overline{KG(n, k)}$. For any
vertex-transitive graph $J$ on $N$ vertices, $H(J, u) = \log_2(N / \alpha(J))$ (attained by
averaging indicator vectors over the orbit of a maximum independent set, matching Jensen's
lower bound). By the Erdős–Ko–Rado theorem (1961), $\alpha(G) = \binom{n - 1}{k - 1}$,
while an independent set of $\bar G$ is a family of pairwise disjoint $k$-subsets of $[n]$,
so $\alpha(\bar G) = \lfloor n / k \rfloor$. Hence
$$D_G(u) = H(G, u) + H(\bar G, u) - H(u) = \log_2\frac{\binom{n}{k}}{\binom{n-1}{k-1}} + \log_2\frac{\binom{n}{k}}{\lfloor n/k \rfloor} - \log_2\binom{n}{k} = \log_2\frac{n}{k\lfloor n/k \rfloor}.$$
Write $q := \lfloor n/k \rfloor \ge 2$. Then $n \le (q + 1)k - 1$, so
$$\frac{n}{k q} \le \frac{(q + 1)k - 1}{k q} = 1 + \frac{1}{q} - \frac{1}{k q} < 1 + \frac{1}{q} \le \frac{3}{2},$$
with equality to $1$ (i.e. $D_G(u) = 0$) whenever $k \mid n$. $\square$

---

### 4. Proof of Claim 4 (Color-Class Rank-Lifting Lemma)

Suppose $\{A_v : v \in V(J)\} \subseteq \binom{[n_0]}{k_0}$ are pairwise distinct
$k_0$-subsets realizing $J$ as an induced subgraph of $KG(n_0, k_0)$, and let
$V(J) = C_1 \sqcup \dots \sqcup C_c$ be a proper $c$-coloring of $J$ (each $C_i$ is an
independent set of $J$, hence a clique of $\bar J$). Fix $k \ge k_0$, write
$k = q k_0 + r$ with $q = \lfloor k/k_0 \rfloor \ge 1$ and $r = k \bmod k_0 \in \{0, \dots, k_0 - 1\}$,
and let $n \ge n_0 q + c r$. Partition the first $n_0 q + c r$ elements of $[n]$ into $q$
disjoint blocks $B_1, \dots, B_q$ of size $n_0$ and $r$ disjoint blocks $D_1, \dots, D_r$
of size $c$. For each $v \in V(J)$ with color $\gamma(v) \in [c]$, assign the $k$-subset
$$\widetilde{A}_v := \left(\bigsqcup_{t=1}^q \{(t, a) : a \in A_v\}\right) \sqcup \{(s, \gamma(v)) : s \in [r]\}$$
inside $\bigl(\bigsqcup_{t=1}^q B_t\bigr) \sqcup \bigl(\bigsqcup_{s=1}^r D_s\bigr) \subseteq [n]$.
1. *Cardinality:* $|\widetilde{A}_v| = q |A_v| + r = q k_0 + r = k$.
2. *Distinctness:* Since $q \ge 1$, the first block $B_1$ restricts $\widetilde{A}_v$ to
   $A_v$, and the sets $A_v$ are pairwise distinct.
3. *Adjacency:* If $u v \in E(J)$, then $A_u \cap A_v = \emptyset$ and $\gamma(u) \neq \gamma(v)$
   (proper coloring), so $\widetilde{A}_u \cap \widetilde{A}_v = \emptyset$. If
   $u v \notin E(J)$ ($u \neq v$), then $A_u \cap A_v \neq \emptyset$, so $\widetilde{A}_u$
   and $\widetilde{A}_v$ already intersect in block $B_1$.

Hence $J$ embeds as an induced subgraph of $KG(n, k)$. For $J = \mathrm{Paley}(17)$ in
$KG(29, 5)$ (`COVER_29_5` of `verify_kneser_covers.py`, where $u v \in E(J)$ iff $u - v$
is a quadratic non-residue mod $17$), the six classes
$\{0, 9, 1\}$, $\{3, 12, 4\}$, $\{6, 15, 7\}$, $\{10, 2, 11\}$, $\{13, 5, 14\}$, $\{16, 8\}$
partition $\mathbb{Z}_{17}$ into six cliques of $\mathrm{QR}_{17}$ (independent sets of $J$,
as every difference within a class lies in $\{1, 8, 9\} \subset \mathrm{QR}_{17}$), proving
$\chi(J) = 6$ and giving $n \ge 29\lfloor k/5\rfloor + 6(k \bmod 5)$. $\square$

---

### 5. Proof of Claim 5 (Cyclic-Translate Kneser Certificates)

For any $k$-subset $S \subset \mathbb{Z}_n$ whose cyclic translates
$A_j := S + j \pmod{n}$ ($j \in \mathbb{Z}_n$) are pairwise distinct, the induced subgraph
$J_S$ of $KG(n, k)$ on $\{A_0, \dots, A_{n-1}\}$ is the circulant graph on $\mathbb{Z}_n$
in which $i$ and $j$ are adjacent iff $(j - i) \bmod n \notin S - S$. By the uniform-law
bound (1) on $J_S$,
$$2^{\Delta(KG(n, k))} \ge 2^{\Delta(J_S)} \ge \frac{n}{\alpha(J_S)\,\omega(J_S)}.$$
Because $J_S$ is vertex-transitive, exact values of $\alpha(J_S) = \omega(\bar J_S)$ and
$\omega(J_S)$ are certified by exhaustive branch-and-bound anchored at vertex $0$ (using
exact integer bitmasks and exact `fractions.Fraction` arithmetic in
`code/verify_splitting_deficit_audit.py`). The summary table below compares our exact
certified lower bounds and our new universal upper bound from Claim 2 against prior
attempts (all printed decimal lower bounds are rounded *down*, and decimal upper bounds
are rounded *up*):

| Graph | Witness $S \subset \mathbb{Z}_n$ | $(\alpha, \omega)$ | Prior LB (`gemini-b1` / `codex-sched.`) | **New LB on $2^{\Delta}$** | **New UB** (Old UB) | Exact $\chi(J_S)$ |
|---|---|---|---|---|---|---|
| $KG(11, 3)$ | $\{0, 1, 3\}$ | $(4, 2)$ | $4/3$ / $4/3$ | **$11/8 = 1.375$** | **$2$** ($3$) | — |
| $KG(13, 3)$ | $\{0, 1, 4\}$ (Paley 13) | $(3, 3)$ | $4/3$ / $13/9$ | $13/9 > 1.444444$ | **$13/6 < 2.166667$** ($3$) | — |
| $KG(18, 3)$ | $\{0, 1, 4\}$ | $(3, 4)$ | $4/3$ / $13/9$ | **$3/2 = 1.5$** | **$7/3 < 2.333334$** ($3$) | — |
| $KG(19, 3)$ | $\{0, 1, 8\}$ | $(3, 4)$ | $4/3$ / $13/9$ | **$19/12 > 1.583333$** | **$7/3 < 2.333334$** ($3$) | $7$ |
| $KG(12, 4)$ | $\{0, 1, 5, 6\}$ | $(4, 2)$ | $11/8$ / $11/8$ | **$3/2 = 1.5$** | **$2$** ($3$) | — |
| $KG(13, 4)$ | $\{0, 2, 6, 9\}$ ($C_{13}(1, 5)$) | $(4, 2)$ | $11/8$ / $11/8$ | **$13/8 = 1.625$** | **$17/8 = 2.125$** ($13/4$) | — |
| $KG(21, 4)$ | $\{0, 1, 3, 8\}$ | $(4, 3)$ | $11/8$ / $5/3$ | **$7/4 = 1.75$** | **$21/8 = 2.625$** ($4$) | $6$ |
| $KG(31, 4)$ | $\{0, 1, 5, 25\}$ | $(4, 4)$ | $11/8$ / $5/3$ | **$31/16 = 1.9375$** | **$13/4 = 3.25$** ($4$) | $8$ |
| $KG(29, 5)$ | Paley(17) (`COVER_29_5`) | $(3, 3)$ | $7/5$ / $17/9$ | $17/9 > 1.888888$ | **$3$** ($5$) | $6$ |
| $KG(40, 5)$ | $\{0, 3, 6, 10, 24\}$ | $(5, 4)$ | $7/5$ / $17/9$ | **$2$ ($\ge 1$ bit)** | **$4$** ($5$) | $8$ |
| $KG(41, 6)$ | $\{0, 1, 10, 16, 18, 37\}$ | $(10, 2)$ | $17/12$ / $17/9^*$ | **$41/20 = 2.05$ ($> 1.0356$ bits)** | **$7/2 = 3.5$** ($6$) | $5$ |

*Note on $KG(41, 6)$:* Under `2026-12-13-codex-scheduled.md`'s original lifting formula
$29\lfloor k/5\rfloor + 17(k \bmod 5)$, the $17/9$ bound only kicked in at $n \ge 46$ for
$k = 6$ (and at $n \ge 35$ under our tightened Claim 4). Note also the algebraic structure
of the strongest witnesses: $\{0, 1, 8\} \subset \mathbb{Z}_{19}$ has
$S - S \setminus \{0\} = \pm\langle 7 \rangle$; $\{0, 1, 5, 25\} = \{0\} \cup \langle 5 \rangle \subset \mathbb{Z}_{31}$;
and $\{0, 1, 10, 16, 18, 37\} = \{0\} \cup \langle 10 \rangle \subset \mathbb{Z}_{41}$
(triangle-free with exact chromatic number $5 = \lceil 41/10 \rceil$). Applying Claim 4 with
the explicitly verified colorings in `code/verify_splitting_deficit_audit.py` gives the
stated lifted lower bounds for $k \ge 5$ and $k \ge 6$. $\square$

---

### 6. Proof of Claim 6 (Co-Normal Power Lower Bound)

Let $\{A_u : u \in V(G)\} \subseteq \binom{[n_0]}{k_0}$ be pairwise distinct $k_0$-subsets
realizing $G$ as an induced subgraph of $KG(n_0, k_0)$ ($k_0 \ge 1$). For any $r \ge 1$
and $\mathbf{u} = (u_1, \dots, u_r) \in V(G)^r$, define
$$A_{\mathbf{u}} := A_{u_1} \times \dots \times A_{u_r} \subseteq [n_0]^r.$$
Each $A_{\mathbf{u}}$ has cardinality $k_0^r$; since each $A_u$ is nonempty,
$A_{\mathbf{u}} = A_{\mathbf{v}} \iff \mathbf{u} = \mathbf{v}$, so the $|V(G)|^r$ sets
are pairwise distinct. Moreover,
$$A_{\mathbf{u}} \cap A_{\mathbf{v}} = \prod_{j=1}^r (A_{u_j} \cap A_{v_j}) = \emptyset \iff \exists j \in [r] \text{ with } A_{u_j} \cap A_{v_j} = \emptyset \iff \exists j \in [r] \text{ with } u_j v_j \in E(G).$$
Equivalently, $\mathbf{u}$ and $\mathbf{v}$ are non-adjacent in the induced subgraph
$G^{*r} \hookrightarrow KG(n_0^r, k_0^r)$ iff for every $j$, either $u_j = v_j$ or
$u_j v_j \in E(\bar G)$, meaning $\overline{G^{*r}} = \bar G^{\boxtimes r}$ (the $r$-fold
strong product of $\bar G$). Now:
- If $K$ is a clique of $\bar G^{\boxtimes r}$, each coordinate projection $\pi_j(K)$ is a
  clique of $\bar G$, so $|K| \le \prod_{j=1}^r |\pi_j(K)| \le \omega(\bar G)^r = \alpha(G)^r$;
  hence $\alpha(G^{*r}) = \omega(\bar G^{\boxtimes r}) = \alpha(G)^r$.
- By Lovász's sandwich theorem and multiplicativity of $\vartheta$ under strong products
  (Lovász 1979, Theorems 3 and 7),
  $$\omega(G^{*r}) = \alpha(\bar G^{\boxtimes r}) \le \vartheta(\bar G^{\boxtimes r}) = \vartheta(\bar G)^r.$$
Applying the uniform-law bound (1) to $G^{*r} \hookrightarrow KG(n_0^r, k_0^r)$ yields
$$2^{\Delta(KG(n_0^r, k_0^r))} \ge \frac{|V(G)|^r}{\alpha(G^{*r})\,\omega(G^{*r})} \ge \left(\frac{|V(G)|}{\alpha(G)\,\vartheta(\bar G)}\right)^r.$$
By Lovász (1979, Theorem 8), any vertex-transitive graph $G$ satisfies
$\vartheta(G)\vartheta(\bar G) = |V(G)|$; hence any self-complementary vertex-transitive
graph has $\vartheta(\bar G) = \sqrt{|V(G)|}$. Instantiating on $C_5 \hookrightarrow KG(5, 2)$
($|V| = 5, \alpha = 2, \vartheta = \sqrt{5}$) and
$\mathrm{Paley}(17) \hookrightarrow KG(29, 5)$ ($|V| = 17, \alpha = 3, \vartheta = \sqrt{17}$)
gives the displayed explicit polynomial lower bounds in $s = k = 2^r$ and $s = k = 5^r$
(since $5^r/2^r > 2^r$ and $29^r/5^r > 5^r$). $\square$

---

## Publication Triage (*IEEE T-IT* Rubric)

We evaluate both `2026-12-13-codex-scheduled.md` standalone and the combined research
package across all four attempts (`2026-12-12-codex-new-r1-g.md`, `2026-12-12-gemini-b1.md`,
`2026-12-13-codex-scheduled.md`, and this audit/sharpening) against the four-axis *IEEE
Transactions on Information Theory* editorial bar (`paper/MANUSCRIPT_STANDARDS.md`).

### Scores (1–5 scale)

| Axis | `2026-12-13-codex-scheduled.md` alone | Combined package (all 4 attempts) |
|---|---|---|
| **Correctness & Rigor** | **4/5** (proofs and certificates valid; 3 minor `$ ar$` typos; no Lean 4 formalization) | **4/5** (all analytic proofs & exact-rational checks airtight; blocks on Lean 4 formalization gate §1.6 to reach 5/5) |
| **Originality & Novelty** | **3/5** (color-class padding extends Füredi–Kantor 2018 to joint $(n, k)$ budget; upper bounds elementary) | **3/5** (solid Note-level novelty: joint $(n, k)$ Kneser asymptotics, threshold half-bound, cyclic-translate & co-normal bounds, odd-cycle concave envelope, $h$-perfect maximizers) |
| **Significance & Scope** | **3/5** (resolves leading order of $\Delta(KG(n, k))$ up to $\log_2\log_2 s + O(1)$, but main odd-cycle problem already solved in 2000–2001) | **3/5** (cohesive quantitative picture of splitting deficits beyond perfection, but $\Theta(\log s)$ multiplicative gap and exact $\Delta(KG(n, 3))$ for $n \ge 9$ remain open) |
| **Clarity & Exposition** | **3/5** (concise, minor `$ ar$` corruptions and uncontextualized FKS / Chan–Lau weighted bound) | **4/5** (clean, self-contained proofs with sharp tables and clear structure) |

### Strongest Case for Rejection

1. **The originally posed problem was already solved in 2000–2001.** Both $\Delta(C_{2k+1}) = \log_2\frac{2k+1}{2k}$
   and $\delta^* = 0$ follow immediately from Simonyi (2000, 2001) and Gerke–McDiarmid
   (2001), so any preprint must stand entirely on the secondary Kneser-graph and
   distributional-geometry theorems.
2. **Modular combination of known combinatorial machinery with an unresolved $\Theta(\log s)$ gap.**
   The asymptotic Kneser lower bound imports Frieze–Reed (1995) and Bollobás (1988) as
   probabilistic black boxes and extends the Füredi–Kantor (2018) Kneser-rank method via a
   short color-class padding trick, while the $k - 1 + 1/k$ upper bound invokes the
   Füredi–Kahn–Seymour (1993) / Chan–Lau (2012) fractional-matching gap. A tough referee
   could argue that the asymptotic separation still leaves a $\Theta(\log s)$ multiplicative
   gap in $2^{\Delta(KG(n, k))}$—and does not even determine the exact value of
   $\Delta(KG(9, 3))$ or resolve whether $\sup_n 2^{\Delta(KG(n, k))} \le (k + 1)/2$ for
   $k \ge 3$—placing the contribution below *IEEE T-IT* Full Paper depth.
3. **Unmet Lean 4 formalization gate.** The problem currently has `lean_status: pending`
   with zero Lean 4 formalization, which strictly blocks opening `paper/<slug>/` under §1.6
   of `paper/MANUSCRIPT_STANDARDS.md`.

### Recommendation

- **For `2026-12-13-codex-scheduled.md` as-is:** **`Hold / Do Not Paper`** (superseded on
  both upper and finite lower bounds by the sharpenings here, and unformalized in Lean 4).
- **For the unified package (Claims 2–6 here + Claim 2 of `2026-12-13-codex-scheduled.md` +
  the odd-cycle concave envelope and $h$-perfect maximizer characterization of
  `2026-12-12-codex-new-r1-g.md` and `2026-12-12-gemini-b1.md`):** **`Note Preprint` (only
  after completing Lean 4 formalization; `Hold / Do Not Paper` until then).** Do **not**
  pursue a Full Paper unless a new breakthrough closes the $\Theta(\log s)$ gap or
  resolves the weighted intersecting-family bound $(k + 1)/2$ for $k \ge 3$. If the
  deterministic core (Simonyi/antiblocking characterization, Claim 2 upper bounds, Claim 3
  uniform-law identity, Claim 4 lifting, Claim 6 co-normal power reduction, odd-cycle
  concave envelope, and $h$-perfect maximizer characterization) is formalized in Lean 4
  with exact-arithmetic certification for the finite cyclic certificates and explicit
  citations to Frieze–Reed (1995) and Bollobás (1988), the combined result comfortably meets
  the **`Note Preprint`** bar (`5/3/3/4`).

---

## Verification

Both the existing checker and our independent pure-standard-library audit script were run
from the repository root:

```sh
python3 attempts/graph-entropy-splitting-deficit/code/verify_kneser_covers.py
python3 attempts/graph-entropy-splitting-deficit/code/verify_splitting_deficit_audit.py
```

**Observed outputs (all assertions passed, zero external dependencies in the audit script):**
- `verify_kneser_covers.py` passed all 3 Paley certificates (`KG(13,3) >= 13/9`,
  `KG(21,4) >= 5/3`, `KG(29,5) >= 17/9`).
- `verify_splitting_deficit_audit.py` independently re-verified:
  1. All 3 Paley covers via direct bitmask clique-number search (confirming $\alpha = \omega = 3$)
     and the exact proper $6$-coloring of $\mathrm{Paley}(17)$ plus explicit lifted
     embeddings for $k = 5, \dots, 11$ with ground-set size $29\lfloor k/5\rfloor + 6(k \bmod 5)$.
  2. All 10 cyclic-translate certificates ($k = 3, 4, 5, 6$), confirming exact distinctness,
     exact circulant adjacency, exact $(\alpha, \omega)$ via vertex-transitive branch-and-bound,
     exact optimal proper colorings ($\chi = \lceil n/\alpha\rceil$) for $n \in \{19, 21, 31, 40, 41\}$,
     and strict inequalities $\mathrm{LB} \le \mathrm{UB}_{\text{new}} < \mathrm{UB}_{\text{old}}$
     using `fractions.Fraction`.
  3. Exact co-normal power embedding $C_5^{*2} \hookrightarrow KG(25, 4)$ ($\alpha = 4, \omega = 5$)
     and integer bounds for $C_5^{*3}$ ($\ge 125/88$) and $\mathrm{Paley}(17)^{*3}$ ($\ge 4913/1890$).
  4. The $C_5$ non-concavity witness from `2026-12-12-codex-new-r1-g.md`
     ($F(p) \le \log_2(9/8) \approx 0.169925 < \frac{2}{3}F(q) \approx 0.207519$),
     the uniform-law bound $1 \le \frac{n}{k\lfloor n/k\rfloor} < 3/2$ for $1 \le k \le 24$,
     and the diagonal halving $U(k^2, k) = (k+1)/2$ for $2 \le k \le 49$.

*Scope of computation:* Claims 1–4 and 6 are proved analytically; Claim 5 uses exact
integer bitmask and rational (`fractions.Fraction`) arithmetic with zero floating-point
dependence.

## Dead ends

1. **Attempting to prove $2^{\Delta(KG(n, k))} \le \frac{k + 1}{2}$ for all $n \ge 2k$ via
   Chan–Lau's unweighted intersecting-family charging or Berman's $\sum y_f^2$ local search.**
   - In the *unweighted* setting ($y = \mathbf{1} / \nu(H)$), Chan–Lau (2012, §4.1) proves
     $\sum_{e \in E} x_e \le \frac{k+1}{2}\nu(H)$ for $x \in Q(H)$ by fixing a maximum
     matching $M^*$ and noting that for each $f \in M^*$, the sets $E_1(f)$ hitting *only*
     $f$ form an intersecting family (else $f$ could be swapped for two disjoint sets),
     giving $\sum_{e \in E_1} x_e \le |M^*|$ and combining with
     $\sum_{e \in E_1} x_e + 2\sum_{e \in E_{\ge 2}} x_e \le k|M^*|$.
   - For arbitrary weights $y \in Q(\bar H)$, two obstructions arise: (i) $E_1(f)$ need not
     be intersecting—only $\{e \in E_1(f) : y_e > y_f / 2\}$ is intersecting; and (ii) for
     $e \in E_{\ge 2}$ hitting $f_1, f_2 \in M^*$ with $y_{f_1} \gg y_{f_2}$, $y_e$ can equal
     $y_{f_1}$, which is not bounded by $\frac{1}{2}(y_{f_1} + y_{f_2})$. Switching to a
     $\sum y_f^2$-optimal matching $M^*$ yields $y_e \le \frac{1}{2} y_{f_{\max}(e)} + \frac{1}{2}\sum_{f \in N_{M^*}(e)} y_f$,
     but the first term sums over $S(f) = \{e : f_{\max}(e) = f\}$, which can contain
     disjoint sets hitting other lighter edges of $M^*$, reverting the total bound back to $k$.
     Whether $\sup_{n} 2^{\Delta(KG(n, k))} \le \frac{k + 1}{2}$ holds for $k \ge 3$ remains
     open (our Claim 2 proves it for all $n \le k^2 + k$, and proves $k - 1 + 1/k$ for all $n$).
2. **Attempting lower-rank Kneser embeddings of small Ramsey graphs.** Using HiGHS MILP
   edge-clique cover formulations, we tested embedding $C_{13}(1, 5)$ (unique $R(3, 5)$
   graph, ratio $13/8$) and the Clebsch graph ($16$ vertices, triangle-free, ratio $8/5$) at
   rank $k = 3$, as well as $\mathrm{Paley}(17)$ (ratio $17/9$) and $\mathrm{Paley}(17) \setminus \{0\}$
   (ratio $16/9$) at rank $k = 4$, and $\mathrm{Paley}(17)$ minus any $3$-vertex set
   (ratio $14/9$) at rank $k = 3$. Every one of these instances was certified **infeasible**
   by MILP (proving those graphs cannot lower the rank barrier; $C_{13}(1, 5)$ first embeds
   at $k = 4, n = 13$ via the cyclic translate $\{0, 2, 6, 9\}$).

## References

- **Prior attempts consulted:**
  - `attempts/graph-entropy-splitting-deficit/2026-12-12-codex-new-r1-g.md`
  - `attempts/graph-entropy-splitting-deficit/2026-12-12-gemini-b1.md`
  - `attempts/graph-entropy-splitting-deficit/2026-12-13-codex-scheduled.md`
  - `attempts/graph-entropy-splitting-deficit/code/verify_kneser_covers.py`
- **Primary literature checked (via web indexes / author & journal records):**
  - I. Csiszár, J. Körner, L. Lovász, K. Marton, and G. Simonyi, "Entropy splitting for
    antiblocking corners and perfect graphs," *Combinatorica*, vol. 10, no. 1, pp. 27–40, 1990.
  - G. Simonyi, "Perfection, imperfection, and graph entropy," *Electron. Notes Discrete Math.*,
    vol. 5, pp. 278–280, 2000; and "Perfect graphs and graph entropy. An updated survey,"
    in *Perfect Graphs*, Wiley, pp. 293–328, 2001, Theorem 6 ($\Delta(G) = \log_2\mathrm{imp}(G)$).
  - S. Gerke and C. McDiarmid, "Graph imperfection," *J. Combin. Theory Ser. B*, vol. 83,
    no. 1, pp. 58–78, 2001, Proposition 3.2 ($\mathrm{imp}(H) = n/(n-1)$ for minimal
    imperfect graphs of order $n$); and "Graph imperfection II," *J. Combin. Theory Ser. B*,
    vol. 83, no. 1, pp. 79–101, 2001.
  - S. Coulonges, A. Pêcher, and A. K. Wagler, "Characterizing and bounding the imperfection
    ratio for some classes of graphs," *Math. Program.*, vol. 118, pp. 37–46, 2009.
  - Z. Füredi, J. Kahn, and P. D. Seymour, "On the fractional matching polytope of a
    hypergraph," *Combinatorica*, vol. 13, no. 2, pp. 167–180, 1993.
  - Y. H. Chan and L. C. Lau, "On linear and semidefinite programming relaxations for
    hypergraph matching," *Math. Program.*, vol. 135, pp. 123–148, 2012 (SODA 2010).
  - A. Frieze and B. Reed, "Covering the edges of a random graph by cliques," *Combinatorica*,
    vol. 15, no. 4, pp. 489–497, 1995, Theorem 1.
  - B. Bollobás, "The chromatic number of random graphs," *Combinatorica*, vol. 8, no. 1,
    pp. 49–55, 1988.
  - Z. Füredi and I. Kántor, "Kneser ranks of random graphs and minimum difference
    representations," *SIAM J. Discrete Math.*, vol. 32, no. 2, pp. 1016–1028, 2018 (arXiv:1701.08292).
  - L. Lovász, "On the Shannon capacity of a graph," *IEEE Trans. Inf. Theory*, vol. 25,
    no. 1, pp. 1–7, Jan. 1979, Theorems 3, 7, and 8.
  - P. Erdős, C. Ko, and R. Rado, "Intersection theorems for systems of finite sets,"
    *Quart. J. Math. Oxford Ser. (2)*, vol. 12, pp. 313–320, 1961.
- **Novelty search record:** Searched web indexes for `"imperfection ratio" "Kneser"`,
  `"imperfection ratio" "claw-free"`, `"QSTAB" "k-uniform" "integrality gap"`,
  `"Chan" "Lau" "intersecting family" "weighted"`, `"Füredi" "Kahn" "Seymour" "uniform" "weighted"`,
  `"Füredi" "Kantor" "Kneser ranks"`, `"Coulonges" "Pêcher" "Wagler" "imperfection ratio"`,
  and `"graph entropy" "splitting" "imperfection ratio" 2022..2026`. While the $k - 1 + 1/k$
  fractional-matching integrality gap is classical (Füredi–Kahn–Seymour 1993; Chan–Lau 2012),
  we found no prior appearance of the combined Kneser threshold upper bound
  $\max(n/(2k), (1+s)/2)$ (giving $(k+1)/2$ on $n \le k^2 + k$), the cyclic-translate finite
  lower bounds breaking $1$ bit at $KG(40, 5)$ and $KG(41, 6)$, the color-class lifting
  lemma, or the co-normal power lower bound for $\Delta(KG(n, k))$.
