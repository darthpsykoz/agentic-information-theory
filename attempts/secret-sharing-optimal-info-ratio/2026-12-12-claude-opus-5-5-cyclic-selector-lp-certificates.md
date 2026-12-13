---
problem: secret-sharing-optimal-info-ratio
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

I generalized Williamson's matching selectors to a cyclic family $\mathcal C(m,D)$: $m$ data pairs and one
selector for each shift in $D$. For several members I computed the exact Shannon-LP optimum, using a
symmetry-reduced LP, and certified each value with a rational dual certificate checked in exact arithmetic.
These certified values are rigorous lower bounds on $\sigma$ for the specific structures. The main finding
concerns two selectors whose matchings form one alternating $2m$-cycle. There the Shannon bound climbs
toward the trivial upper bound $2$: $3/2,\ 11/6,\ 31/16,\ 1.98333$ for $m=2,\dots,5$. The data shares stay
near $2$ even when the helpers may be arbitrarily large: $9/5,\ 21/11,\ 696/353$ for $m=3,4,5$.

So the factor-two "helper absorption" seen in Williamson's family, the facet
$\bar H_{\rm data}+\bar H_{\rm helper}\ge k+1$ in
`2026-12-05-gemini-4-neon-single-helper-total-share-bound.md`, is not a property of selectors in general.
Still, no member I computed beats Williamson's line $n/6+1/2$ by more than $1/60$. I found no evidence that
cyclic selector variants improve the linear constant. The superlinear question is untouched.

## Approach

Research priority 1, the superlinear statement itself, is out of reach for Shannon methods: Csirmaz's ceiling,
plus the bounded-arity ceilings in `2026-12-03-codex-wave-secret-sharing.md` and
`2026-12-12-codex-serial-r1.md`. So I asked a narrower question. Within selector structures, what decides how
many charges a data share can absorb? Williamson's $\Gamma_k$ has $k$ selectors but gives only $(k+1)/2$,
because large helpers can take half the load. If selectors arranged on longer cycles defeated this absorption,
one might hope for a better linear constant than $1/6$.

I tested this with exact Shannon LPs. Each structure is invariant under the translations
$X_i\mapsto X_{i+1}$, $Y_i\mapsto Y_{i+1}$ and under the reflection $X_i\leftrightarrow Y_{-i}$. Both fix every
selector. The LP is convex and invariant under this group, so averaging over it is exact, not a relaxation.
That makes $n\le 13$ cheap. The full LP took more than 5 minutes for $\Gamma_4$; the reduced LP takes 1 s.

**Definition.** Let $m\ge2$ and $D\subseteq\mathbb Z_m$. The structure $\mathcal C(m,D)$ has:

- data participants $X_i,Y_i$ for $i\in\mathbb Z_m$;
- one helper $h_s$ for each $s\in D$;
- $A$ qualified iff, for some $s\in D$, $h_s\in A$ and $A$ meets every edge $\{Y_i,X_{i+s}\}$ of $M_s$.

Then $n=2m+|D|$ and $\Gamma_k=\mathcal C(k,\mathbb Z_k)$. Write $\mathcal C_m:=\mathcal C(m,\{0,1\})$. Its two
matchings form a single alternating $2m$-cycle $X_0Y_0X_1Y_1\cdots$. Note that $\mathcal C_2=\Gamma_2$.

## Claims

1. **[proved — exact finite computation, rational dual certificates]** Every perfect scheme satisfies the bounds
   below. Columns:
   - "$\sigma\ge$" is the Shannon-LP optimum of $\max_p H(p)/H(S)$.
   - "data $\ge$ (any helpers)" is the Shannon-LP optimum of the maximum *data* share with **no** constraint on
     helper shares. Its certificate uses no helper-cap row.

   | structure | $n$ | $\sigma\ge$ | data $\ge$ (any helpers) | $n/6+1/2$ |
   |---|---|---|---|---|
   | $\mathcal C_2=\Gamma_2$ | 6 | $3/2$ | $3/2$ | $1.5$ |
   | $\mathcal C_3$ | 8 | $11/6$ | $9/5$ | $1.833$ |
   | $\mathcal C_4$ | 10 | $31/16$ | $21/11$ | $2.167$ |
   | $\mathcal C_5$ | 12 | $1.98333332$ (LP value $119/60$) | $696/353\approx1.97167$ | $2.5$ |
   | $\Gamma_3$ | 9 | $2$ | $2$ | $2$ |
   | $\mathcal C(4,\{0,1,2\})$ | 11 | $47/20$ | $37/16$ | $2.333$ |
   | $\mathcal C(5,\{0,1,2\})$ | 13 | $2.59494608$ | — | $2.667$ |
   | $\Gamma_4$ | 12 | $5/2$ | — | $2.5$ |

   Two entries have no exact dual: $\mathcal C_5$ and $\mathcal C(5,\{0,1,2\})$. There the rounded dual had
   reduced costs of order $-2\cdot10^{-10}$. The stated bound is the rigorously repaired value, which is
   slightly below the floating LP value (see Details).

2. **[proved]** $\sigma(\mathcal C(m,D))\le|D|$. This is the direct edge-mask scheme of
   `2026-12-02-codex-open-quantum.md`: the matchings $M_s$ for distinct shifts are edge-disjoint, each data
   share is $|D|$ bits, and each helper is 1 bit. Consequences:
   - $1.98333\le\sigma(\mathcal C_5)\le2$ and $1.9375\le\sigma(\mathcal C_4)\le 2$;
   - for these two-selector cycles the Shannon bound is within $1/60$ of the truth;
   - $\Gamma_4$ is Shannon-tight at Williamson's $(k+1)/2$, confirming the orbit-LP report of the 2026-12-05
     attempt.

3. **[heuristic]** *(No helper absorption on long cycles.)*
   - On $\Gamma_k$ the Shannon Pareto frontier lets helpers of size $(k+1)/2$ cut the data share from $k$ to
     $(k+1)/2$ (2026-12-05 attempt, Claim 2).
   - On $\mathcal C_m$ with $m\ge3$, arbitrarily large helpers cut the data bound only from $2$ to $9/5$,
     $21/11$, $696/353$. The deficits $1/5,\ 1/11,\ 0.0283$ fall roughly geometrically.
   - Conjecture: $\sigma(\mathcal C_m)\to2$, and data-only bounds $\to2$, as $m\to\infty$.
   - So the "half the selectors" loss in Williamson's family comes from the density of the full
     factorization ($m=|D|$), not from selectors as such.

4. **[heuristic]** *(No better constant from cyclic selectors at these sizes.)*
   - Only $\mathcal C(4,\{0,1,2\})$ lies above the line $n/6+1/2$, which Williamson's family attains at
     $n=3k$. It is above by $47/20-7/3=1/60$.
   - $\mathcal C_3$ and $\Gamma_3$ lie on the line; the other cases lie below.
   - Within $\mathcal C(m,D)$, raising $m/|D|$ moves the Shannon value toward $|D|$ but costs $2$ participants
     per data pair. At these sizes this exchange does not beat slope $1/6$.
   - Extrapolating to large $g=|D|$ from $g\le4$ is not justified, so this is evidence only.

## Details

**Claim 1, certificate method** (`code/exact_certificate.py`).

*Primal LP* (`code/orbit_selector_lp.py`):
- variables: one entropy per orbit of subsets of {secret, participants}, plus the objective variable $t$;
- every elemental Shannon inequality, mapped to orbits and deduplicated;
- $H(S)=1$;
- for each coalition orbit, the exact equality $H(AS)-H(A)\in\{0,1\}$, according to whether $A$ is qualified;
- $H(p)\le t$ for every participant $p$ (data participants only in the "data" objective; there helpers get the
  non-binding cap $H(h)\le 1000$).

*Why averaging is exact.* Any feasible polymatroid averages over the group to an orbit-feasible point whose
maximum singleton is no larger. Hence the orbit-LP optimum equals the full-LP optimum. As cross-checks, the
orbit LP reproduces the independent full LPs (`code/selector_lp.py`) for $\mathcal C_2,\mathcal C_3,\mathcal C_4$,
$\Gamma_3$ and $\mathcal C(4,\{0,1,2\})$.

*Certificate.* HiGHS dual values are rationalized: $u\le0$ on the $\le$ rows and $w$ free on the equalities.
The reduced costs $c-A_{\rm ub}^\top u-A_{\rm eq}^\top w$ are then evaluated exactly in `Fraction`
arithmetic. If all are $\ge0$, weak duality gives $t\ge u^\top b_{\rm ub}+w^\top b_{\rm eq}$; this is the bound
printed as "exact dual certificate".

*Repair step.* If some reduced cost $r_j<0$, bound the variable using subadditivity and $H(S)=1$:
$x_j=H(A_j)\le a_jt+h_j\beta+[S\in A_j]$. Then solve the resulting inequality for $t$. This is the "repaired
rigorous bound" for $\mathcal C_5$ and $\mathcal C(5,\{0,1,2\})$.

*Data-only rows.* For these the script also checks that no helper-cap row carries a nonzero multiplier. So
those bounds hold with **no** constraint on helper size.

*Soundness.* Shannon inequalities hold for every finite scheme, so each certified number bounds $\sigma$ of
that structure from below.

*Group check.* The reflection sends the edge $(Y_i,X_{i+s})$ to $(X_{-i},Y_{-i-s})$, which is the edge
$(Y_j,X_{j+s})$ with $j=-i-s$. The translation obviously fixes each $M_s$. Helpers are fixed by both.

**Claim 2.** For $s\ne t$ the matchings $M_s,M_t$ share no edge, so the argument of the 2026-12-02 attempt
applies verbatim:
- each edge of each $M_s$ gets an independent mask bit, copied to both endpoints;
- $h_s$ gets $S\oplus\bigoplus_{e\in M_s}$ mask$_e$.

**Claims 3–4.** These read the table. The deficit ratios $(1/5)/(1/11)=2.2$ and $(1/11)/0.0283=3.2$ are the
basis for "roughly geometric". I launched an $m=6$ run (15 variables, 12-element group) but stopped it
unfinished when the budget ran out; see Verification.

## Verification

- Reproduce the table with `python3 attempts/secret-sharing-optimal-info-ratio/code/exact_certificate.py m s1,s2,.. [max|data:1000] [denominator]`.
- The exact parameters and output are in `code/exact_certificate.log`. In that log, each
  "helper-cap rows used: False" line is printed *before* the result line it belongs to.
- The full, unreduced LPs are in `code/selector_lp.py`:
  - `python3 selector_lp.py 2 3 4` for $\mathcal C_m$;
  - `python3 selector_lp.py cyclic 4 0,1,2` for $\mathcal C(4,\{0,1,2\})$, value $2.35$.
- Every run takes at most a few seconds, except $\mathcal C(5,\{0,1,2\})$, which takes about 10 s.
- $\mathcal C_6$ was attempted through the shared slot wrapper and stopped unfinished after about 5 minutes,
  so there is no $m=6$ value.
- No Lean artefact. Each certificate combines thousands of elemental inequalities. A Lean check is possible in
  principle, as a finite LP certificate, but would add nothing to the open `Statement`: all bounds here are
  $O(1)$ for fixed structures.

## Dead ends

- **Masked edge keys for a linear $\Gamma_k$ scheme** (`code/masked_edge_key_search.py`). This tries to beat
  the edge-key barrier of Claim 5 in `2026-12-07-claude-opus-5-5-gamma3-linear-lp.md`. The design:
  - give helper $h_s$ a 2-dim randomness space $G_s$, or 1-dim at $k=2$;
  - let the two endpoints of an $M_s$ edge hold the same key modulo $G_s$;
  - impose random linear relations at each data node to reach the target dimension.

  Reconstruction then holds by construction. At $k=2$ ($d=2$, helper $=2+1$, data $=3$, $\mathbb F_{101}$,
  seeds 1–3) every instance violates privacy on exactly 8 coalitions:
  - $\{X_i,Y_j,h_s\}$ for the 4 edges $\{X_i,Y_j\}$ of $M_s$, leaking 1 of 2 secret dimensions;
  - $\{p,h_0,h_1\}$ for each data node $p$, leaking everything.

  The randomness space is only 6-dimensional. That is far below the 8 dimensions of the known $\mathbb F_{17}$
  scheme, so the node relations are too strong. **[heuristic]** obstruction: forcing every data node's endpoint
  spaces into one share-sized space makes the edge keys plus the helper spaces span too little randomness. I
  did not go on to $k=3$.
- **Pairing selectors to upper-bound $\sigma(\Gamma_k)$.** The plan: write $\Gamma_k$ as an OR of two-selector
  sub-structures, with independent schemes sharing the same secret, hoping for ratio $3/2$ per pair, i.e.
  $\sigma(\Gamma_k)\lesssim3k/4$. Claim 1 kills this. When $s-t$ is a unit mod $k$, the pair $\{M_s,M_t\}$ is a
  single $2k$-cycle, and its two-selector sub-structure $\mathcal C_k$ already needs nearly $2$ per data share.
  Pairing then saves essentially nothing over the direct scheme.

## References

- Prior attempts read in full:
  - `2026-12-02-codex-open-quantum.md` (direct scheme);
  - `2026-12-03-codex-attack-secret-sharing.md`;
  - `2026-12-03-codex-wave-secret-sharing.md` (fixed-arity ceilings);
  - `2026-12-05-gemini-4-neon-single-helper-total-share-bound.md` (Pareto facet, $\sigma(\Gamma_2)=3/2$);
  - `2026-12-06-claude-opus-5-5-independent-gamma-k-check.md`;
  - `2026-12-07-claude-opus-5-5-gamma3-linear-lp.md`;
  - `2026-12-07-codex-scheduled.md` (fractional packing $a_X+\sum p_sH(B_s)\ge(1+L)\eta$, which gives only
    $3/2$ for $\mathcal C_m$);
  - `2026-12-12-codex-serial-r1.md`.
- C. Williamson, "Secret sharing at the Shannon ceiling," arXiv:2608.17047v1, 2026. [arXiv](https://arxiv.org/pdf/2608.17047)
- L. Csirmaz, "The size of a share must be large," *J. Cryptology* 10(4), 1997.
- Novelty check:
  - I ran a web search for "secret sharing matching selector access structure Shannon linear programming lower
    bound two selectors cycle helpers". It returned Williamson's preprint and general lower-bound literature;
    nothing on two-selector cycles or cyclic selector families.
  - The prior attempts compute LPs only for $\Gamma_k$ and for complete-graph or $K_{3,3}$ variants (2026-12-05
    dead ends). None treats $\mathcal C(m,D)$ with $m>|D|$, data-only bounds with unconstrained helpers, or exact
    rational certificates.
  - I claim novelty only for these specific certified values and the observation in Claim 3.
