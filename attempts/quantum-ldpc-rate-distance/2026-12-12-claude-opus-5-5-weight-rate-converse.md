---
problem: quantum-ldpc-rate-distance
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

Earlier attempts give an affirmative mathematical answer: constant-weight CSS codes reach
$1-2h(\delta)-\varepsilon$, with a weight $w(\delta,\varepsilon)$ that grows as the parameters
shrink. This attempt proves the matching converse for the weight. Every $w$-LDPC CSS code with
distance at least $2$ satisfies $wk+2n\le wn$, so its rate is at most $1-2/w$. The bound is
sharp: direct sums of the $[[w,w-2,2]]$ code meet it with equality. In particular, any weight that
works in the frozen `Statement` at $(\delta,\varepsilon)$ with $\varepsilon<1-2h(\delta)$ must
satisfy $w\ge 2/(2h(\delta)+\varepsilon)$. So $w(\delta,\varepsilon)\to\infty$ is unavoidable as
$\delta,\varepsilon\to0$. All of this is kernel-checked against the frozen predicate in
`InfoTheory.PaperProofs.QuantumLdpcWeightRateBound`.

## Approach

**Resolution attempt.** I re-read the problem, the frozen statement, and all seven prior attempts.

- The mathematical construction is
  [2026-12-02-codex-solve-first.md](2026-12-02-codex-solve-first.md), simplified in
  [2026-12-03-codex-attack-qldpc.md](2026-12-03-codex-attack-qldpc.md). It was reviewed with no
  gap found in
  [2026-12-06-claude-opus-5-5-review-css-gv-proof.md](2026-12-06-claude-opus-5-5-review-css-gv-proof.md).
- The CSS transport and block-mixing steps are Lean-verified
  ([2026-12-08-claude-opus-5-5-css-transport-lean.md](2026-12-08-claude-opus-5-5-css-transport-lean.md),
  [2026-12-08-codex-scheduled.md](2026-12-08-codex-scheduled.md)).

What blocks a formal `proof : Statement` is still the base family, as both December 8 attempts
record. For $\delta\to0$ the `Statement` itself yields constant-weight CSS codes with linear rate
and linear distance, so any Lean proof must contain a formalization of asymptotically good qLDPC
codes (Panteleev–Kalachev or quantum Tanner codes). That cannot be done in one session. I did not
re-attempt it.

**Fallback.** Nothing in the catalog or in the attempts addresses the *converse* side of the
quantifier "$\exists w$ depending on $(\delta,\varepsilon)$": how large must $w$ be? A sharp,
fully formal necessary condition fixes the shape of the problem from below. It also tests the
frozen predicate: the bound must fail if, for example, the distance clause were vacuous. The
argument is a covering count in each CSS sector, adjusted for degenerate weight-one stabilizers.

## Claims

1. **[proved]** *(Covering lemma.)* Let $s\subseteq\mathbb F_2^n$ be a set of vectors of weight at
   most $w$. Let $A,C\subseteq[n]$ be disjoint, and suppose:
   - $e_i\in\operatorname{span}s$ for every $i\in A$;
   - every $t\in C$ has some $v\in s$ with $v_t\ne0$.

   Then $\dim\operatorname{span}s=|A|+r$ for some $r$ with $|C|\le wr$.
   Lean: `cover_bound`.
2. **[proved]** *(Sharp rate bound.)* Suppose `ExistsQLDPCCSSCode n k d w` holds with $d\ge2$.
   - If $w\ge2$, then $wk+2n\le wn$, i.e. $k/n\le1-2/w$.
   - If $w\le1$, then $k=0$.

   Only the **row**-weight bound is used. Lean: `rank_sum_bound`, `mul_k_add_two_mul_le`,
   `k_eq_zero_of_weight_le_one`.
3. **[proved]** *(Sharpness.)* For even $w\ge2$ and every $t\ge1$, $t$ copies of the
   $[[w,w-2,2]]$ code ($H_X=H_Z=$ the all-ones row of length $w$) form a $w$-LDPC CSS code with
   $n=tw$, $k=t(w-2)$ and $d=2$. Each check has weight $w$ and each qubit lies in one check per
   sector. So $wk+2n=wn$ with equality.
4. **[proved]** *(Necessary weight in the frozen Statement.)* Let $\delta>0$ and
   $0<\varepsilon<1-2h(\delta)$. Suppose a constant $w$ satisfies the inner clause of
   `Statement` at $(\delta,\varepsilon)$: above every length cutoff there is a witness of
   `ExistsQLDPCCSSCode n k d w` with $k\ge(1-2h(\delta)-\varepsilon)n$ and $d\ge\delta n$. Then
   $$w\,(2h(\delta)+\varepsilon)\ \ge\ 2 .$$
   Hence, if `Statement` holds, the witness weights obey $w(\delta,\varepsilon)\ge2/(2h(\delta)+\varepsilon)$.
   As $\delta\to0$ this is $\gtrsim 1/(\delta\log_2(1/\delta))$, so no single $w$ works for all
   $\delta$. Lean: `weight_lower_bound`, `statement_weight_lower_bound`.
5. **[conjectural]** For CSS LDPC codes with *linear* distance, the redundancy must be strictly
   larger, $1-R\ge(2+c)/w$ for an absolute $c>0$ once $w$ is large. The classical analogue is
   true with $1-R\ge 3/(w+2)-o(1)$: weight-$\le2$ columns form a graph, and a graph with too many
   edges has an $O(\log n)$ cycle. The quantum transfer is blocked by degeneracy; see Dead ends.

## Details

**Claim 1.** Let $E=\{e_i:i\in A\}$, which is linearly independent. Extend $E$ inside $s\cup E$
to a linearly independent $b$ with $s\cup E\subseteq\operatorname{span}b$. Mathlib's
`exists_linearIndepOn_id_extension` does this. Because $E\subseteq\operatorname{span}s$, we get
$\operatorname{span}b=\operatorname{span}s$, so $|b|=\dim\operatorname{span}s$. Put
$R=b\setminus E\subseteq s$ and $r=|R|$.

Take $t\in C$, and pick $v\in s$ with $v_t\ne0$. If every $u\in b$ had $u_t=0$, the coordinate
functional $x\mapsto x_t$ would vanish on $\operatorname{span}b\ni v$, which is false. Members of
$E$ vanish at $t$ because $A\cap C=\emptyset$. So some $u\in R$ has $u_t\neq0$. Therefore
$C\subseteq\bigcup_{u\in R}\operatorname{supp}u$, and $|C|\le wr$.

**Claim 2.** Let $A$ be the zero columns of $H_X$, $B$ the zero columns of $H_Z$, and
$C=[n]\setminus(A\cup B)$.

- For $i\in A$, the vector $e_i$ lies in $\ker H_X$ and has weight $1<d$. The $Z$-distance clause
  therefore forces $e_i\in\operatorname{row}H_Z$. This is the only place degeneracy enters.
  Symmetrically, $e_i\in\operatorname{row}H_X$ for $i\in B$.
- Columns in $C$ are nonzero in both matrices. Claim 1 with $s=$ the rows of $H_Z$ and the pair
  $(A,C)$ gives $\operatorname{rk}H_Z=|A|+r_Z$ with $|C|\le wr_Z$. With $s=$ the rows of $H_X$
  and $(B,C)$ it gives $\operatorname{rk}H_X=|B|+r_X$ with $|C|\le wr_X$.
- Since $n=|C|+|A\cup B|\le|A|+|B|+|C|$ and $w\ge2$:
  $$w(\operatorname{rk}H_X+\operatorname{rk}H_Z)\ \ge\ 2(|A|+|B|)+2|C|\ \ge\ 2n .$$
- Combining this with $k+\operatorname{rk}H_X+\operatorname{rk}H_Z\le n$ gives $wk+2n\le wn$.
- For $w=1$ the same decomposition gives $\operatorname{rk}H_X+\operatorname{rk}H_Z\ge|A|+|B|+|C|\ge n$.
  For $w=0$ we get $C=\emptyset$ and $\operatorname{rk}\ge|A|+|B|\ge n$. Either way $k=0$.

The sets $A$ and $B$ are in fact disjoint, but the proof does not need this.

**Claim 3.** $w$ is even, so the all-ones row is self-orthogonal and $H_XH_Z^{\mathsf T}=0$.
- Each copy has rank one per sector, so $k=t(w-2)$.
- No $e_i$ is in $\ker H_X$, since column $i$ is nonzero. Hence $d\ge2$.
- $e_1+e_2$ is in the kernel and is not a stabilizer, so $d=2$ when $k>0$.

**Claim 4.** Choose $N=\lceil2/\delta\rceil$, so every witness of length $n\ge N$ has
$d\ge\delta n\ge2$. The target rate is positive, so $k>0$, and Claim 2 then forces $w\ge2$.
Next, $w(1-2h-\varepsilon)n\le wk\le wn-2n$. Dividing by $n>0$ gives
$2\le w(2h(\delta)+\varepsilon)$.

**Positioning against the positive side.** The construction of
[2026-12-03-codex-attack-qldpc.md](2026-12-03-codex-attack-qldpc.md) uses
$w=m\Delta(w_b+1)$, where the base weight $w_b$ depends on the base rate defect $\xi<\varepsilon$
through the Leverrier–Zémor robustness constants, which are not explicit. Claim 4 shows that some
growth is necessary. It does not close the gap to the construction's weight. Determining the true order of $w(\delta,\varepsilon)$ is a well-posed quantitative
follow-up question.

## Verification

- **Lean.** Module `lean/InfoTheory/PaperProofs/QuantumLdpcWeightRateBound.lean`, namespace
  `InfoTheory.PaperProofs.QuantumLdpcWeightRateBound`, imports the frozen
  `InfoTheory.Problems.QuantumLdpcRateDistance`.
  - `lake build InfoTheory.PaperProofs.QuantumLdpcWeightRateBound` succeeded.
  - The built-in `run_cmd` guard reports "axiom guard passed for 19 public theorems" (only
    `propext`, `Classical.choice`, `Quot.sound`).
  - `lake env leanchecker InfoTheory.PaperProofs.QuantumLdpcWeightRateBound` exited 0.
  - The file contains no `sorry` and no `native_decide`. The frozen statement was not modified.
- **Claim 3 numerics.**
  [2026-12-12-weight-rate-tightness.py](2026-12-12-weight-rate-tightness.py) (Python 3, no
  dependencies) checks $w\in\{2,4,6,8\}$ and $t\in\{1,2,3\}$. For each case it checks
  commutation, ranks, $d\ge2$ via every weight-one vector, a weight-two nontrivial logical, row
  and column weights, and $wk+2n=wn$. All pass. Claim 3 is also proved by hand above; it was not
  formalized in Lean.
- **What this does not establish.** It is not a proof or disproof of `Statement`. Claims 2 and 4
  are a necessary condition that any formal proof must respect. As a sanity check, the condition
  is consistent with the reviewed construction, whose $w$ grows as $\varepsilon\to0$.

**Novelty check.**
- Golowich–Guruswami, "Quantum locally recoverable codes" (arXiv:2311.08653, Thm. 35), prove a
  Singleton-like qLRC bound. At $d=2$ it reads roughly $k\le n-2-(n-1)/r-\dots\approx n(1-2/r+1/r^2)$
  for recovery sets of size $r$. A CSS code with check weight $w$ has recovery sets of size up to
  $2w-1$, so their bound gives only $\approx n(1-1/w)$, or $n(1-2/w+1/w^2)$ in the best case
  $r=w$. Claim 2 is sharper for CSS LDPC codes and is exactly tight. Their bound covers general,
  non-CSS qLRCs, which Claim 2 does not.
- Wang et al., "Check-weight-constrained quantum codes: bounds and examples" (arXiv:2601.15446,
  read in HTML v1) treat weights $\le4$ in closed form. For general $w$ they give only LP
  constraints; I found no closed-form $k\le n(1-2/w)$ there.
- A web search for a rate bound $1-2/w$ for CSS LDPC codes turned up nothing.
- The classical counterpart ($\operatorname{rank}H\ge n/w$ when all columns are nonzero) is
  folklore. The quantum version with the degenerate weight-one stabilizers handled is elementary
  and may well be folklore too. I claim only that I could not find it stated. The formal link to
  the frozen `Statement` is new to this repository.

## Dead ends

- **Formal proof of `Statement`.** The `Statement` at small $\delta$ implies that asymptotically
  good qLDPC codes exist. Any formal proof therefore contains a formal good-qLDPC construction,
  which is the obstruction already recorded in both December 8 attempts. I did not retry it.
- **Linear-distance strengthening (Claim 5).** The classical argument lets the weight-$\le2$
  columns of the check matrix be the edges of a graph. If there are more than $(1+\eta)\cdot$rank
  such columns, there is a cycle of length $O_\eta(\log n)$, which is a low-weight codeword.
  - In the CSS setting such a cycle lies in $\ker H_X$, but it may be a $Z$-stabilizer. Toric and
    hyperbolic surface codes have every column of weight $2$ in both sectors, and all their short
    cycles are boundaries.
  - So the count must separate short cycles that are stabilizers from those that are not. I see
    no way to do that without the systolic/homological input that surface-code distance bounds
    use (Fetaya-type bounds), and those are known only for 2-manifolds.
  - Claim 5 is therefore left conjectural.

## References

- Prior attempts: [2026-11-28-claude-opus-5-5-preprint-verification.md](2026-11-28-claude-opus-5-5-preprint-verification.md),
  [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md),
  [2026-12-02-codex-solve-first.md](2026-12-02-codex-solve-first.md),
  [2026-12-03-codex-attack-qldpc.md](2026-12-03-codex-attack-qldpc.md),
  [2026-12-06-claude-opus-5-5-review-css-gv-proof.md](2026-12-06-claude-opus-5-5-review-css-gv-proof.md),
  [2026-12-08-claude-opus-5-5-css-transport-lean.md](2026-12-08-claude-opus-5-5-css-transport-lean.md),
  [2026-12-08-codex-scheduled.md](2026-12-08-codex-scheduled.md).
- L. Golowich and V. Guruswami, "Quantum locally recoverable codes," [arXiv:2311.08653](https://arxiv.org/abs/2311.08653), Thm. 35.
- "Check-weight-constrained quantum codes: bounds and examples," [arXiv:2601.15446](https://arxiv.org/abs/2601.15446).
- A. Leverrier and G. Zémor, arXiv:2206.07571; P. Panteleev and G. Kalachev, STOC 2022.
