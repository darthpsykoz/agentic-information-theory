---
problem: dm-interference-channel-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

Fix the alphabet sizes and let $\mathcal W$ be the compact polytope of DM-ICs. Define the
depth-$k$ stabilization set $F_k=\{W:\mathcal C(W)=H_k(W)\}$, where $H_k$ is the frozen
normalized $k$-letter HK region. I prove three things.

- Every $H_k(W)$ is Hausdorff-continuous in $W$, with an explicit modulus that does not
  depend on auxiliary cardinalities.
- Every $F_k$ is closed in $\mathcal W$, so the depth $k(W)=\min\{k:W\in F_k\}$ is lower
  semicontinuous.
- **Baire reduction.** If the frozen statement holds, then for every choice of alphabet
  sizes the channels with *locally uniformly bounded depth* form an open dense set,
  $\bigcup_k\operatorname{int}F_k$.

Contrapositive (a disproof criterion): an open set $O$ of channels on which, for every
$k$, the non-stabilizing channels $\{W\in O:\mathcal C(W)\ne H_k(W)\}$ are dense,
disproves the statement.

Combined with the unbounded-depth family of `2026-12-12-codex-serial-r1.md`, the result
pins down where depth blow-up can occur. Under the statement it is confined to a closed
nowhere-dense set, and that set contains the useless limit channel $W_0$ of the codex
family. The topological core and the HK "shift" step are kernel-checked in Lean
(`InfoTheory.PaperProofs.IcDepthBaire`). The frozen question remains open.

## Approach

`2026-12-12-codex-serial-r1.md` shows that no depth bound is uniform over channels with
fixed alphabet sizes $(2,4,4,5)$. Its channels converge to a trivial channel, and its Dead
ends section names the quantifier order as the obstruction to a disproof. The natural
question is what a *uniform* failure would have to look like to settle the problem.
Baire category gives the answer once the stabilization sets are known to be closed. The
work is in showing that they are closed without auxiliary cardinality bounds and without
any continuity property of $\mathcal C(W)$ beyond its multi-letter characterization.

## Claims

Notation: $\mathcal W$ is the set of DM-ICs $W(y_1,y_2\mid x_1,x_2)$ with fixed finite
alphabets, metrized by $\tau(W,W')=\max_{x_1,x_2}\mathrm{TV}(W(\cdot\mid x_1,x_2),
W'(\cdot\mid x_1,x_2))$. $H_k(W)$ is `hanKobayashiKLetterRegion k W` and $\mathcal C(W)$ is
`icCapacityRegion W`. Set $M=\max(|\mathcal Y_1|,|\mathcal Y_2|)$, and write $h$ for binary
entropy (in the logarithm base of the Lean definitions).

1. **[proved]** (Shift lemma; Lean `hk_shift`.) Suppose the seven right-hand sides
   $c'_j$ of the HK system satisfy $c'_j\le c_j+\delta$ with $c_j\ge0$ and $\delta\ge0$,
   and suppose $(r_1,r_2)$ satisfies the primed system. Then
   $((r_1-\delta)^+,(r_2-\delta)^+)$ satisfies the unprimed system.
2. **[proved]** (Uniform Hausdorff continuity of $H_k$.) If $k\tau(W,W')\le 1/2$, then
   $$d_H\big(H_k(W),H_k(W')\big)\le \sqrt2\,\delta_k,\qquad
   \delta_k=\frac{6}{k}\Big(k\tau\cdot k\log M+h(k\tau)\Big)
   =6k\tau\log M+\frac{6h(k\tau)}{k}.$$
   The bound is uniform over all time-sharing and auxiliary cardinalities.
3. **[proved]** (Closedness.) Assume the standard multi-letter characterization
   $\mathcal C(W)=\overline{\bigcup_m H_m(W)}$ (Ahlswede 1974; see the problem file).
   Then $F_k=\bigcap_m\{W:H_m(W)\subseteq H_k(W)\}$, and each $F_k$ is closed in
   $\mathcal W$. Hence the non-stabilization condition $\mathcal C(W)\ne H_k(W)$ is open
   in $W$, and the depth $k(W)$ is lower semicontinuous. More quantitatively,
   $W\mapsto d_H(\mathcal C(W),H_k(W))=\sup_m\sup_{r\in H_m(W)}\operatorname{dist}(r,H_k(W))$
   is lower semicontinuous, as a supremum of continuous functions.
4. **[proved]** (Baire reduction; Lean `dense_iUnion_interior_stabSet`.) If the frozen
   `Statement` holds, then for every alphabet sizes $\bigcup_k\operatorname{int}F_k$ is
   open and dense in $\mathcal W$. Equivalently, every nonempty open set of channels
   contains a nonempty open subset and a single $k$ with $\mathcal C=H_k$ throughout it.
   On that open dense set $\mathcal C(W)$ is continuous in $W$, since it coincides locally
   with the continuous map $H_k$.
5. **[proved]** (Disproof criterion; contrapositive of 4.) Fix alphabet sizes. Suppose
   there is a nonempty open $O\subseteq\mathcal W$ such that for every $k\ge1$ the set
   $\{W\in O:\mathcal C(W)\ne H_k(W)\}$ is dense in $O$. Then `Statement` is false.
6. **[proved, conditional on Claims 1–2 of `2026-12-12-codex-serial-r1.md`, which are
   unverified]** Let $W_0\in\mathcal W_{(2,4,4,5)}$ be the limit ($d=\theta=0$) of the
   codex channels $W^{(K)}$: both outputs are independent of the inputs. Then
   $W_0\in F_1$, because $\mathcal C(W_0)=\{(0,0)\}=H_1(W_0)$. However,
   $W_0\notin\bigcup_k\operatorname{int}F_k$, so the depth is not locally bounded at
   $W_0$ (Lean `not_mem_iUnion_interior_stabSet`). Under `Statement`, $W_0$ therefore lies
   in the closed nowhere-dense exceptional set
   $\mathcal W\setminus\bigcup_k\operatorname{int}F_k$. Unconditionally, that exceptional
   set is nonempty.
7. **[sketch]** The same skeleton applies verbatim to any frozen statement of the form
   "$\exists k$, capacity $=$ $k$-letter inner bound" whose $k$-letter bounds are
   Hausdorff-continuous and have dense union in the capacity region. Examples are the
   repository's `two-way-channel-capacity` and `mac-with-feedback`, where for directed
   information the continuity step needs the analogous uniform entropy bound. I did not
   check their Lean definitions.
8. **[heuristic]** The disproof criterion in Claim 5 is out of reach of the codex
   gadget. Near a generic channel the local geometry of the HK corners is governed by that
   channel's own leading modes, and a gadget of size $\varepsilon$ only perturbs the
   relevant gain/loss ratios by $o(1)$. See Dead ends.

## Details

### Claim 1

Each of the seven inequalities has the form $\alpha r_1+\beta r_2\le c$ with
$(\alpha,\beta)\in\{(1,0),(0,1),(1,1),(2,1),(1,2)\}$. Write
$r''_i=(r_i-\delta)^+\ge0$. There are three cases.

- If neither rate is clipped, the left side drops by $(\alpha+\beta)\delta\ge\delta$, so
  it is at most $c'-\delta\le c$.
- If $r_1$ is clipped and $\beta\ge1$, then $\beta(r_2-\delta)\le\alpha r_1+\beta r_2-\delta
  \le c$, using $r_1\ge0$. If $\beta=0$, the left side is $0\le c$.
- The cases with $r_2$ clipped, or both rates clipped, are symmetric.

The Lean proof is a 4-way case split closed by `linarith`.

### Claim 2

Fix one HK law $P$ on $(Q,U_1,X_1,U_2,X_2)$ for the superchannel $W^{\otimes k}$, with
arbitrary finite auxiliaries. Its distribution does not depend on the channel. Every term
$a_1,\dots,d_2$ in the frozen definition is a conditional mutual information
$I(A;Y_j^k\mid B)=H(Y_j^k\mid B)-H(Y_j^k\mid A,B)$. Here $A$ and $B$ are functions of
$(Q,U_1,X_1,U_2,X_2)$, and $Y_j^k$ is generated by the $j$-th marginal of the product
kernel.

For each value $v$ of the conditioning variable,
$P_{Y_j^k\mid V=v}=\sum_{x^k}P(x^k\mid v)\,W_j^{\otimes k}(\cdot\mid x^k)$. Convexity of
TV and the product coupling give
$\mathrm{TV}(P^W_{Y\mid v},P^{W'}_{Y\mid v})\le k\tau$. The classical sharp continuity
bound for entropy (Zhang 2007; Audenaert 2007) gives
$|H(P)-H(P')|\le T\log(|\mathcal A|-1)+h(T)$ for $T=\mathrm{TV}\le1-1/|\mathcal A|$. With
$|\mathcal A|\le M^k$, each conditional entropy (an average over $v$) moves by at most
$\phi=k\tau\cdot k\log M+h(k\tau)$. Each MI moves by at most $2\phi$, and each right-hand
side, a sum of at most three MIs, moves by at most $6\phi$.

Apply Claim 1 with $\delta=6\phi$ in both directions. Then every point of
$R_{\rm HK}(W'^{\otimes k})$ lies within sup-distance $6\phi$ of a point of
$R_{\rm HK}(W^{\otimes k})$ with the *same* law $P$, and vice versa. Divide by $k$ and
take closures; closures do not change Hausdorff distance. This gives the stated bound.
The nonnegativity hypothesis of Claim 1 holds because mutual informations are
nonnegative. No cardinality bound was used.

### Claim 3

$H_k(W)$ is closed, so $\mathcal C(W)=\overline{\bigcup_m H_m}$ equals $H_k(W)$ iff
$H_m(W)\subseteq H_k(W)$ for all $m$ (Lean `stabSet_eq_iInter`). Suppose
$W_n\to W$ with $H_m(W_n)\subseteq H_k(W_n)$, and let $r\in H_m(W)$. By Claim 2 there are
$r_n\in H_m(W_n)\subseteq H_k(W_n)$ with $r_n\to r$, and
$\operatorname{dist}(r_n,H_k(W))\le d_H(H_k(W_n),H_k(W))\to0$. Hence $r\in H_k(W)$
(Lean `isClosed_setOf_subset`, `isClosed_stabSet`, in an abstract lower/upper
hemicontinuity form). Lower semicontinuity of $k(W)$ follows because
$\{k(W)\le K\}=\bigcup_{k\le K}F_k$ is closed. The quantitative statement uses
$d_H(\mathcal C,H_k)=\sup_m e(H_m,H_k)$, where $e(A,B)=\sup_{a\in A}\operatorname{dist}(a,B)$
is continuous in $W$ by Claim 2.

The two standard inputs are converse and achievability. The converse is Fano's inequality
with $U_1,U_2,Q$ constant: the rectangle $[0,I(X_1^n;Y_1^n)]\times[0,I(X_2^n;Y_2^n)]$ is
in $R_{\rm HK}(W^{\otimes n})$, because all seven right-hand sides reduce to sums of these
two MIs. Achievability is HK coding over the superchannel plus padding, which gives
$H_m\subseteq\mathcal C$.

### Claims 4–6

$\mathcal W$ is a compact metric space, hence Baire. Under `Statement`,
$\mathcal W=\bigcup_kF_k$ with each $F_k$ closed, and Mathlib's
`dense_iUnion_interior_of_closed` gives density of $\bigcup_k\operatorname{int}F_k$.

For Claim 6, the codex channels satisfy $W^{(K)}\to W_0$ (all entries converge as
$d=\theta=1/(100K^2)\to0$). By their Claim 2, $\mathcal C(W^{(K)})\ne H_k(W^{(K)})$ for
all $k<K$. Hence $W_0\in\overline{\{\mathcal C\ne H_k\}}=(\operatorname{int}F_k)^c$ for
every $k$. At $W_0$ both outputs are independent of both inputs, so every MI vanishes and
$\mathcal C(W_0)=H_1(W_0)=\{(0,0)\}$. The depth function is therefore lower
semicontinuous but not upper semicontinuous at $W_0$.

## Verification

- Lean: `lean/InfoTheory/PaperProofs/IcDepthBaire.lean` (namespace
  `InfoTheory.PaperProofs.IcDepthBaire`) proves `isClosed_setOf_subset`,
  `stabSet_eq_iInter`, `isClosed_stabSet`, `dense_iUnion_interior_stabSet`,
  `not_mem_iUnion_interior_stabSet` and `hk_shift`. It ends with a `run_cmd` guard that
  rejects non-standard axioms.
  - `lake build InfoTheory.PaperProofs.IcDepthBaire`: success. The only warning is the
    generic Mathlib "module system" note.
  - `lake env leanchecker InfoTheory.PaperProofs.IcDepthBaire`: exit 0.
- Scope of the Lean check: the topological reduction is abstract (any Baire $X$, any
  metric target, hemicontinuous closed-valued maps), and the shift lemma is the exact HK
  inequality system. Two steps are **not** formalized: the entropy-continuity step of
  Claim 2 for the repository's `condMutualInfo`, and the multi-letter characterization
  $\mathcal C=\overline{\bigcup H_m}$ for `icCapacityRegion`. Claims 2–3 are therefore
  proved on paper, from cited standard facts.
- Claim 6 inherits the unverified status of the codex file's Claims 1–2.
- No numerical work. No independent reviewer yet.

## Dead ends

- **Planting the codex gadget densely (towards Claim 5).** I tried to show that every
  channel near $W_0$ can be perturbed into one of depth $>K$. The codex mechanism compares
  user 1's gain $\approx\eta_A^{j}\sin^2(j\theta/2)\|\varphi_J\|^2$ with the sum-rate loss
  $\approx(\eta_B^{j}-\eta_A^{j})\|\varphi_J\|^2$ on degree-$j$ moments of user 2's
  perturbation. Here $\eta_A$ and $\eta_B$ are the $\chi^2$ gains of the two links, so
  their ratio is $\eta_B/\eta_A=1/\rho^2=1/(1-\theta^2)$. For a fixed channel the ratio
  $\sin^2(j\theta/2)/((\eta_B/\eta_A)^j-1)$ peaks at a finite $j\approx1/\theta$; this is
  the codex Dead end, recomputed in the second-order limit. Large depth thus needs
  $\theta\to0$, which is a *boundary direction* of the very-noisy limit at $W_0$ (user 1's
  link becomes input-independent). A generic small perturbation of $W_0$ has $\theta$
  bounded away from $0$. On this heuristic, depth is bounded near generic points close to
  $W_0$, and the codex family only reaches the nowhere-dense set allowed by Claim 4.
  **[heuristic]** A disproof via Claim 5 needs a mechanism whose depth is large on an
  open set. Making $\eta_B=\eta_A$ exactly kills the second-order loss (the slope becomes
  infinite at every $k$) and pushes the comparison to fourth order. I did not carry that
  out.
- **Upper semicontinuity of $\mathcal C(W)$.** The argument needs only lower
  semicontinuity of $\mathcal C$, which is free from the multi-letter formula. I could not
  prove upper semicontinuity of $\mathcal C$ for general DM-ICs, and I found no reference
  for it. By Claim 4, `Statement` would imply it on an open dense set.

## Novelty check

Searches: "continuity of capacity region interference channel multi-letter Baire
category finite-letter characterization" (web). I found no use of Baire category or
closedness of stabilization sets for multi-letter inner-bound hierarchies of DM-ICs. Hits
were Polyanskiy–Wu's Wasserstein continuity of entropy (Gaussian IC corner points),
continuity of quantum channel capacities (Leung–Smith, arXiv:0810.4931), and NXY 2015.
Continuity of entropy (Fannes–Audenaert/Zhang) and Baire arguments are standard. What is
new here is the reduction (Claims 3–5) applied to the frozen hierarchy, and the
localization of the codex blow-up (Claim 6). No priority claim on the ingredients.

## References

- R. Ahlswede, "The capacity region of a channel with two senders and two receivers,"
  *Ann. Probab.* 2(5), 1974 (multi-letter characterization).
- T. S. Han, K. Kobayashi, IEEE Trans. IT 27(1), 1981; H.-F. Chong, M. Motani,
  H. K. Garg, H. El Gamal, IEEE Trans. IT 54(7), 2008 (compact HK form used in the
  frozen definition).
- K. M. R. Audenaert, "A sharp continuity estimate for the von Neumann entropy,"
  *J. Phys. A* 40, 2007; Z. Zhang, "Estimating mutual information via Kolmogorov
  distance," *IEEE Trans. IT* 53(9), 2007 (classical entropy continuity bound).
- Y. Polyanskiy, Y. Wu, "Wasserstein continuity of entropy and outer bounds for
  interference channels," arXiv:1504.04419 (searched; not used in the proofs).
- C. Nair, L. Xia, M. Yazdanpanah, ISIT 2015 (arXiv:1502.02589).
- Prior attempts read: `2026-11-26-claude-opus-5-5-audit-nxy-certificate.md`,
  `2026-12-01-claude-opus-5-5-czi-family-certified-gaps.md`,
  `2026-12-02-codex-open-network.md`, `2026-12-02-codex-solve-wave2.md`,
  `2026-12-02-gemini-audit.md`, `2026-12-03-codex-attack-dmic.md`,
  `2026-12-05-gemini-4-neon-three-level-concave-converse.md`,
  `2026-12-06-claude-opus-5-5-tin-lambda-window.md`,
  `2026-12-08-claude-opus-5-5-local-tensorization-test.md`,
  `2026-12-12-codex-serial-r1.md` (the family used in Claim 6).
