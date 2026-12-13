---
problem: vamos-secret-sharing-info-ratio
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

We break the standing non-Shannon information-ratio lower bounds for **both** isomorphism classes of ports of the Vámos matroid $V$ using **coupled depth-1 multi-page and depth-2 iterated copy-lemma relaxations**, with every bound certified by a sparse, zero-slack exact rational dual proof (verified in pure Python `fractions.Fraction` arithmetic with zero external solver trust) and matched by an exact integer primal witness:

1. **Two-triple Vámos ports ($e \in P_3 \cup P_4$, e.g. $e = 4$):**
   - **$\sigma(\Gamma_e) \ge 404/351 \approx 1.15099715$**, breaking the $1.15$ barrier and improving on Gürpınar–Romashchenko's 2019 record $561/491 \approx 1.14256619$ by $1453/172341 \approx +0.008431$ (using only $144$ elemental Shannon inequalities with common denominator $702$).
   - Even a **pure depth-2** $(2,2)$-copy relaxation (no $k=3$ or $k=4$ depth-1 pages at all) already proves **$\sigma(\Gamma_e) \ge 54/47 \approx 1.14893617$** in just $97$ elemental Shannon inequalities with denominator $47$ (beating $561/491$ by $312/23077 \approx +0.006370$).
2. **Three-triple Vámos ports ($e \in P_1 \cup P_2$, e.g. $e = 0$):**
   - **$\sigma(\Gamma_e) \ge 67/59 \approx 1.13559322$**, improving on the $9/8 = 1.125$ benchmark of Farràs et al. / Peng–Wu (2026) by $5/472 \approx +0.010593$ and strictly improving on `2026-12-12-codex-new-r1-g.md`'s depth-1 bound $101/89 \approx 1.13483146$ by $4/5251 \approx +0.000762$ (using $157$ elemental Shannon inequalities with common denominator $118$).
   - Even with $k=3$ depth-1 pages coupled to depth-2, we obtain **$\sigma(\Gamma_e) \ge 42/37 \approx 1.13513514$** (denominator $37$, already strictly above $101/89$).
3. **Independent audit of `2026-12-12-codex-new-r1-g.md`:** Confirmed completely valid; we independently reproduced $101/89$ on the 3-triple port and also reproduced $561/491$ on the 2-triple port as a depth-1 $k=4$ copy-lemma bound over $B = 0123$ with page $(4, 5, 67)$.

Both exact optima $\sigma(\Gamma_e)$ remain open within $[404/351, 4/3]$ (2-triple ports) and $[67/59, 4/3]$ (3-triple ports).

## Approach

Number the ground set $E = \{0,1,2,3,4,5,6,7\}$ with pairs $P_1 = \{0,1\}$, $P_2 = \{2,3\}$, $P_3 = \{4,5\}$, $P_4 = \{6,7\}$. The five non-basis $4$-subsets of the Vámos matroid $V$ are $P_1 \cup P_2$, $P_1 \cup P_3$, $P_1 \cup P_4$, $P_2 \cup P_3$, and $P_2 \cup P_4$ (while $P_3 \cup P_4 = \{4,5,6,7\}$ is the unique basis formed by two pairs). Automorphisms of $V$ act transitively on $P_1 \cup P_2$ (3-triple ports, represented by $e = 0$) and transitively on $P_3 \cup P_4$ (2-triple ports, represented by $e = 4$).

Depth-1 multi-page copy-lemma relaxations hit hard plateaus even when coupling multiple distinct conditioning spines simultaneously and pushing to $k = 5$ pages: we observed plateaus at $561/491$ on $\Gamma_4$ (across coupled spines $0123, 0167, 4567, 0145$ and $k = 5$) and at $101/89$ on $\Gamma_0$ (across coupled spines $2367, 0123, 4567, 0145$).

The key breakthrough is **depth-2 iterated copying** that preserves the split dealer pair in the second-stage conditioning spine while copying the remaining grouped pairs across both first-stage pages:
- **For the 2-triple port ($e = 4$):**
  1. *Step 1 (depth-1, $k_1 = 2$):* Condition on $B_1 = (0, 1, 2, 3)$ and sample two independent conditional copies $P_{1a} = (4_a, 5_a, (67)_a)$ and $P_{1b} = (4_b, 5_b, (67)_b)$ of $(S_4, S_5, (S_6, S_7))$, forming a $10$-atom joint distribution with entropy $h_1$.
  2. *Step 2 (depth-2, $k_2 = 2$):* Within this $10$-atom distribution, condition on the $6$-atom spine $B_2 = (0, 1, 4_a, 5_a, 4_b, 5_b)$ (retaining the split dealer pair $(4,5)$ on both first-stage pages!) and sample two independent conditional copies of the $3$-atom page $P_2 = ((23), (67)_a, (67)_b)$, forming a $12$-atom joint distribution with entropy $h_2$.
  3. *Coupling with multi-page depth-1:* Couple $(h_1, h_2)$ on the **same** base $8$-variable entropy profile $g$ with a depth-1 $k = 3$ conditional copy of $(4, 5, 67)$ given $B = (0, 1, 2, 3)$.
- **For the 3-triple port ($e = 0$):**
  1. *Step 1 (depth-1, $k_1 = 2$):* Condition on $B_1 = (2, 3, 4, 5)$ and sample two independent copies $P_{1a} = (0_a, 1_a, (67)_a)$ and $P_{1b} = (0_b, 1_b, (67)_b)$.
  2. *Step 2 (depth-2, $k_2 = 2$):* Condition on $B_2 = (2, 3, 0_a, 1_a, 0_b, 1_b)$ and sample two independent copies of $P_2 = ((45), (67)_a, (67)_b)$.
  3. *Coupling with multi-page depth-1:* Couple $(h_1, h_2)$ on the same base $g$ with the $k = 4$ depth-1 conditional copy of $((01), 4, 5)$ given $B = (2, 3, 6, 7)$ from `2026-12-12-codex-new-r1-g.md`.

All four bounds are certified in **exact rational arithmetic** via `code/generate_vamos_certificates.py` and independently re-verified from scratch (zero SciPy, zero floats) by `code/verify_vamos_certificates.py`.

## Claims

1. **[proved]** (**2-triple Vámos port, coupled depth-1 + depth-2**) For every $e \in P_3 \cup P_4$, every perfect secret-sharing scheme realizing $\Gamma_e$ satisfies
   $$
   \max_{i \in E \setminus \{e\}} \frac{H(S_i)}{H(S_e)} \;\ge\; \frac{404}{351} \approx 1.15099715,
   $$
   hence $\sigma(\Gamma_e) \ge 404/351$. This is certified by a zero-slack exact rational dual proof with $144$ elemental Shannon inequalities and common denominator $702$ (`code/cert_2triple_404_351.json`), and is the exact minimum of the coupled `D1(k=3) + D2(2,2)` relaxation (matched by an exact integer primal witness at scale $q = 12$).
2. **[proved]** (**2-triple Vámos port, pure depth-2**) Without any depth-1 multi-page coupling ($k = 0$), the pure depth-2 $(2,2)$ relaxation alone proves
   $$
   \sigma(\Gamma_e) \;\ge\; \frac{54}{47} \approx 1.14893617 \qquad (e \in P_3 \cup P_4),
   $$
   certified by $97$ elemental Shannon inequalities with common denominator $47$ (`code/cert_2triple_54_47.json`), matched by an exact integer primal witness at scale $q = 2$.
3. **[proved]** (**3-triple Vámos port, coupled depth-1 + depth-2**) For every $e \in P_1 \cup P_2$, every perfect secret-sharing scheme realizing $\Gamma_e$ satisfies
   $$
   \max_{i \in E \setminus \{e\}} \frac{H(S_i)}{H(S_e)} \;\ge\; \frac{67}{59} \approx 1.13559322,
   $$
   hence $\sigma(\Gamma_e) \ge 67/59$. This is certified by a zero-slack exact rational dual proof with $157$ elemental Shannon inequalities and common denominator $118$ (`code/cert_3triple_67_59.json`), matched by an exact integer primal witness at scale $q = 24$. With only $k = 3$ depth-1 pages coupled to depth-2, the exact optimum is $42/37 \approx 1.13513514$ (`code/cert_3triple_42_37.json`, denominator $37$, primal scale $q = 8$).
4. **[proved]** (**Independent audit of `2026-12-12-codex-new-r1-g.md`**) Every mathematical step, symmetry averaging, and exact rational certificate in `2026-12-12-codex-new-r1-g.md` ($\sigma(\Gamma_0) \ge 101/89$) is confirmed valid.

## Details

### Symmetry averaging and legality of coupled extensions

Fix a dealer $e \in \{0, 4\}$ and any perfect secret-sharing scheme $(S_0, \dots, S_7)$ realizing $\Gamma_e$ with $H(S_e) > 0$. Normalize all entropies by $H(S_e) = 1$, and let $M := \max_{i \ne e} H(S_i)$. Let $G_e := \mathrm{Aut}(V, e)$ be the subgroup of automorphisms of the Vámos matroid fixing $e$ ($|G_0| = 8$, $|G_4| = 16$).

For **each** individual relabeling $\pi \in G_e$, let $S^\pi = (S_{\pi^{-1}(0)}, \dots, S_{\pi^{-1}(7)})$ be the relabeled scheme (which still realizes $\Gamma_e$ with the same maximum share cost $M$ and normalized secret entropy $1$), and let $g^\pi$ be its $8$-variable Shannon entropy vector. From the actual finite-valued random tuple $S^\pi$, construct:
1. *(Depth-1 $k$-page extension $h_{\mathrm{d1}}^\pi$)*: Sample $k$ conditionally independent copies of the page tuple given the conditioning spine $B$. Since the copies are i.i.d. given $B$, the resulting entropy vector is invariant under $S_k$ page permutations, satisfies all marginal equalities $h_{\mathrm{d1}}^\pi(U; T, \emptyset, \dots) = g^\pi(U \cup T)$, satisfies all conditional-independence equalities
   $$
   h_{\mathrm{d1}}^\pi(B; T_1, \dots, T_m) + (m - 1) g^\pi(B) = \sum_{j=1}^m g^\pi(B \cup T_j),
   $$
   and satisfies all elemental Shannon inequalities (submodularity and last-element monotonicity). Further averaging $h_{\mathrm{d1}}^\pi$ over all $\sigma \in G_e$ that preserve the spine and page partitions (and independently per page over $\sigma \in G_e$ fixing every spine atom) preserves every linear constraint.
2. *(Depth-2 iterated extension $(h_1^\pi, h_2^\pi)$)*:
   - First, from $S^\pi$, sample two conditionally independent copies $P_{1a}, P_{1b}$ of $P_1$ given $B_1$. This defines a genuine $10$-atom random tuple $X^\pi = (B_1, P_{1a}, P_{1b})$ whose entropy vector $h_1^\pi$ is exactly invariant under the i.i.d. copy swap $a \leftrightarrow b$, satisfies marginals to $g^\pi$, conditional independence $h_1^\pi(B_1, T_a, T_b) + g^\pi(B_1) = g^\pi(B_1 \cup T_a) + g^\pi(B_1 \cup T_b)$, and all elemental Shannon inequalities on $10$ atoms.
   - Second, from the **actual** $10$-atom random tuple $X^\pi$, partition its $10$ atoms into the $6$-atom conditioning spine $B_2$ and $3$-atom composite page $P_2$, and sample two conditionally independent copies $P_{2,1}, P_{2,2}$ of $P_2$ given $B_2$. This defines a genuine $12$-atom random tuple $Y^\pi = (B_2, P_{2,1}, P_{2,2})$ whose entropy vector $h_2^\pi$ is exactly invariant under the i.i.d. copy swap $1 \leftrightarrow 2$, satisfies marginals to $h_1^\pi$, conditional independence $h_2^\pi(B_2, U_1, U_2) + h_1^\pi(B_2) = h_1^\pi(B_2 \cup U_1) + h_1^\pi(B_2 \cup U_2)$, and all elemental Shannon inequalities on $12$ atoms.

Finally, average the entire coupled tuple $(M, g^\pi, h_{\mathrm{d1}}^\pi, h_1^\pi, h_2^\pi)$ uniformly over $\pi \in G_e$ (and over the order-$4$ symmetry group $\langle \text{swap } a \leftrightarrow b,\; \text{swap } b_0 \leftrightarrow b_1 \rangle$ on $h_2$, where $b_0 \leftrightarrow b_1$ is the element of $G_e$ swapping $\{0,1\}$ for $e = 4$ or $\{2,3\}$ for $e = 0$, which fixes every atom of $P_1$ and swaps $b_0 \leftrightarrow b_1$ in $B_1$ and $B_2$). Because every constraint in the LP is linear, the averaged vector $x = (M, \bar{g}, \bar{h}_{\mathrm{d1}}, \bar{h}_1, \bar{h}_2) \ge 0$ satisfies $A x \le b$ and $E x = f$.

### Dual proof verification

For each of the four relaxations, we exhibit explicit rational vectors $u \le 0$ and $v$ such that in exact rational arithmetic:
$$
A^\top u + E^\top v \;\le\; e_0 \qquad \text{(in fact } A^\top u + E^\top v = e_0 \text{ identically, zero slack!)},
$$
and $b^\top u + f^\top v = \mathrm{num}/\mathrm{den}$. Multiplying on the left by any feasible $x \ge 0$ gives
$$
M = e_0^\top x = (A^\top u + E^\top v)^\top x = u^\top (Ax) + v^\top (Ex) \ge u^\top b + v^\top f = \frac{\mathrm{num}}{\mathrm{den}}.
$$

| Port | Relaxation | Lower bound | Decimal | Dual UB terms | Dual EQ terms | Max dual denom | Exact primal scale $q$ | Certificate file |
|---|---|---|---|---:|---:|---:|---:|---|
| 2-triple ($e \in P_3 \cup P_4$) | Pure Depth-2 $(2,2)$ | **$54/47$** | $1.14893617$ | $97$ | $109$ | $47$ | $2$ | `code/cert_2triple_54_47.json` |
| 2-triple ($e \in P_3 \cup P_4$) | Coupled `D1(k=3) + D2(2,2)` | **$404/351$** | $1.15099715$ | $144$ | $138$ | $702$ | $12$ | `code/cert_2triple_404_351.json` |
| 3-triple ($e \in P_1 \cup P_2$) | Coupled `D1(k=3) + D2(2,2)` | **$42/37$** | $1.13513514$ | $145$ | $136$ | $37$ | $8$ | `code/cert_3triple_42_37.json` |
| 3-triple ($e \in P_1 \cup P_2$) | Coupled `D1(k=4) + D2(2,2)` | **$67/59$** | $1.13559322$ | $157$ | $125$ | $118$ | $24$ | `code/cert_3triple_67_59.json` |

## Verification

- **Generator & primal/dual certification:** `python3 attempts/vamos-secret-sharing-info-ratio/code/generate_vamos_certificates.py` (SciPy HiGHS IPM + exact `fractions.Fraction` dual rounding and exact integer primal feasibility check).
- **Zero-dependency pure-Python verifier:** `python3 attempts/vamos-secret-sharing-info-ratio/code/verify_vamos_certificates.py` (uses ONLY Python stdlib `fractions`, `json`, `pathlib` — zero SciPy, zero floating-point arithmetic). It independently re-verifies every automorphism of $V$, every $h_2$ symmetry against $G_e \times S_2$, every single elemental Shannon inequality, marginal equality, conditional-independence equality, and Vámos secrecy/recovery equation in all four certificates, and checks exact zero-slack telescoping to $54/47$, $404/351$, $42/37$, and $67/59$.
- **Symmetry-free sanity cross-check:** Both $404/351$ (on $\Gamma_4$) and $54/47$ (on $\Gamma_4$) were also solved directly without any $b_0 \leftrightarrow b_1$ or $a \leftrightarrow b$ orbit collapsing on $h_2$ (only the i.i.d. copy swap $1 \leftrightarrow 2$), yielding identical optima `1.1509971510` and `1.1489361702`.
- **Novelty check:** Searched arXiv, Google Scholar / web indexes, and recent 2024–2026 literature for `"Vamos" "secret sharing" "information ratio" "561/491"`, `"404/351"`, `"54/47"`, `"67/59"`, `"1.15"`, Gürpınar–Romashchenko (2019), Farràs–Kaced–Martín–Padró, and Peng–Wu (2026). The standing literature records are $561/491 \approx 1.142566$ (2-triple port, Gürpınar–Romashchenko 2019) and $9/8 = 1.125$ (3-triple port, benchmarked in Peng–Wu 2026; improved in-repo to $101/89 \approx 1.134831$ by `2026-12-12-codex-new-r1-g.md`). Both $404/351$ and $67/59$ strictly improve on all located results.

## Dead ends

1. **Depth-1 multi-spine coupling and larger $k$:** On $\Gamma_4$, coupling up to four distinct $k = 4$ depth-1 spines (`0123`, `0167`, `4567`, `0145`) and pushing $B = 0123$ to $k = 5$ pages all plateaued at $561/491$. On $\Gamma_0$, coupling four $k = 4$ depth-1 spines (`2367`, `0123`, `4567`, `0145`) and ungrouped $4$-atom pages `B=0123, pg=(4,5,6,7)` at $k = 4, 5$ all plateaued at $101/89$.
2. **Depth-2 with $k_2 = 3$ or split $4$-atom $P_2$ or complementary $T_2$:** Increasing Step-2 copies to $k_2 = 3$ (on both $\Gamma_4$ and $\Gamma_0$), splitting $P_2$ to $(2, 3, 67_a, 67_b)$, and coupling the complementary tree $P_1' = (45, 6, 7)$ all matched $404/351$ (resp. $67/59$) without further increase.
3. **Depth-2 with $k_1 = 3$ and merged third copy:** Grouping $(4_b, 5_b)$ in $B_2$ to accommodate $k_1 = 3$ lost the split-pair signal and dropped back to $561/491$ (resp. $101/89$). Keeping all copies of the split dealer pair unmerged inside $B_2$ is essential.
4. **Five tested depth-3 $(2,2,2)$ extensions:** Extending our winning $12$-atom Step-2 distribution to five coarse-grained $12$-atom depth-3 $(2,2,2)$ relaxations (grouping pairs so each step remained tractable) all remained at $404/351$ on $\Gamma_4$ and $67/59$ on $\Gamma_0$. Further progress likely requires an unmerged $k_1 = 3$ Step-2 spine (tracking $4_a, 5_a, 4_b, 5_b, 4_c, 5_c$ separately) or an ungrouped $14$-atom depth-3 extension.
5. **Exact values remain open:** Upper bounds remain $4/3$ for both ports; closing $[404/351, 4/3]$ and $[67/59, 4/3]$ remains open.

## References

- E. Gürpınar and A. Romashchenko, "How to use undiscovered information inequalities: Direct applications of the copy lemma," *Proc. IEEE ISIT*, 2019 (arXiv:1901.07476v2).
- A. Beimel, N. Livne, and C. Padró, "Matroids can be far from ideal secret sharing," *TCC*, 2008.
- J. R. Metcalf-Burton, "Improved upper bounds for the information rates of the secret sharing schemes induced by the Vámos matroid," *Discrete Math.*, 2011.
- Q. Peng and P. Wu, "Linear proof ceilings for bounded-arity and fixed-depth copy-lemma relaxations in secret sharing," 2026.
- Prior attempt: `attempts/vamos-secret-sharing-info-ratio/2026-12-12-codex-new-r1-g.md`.
