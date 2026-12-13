---
problem: multiterminal-secret-key-capacity-eavesdropper
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on
[`2026-12-12-claude-opus-5-5-binary-three-terminal-linear.md`](2026-12-12-claude-opus-5-5-binary-three-terminal-linear.md)
(commit `d2b88668`). **Verdict: the headline Theorem 1 is correct.** It is a capacity result for
**all protocols**, with interaction and private randomness allowed, under the problem's strong-secrecy and
uniformity definition. The source class is restricted: three terminals, all active ($A=[3]$, no helpers),
binary finite linear source, linear wiretapper. It is **not** a result about linear protocols only. The
duality corollary also holds; it is Conjecture 1 of Vippathalla–Chan–Kashyap–Zhou (VCKZ), IEEE T-IT 69(12),
2023. Propositions 2–4 hold. Two claims need presentational repairs. Theorem 1's linear-algebraic formula
is wrong unless $\bigcap_i\ker A_i=0$, and that hypothesis must be moved into the claim. The "14 gap
instances" of Proposition 3 are gaps against the *partition / linear-intrinsic* bound; only the
matching-XOR instance is proved against the intrinsic bound over all channels. I found no prior statement
of Theorem 1 or of the $K_4$ instance. The contribution is narrow, and it is below the bar for a
standalone IEEE T-IT Note in its present form.

## Approach

1. I read AGENTS.md, the template, the problem file, both attempts in this directory and all their code.
   No frozen Lean statement exists (`lean_status: pending`). I ran no Lean.
2. I re-derived every `[proved]` step by hand (§§0–7 of the target), checking it against the
   problem's operational definition.
3. I wrote independent code in exact GF(2) bitmask linear algebra with `fractions.Fraction`. It shares no
   code with the attempt's `gfla.py`/`linear_wsk.py`. Files: `code/referee_check.py`,
   `code/referee_scheme.py`, `code/referee_k4_gaps.py`.
4. I read the primary sources (versions below) and searched the literature from 2015 to 2026.

## Claims

1. **[proved]** *Theorem 1 (target Claim 1) is CONFIRMED-WITH-REPAIRS (presentation only).* Take the
   problem's definition with strong secrecy, uniformity and private randomization. For every binary
   three-terminal FLS with $\bigcap_i N_i=0$ and a linear wiretapper,
   $C_{\rm SK}=d-\max_{\mathcal P}\beta_{\mathcal P}=\min_{J:\,J-Z-X}\mathrm{CN}(X\mid J)$, and noninteractive
   linear perfect schemes achieve it. Without the hypothesis $\bigcap N_i=0$ the closed form fails. Take
   $U$ a single bit, $A_i=0$, $W=0$. Then $d=1$, $h_C=1$, $s_{\mathcal P}=0$ and $d-\max\beta=-1\neq0$.
   §0 of the target does say that the formula is to be evaluated on the reduced source, but the claim
   reads "any binary FLS". Repair: state $\bigcap_iN_i=0$ (WLOG by §0) in the claim, and write
   $H(X_{[3]}\mid J)$ for $H(U\mid J)$. The entropic (intrinsic) form needs no repair.
2. **[proved]** *Corollary 2 (duality) is CONFIRMED.* VCKZ Conjecture 1 is literally "$R_L=H(Z_V|Z_w)-C_W$
   holds for finite linear sources" (arXiv:2112.00394v2, §IV and §VIII). The corollary also follows in
   one line from VCKZ Theorem 2 ("if a linear perfect SKA scheme achieves $C_W$, then
   $R_L=H(Z_V|Z_w)-C_W$"), because the §1 scheme is linear and perfect. The target's direct argument
   (leakage $nd-\dim L$, plus VCKZ Theorem 1) is also correct. VCKZ's model has $A=V$ and no helpers,
   which matches.
3. **[proved]** *Proposition 2 is CONFIRMED.* The subspace counts check out by hand:
   $(2,3)$ 4/4, $(3,3)$ 4/5, $(2,4)$ 14/15, $(5,3)$ 4/7, $(2,5)$ 51/66, consistent with Bell numbers
   minus one and Gaussian binomials. Both non-partition witnesses are valid.
4. **[proved]** *Proposition 3 is CONFIRMED-WITH-REPAIRS (wording).* For the binary $K_4$ PIN with Eve
   seeing the three perfect-matching XORs:
   - I verified $d=3$ by hand and by code.
   - $\max_T b(T)/\dim T=3/2$, attained only at the even-weight (non-partition) plane.
   - The best partition ratio is 1.
   - $\min_{J:\,J-Z-X}\mathrm{CN}(X|J)=2$ over all channels. I re-derived all 14 partitions' values,
     using $I(X_{01};J)=I(m_2m_3;J)$ because $X_{01}\perp Z\mid(m_2,m_3)$.

   The rate $3/2$ is realised exactly at $n=2$: an explicit $L$ of dimension 3 gives omniscience at all
   four terminals and 3 perfectly secret key bits, while no $L$ of dimension 4 was found. Hence
   $3/2\le C_{\rm SK}\le2$. The exhaustive count also checks out: 14 of the 2824 nonzero wiretapper row
   spaces have linear rate $<$ partition bound. **Repair:** 13 of the 14 have partition bound $5/3$ and
   one, the matching-XOR source, has $2$. I recomputed the *linear*-intrinsic bound (all $J=f(Z)$
   linear) for all 14, and it equals the partition bound, so every gap survives that bound. The
   intrinsic bound over *all* channels is proved only for the matching-XOR instance, and "such a gap"
   should say so. The "either nonlinear beats linear, or the intrinsic bound is loose" dichotomy is
   valid as stated, conditional on codex Claim 1's affine converse, which I did not referee.
5. **[proved]** *Proposition 4 is CONFIRMED.* One routine step is under-argued: truncating the pair keys
   to a common length $\ell$. Map each $K_e$ (on $N_e$ values) onto $2^\ell$ values by a balanced map
   with $\ell\le\log N_e-t_n$, $t_n\to\infty$. Data processing then gives
   $D(P_{K'_e|Z_eF_e}\|{\rm Unif})\le D(P_{K_e|Z_eF_e}\|{\rm Unif})+\log(1+2^\ell/N_e)\to0$. The
   one-time-pad step gives $H(G\mid Z,F,\{G\oplus K'_e\})\ge\ell-\sum_eD_e$. So strong secrecy and
   uniformity hold. The two-party rank-2 test is imported from a refereed attempt; I did not re-check
   it.
6. **[proved]** *Target Claim 6 (ternary example) is CONFIRMED-WITH-REPAIRS (labelling).* The tag
   "[heuristic / numerical]" breaks the one-tag rule. The intrinsic value $\tfrac12$ trit is actually
   proved (§6 of the target; I re-derived it: each of $X,Y,X{+}Y$ is independent of $X{-}Y$ over
   $\mathbb F_3$). I re-ran `ternary_filters.py`; it returns $2/9$ bits. Only the GA-type local search
   is heuristic. Split the claim into a `[proved]` intrinsic value and a numerical search.
7. **[proved]** *Scope.* Theorem 1 is an all-protocol capacity, because the converse is
   Csiszár–Narayan 2004 Theorem 4 together with the partition relaxation of $R_{\rm CO}(\cdot|J)$, and
   neither restricts the protocol. Linearity enters only as a hypothesis on the source and the
   wiretapper, and as a feature of the achieving scheme. The result does not cover helpers,
   $A\subsetneq[m]$, $m\ge4$, $q\ge3$, nonlinear sources, or nonlinear wiretappers.

## Details

**1. Achievability (target §1), line by line.**
- (a) and (b) follow from $B^n\cap L^2=0$ exactly as written.
- $F_i=U^n\bmod(N_i^n+L)$ is local. Together the $F_i$ determine $U^n\bmod\bigcap_i(N_i^n+L)=U^n\bmod L$.
  Then $N_i^n\cap L=0$ gives omniscience.
- $(Z^n,F)$ is a function of $U^n\bmod L$ because $L\le\ker W^{\otimes n}$. So a linear $\varphi$ that
  is injective on $L$ gives an exactly uniform key, independent of Eve's view.
- Random-kernel existence: let $y\in B^n$ have minimal $T$ of dimension $r$. Then
  $y=\sum_{k\le r}t_k\otimes z_k$ with $z_k$ independent, so $\Pr[y\in L^2]=2^{-ar}$. The count of such
  $y$ is at most $2^{nb(T)}$, because $y\in(B\cap T\otimes D)^n$. The union bound closes.

**2. $b(T_{\mathcal P})$ (target §2).** With $\bigcap N_i=0$, the map
$(x_1,x_2,x_3)\mapsto(x_1-x_3,x_2-x_3)$ is injective on the constraint set. Membership in
$T_{\mathcal P}\otimes D$ holds iff $x$ is constant on blocks: take $w_i=x_i-x_3\in D$, which is
block-constant. Counting the common image in $S_{\mathcal P}$ and the fibres $\prod_C(N_C\cap D)$ gives
(2).

**3. Converse (target §3).**
- (i) Weakening Eve to any $J$ with $J-Z-X$ can only raise capacity: $J^n$ is generated from $Z^n$
  independently of $(K,F)$.
- (ii) gives $C_W\le C_P(X|J)$. This is CN 2004 Theorem 4, which states this bound for any $\tilde Z$
  conditionally independent of $X_{\mathcal M}$ given $Z$. The CN theorem numbering cited by the target
  is correct.
- (iii) Theorems 2–3 of CN 2004 give $C_P=H(X_M|J)-R_{\rm CO}(X_M|J)$, with randomization allowed.
- Summing the Slepian–Wolf constraints over the blocks gives (3).
- At $J_{\mathcal P}=Z\bmod S_{\mathcal P}$: $\dim W^{-1}(S_{\mathcal P})=d+s_{\mathcal P}$ since
  $S_{\mathcal P}\le\operatorname{im}W$. Also $\dim(W^{-1}S_{\mathcal P}\cap N_C)=h_C+s_{\mathcal P}$ since
  $W(N_C)\supseteq S_{\mathcal P}$. So the bound equals $d-\beta_{\mathcal P}$.

**4. Sandwich (target §4).** $\mathbb F_2^3/\langle\mathbf 1\rangle\cong\mathbb F_2^2$ has three lines and
the whole space. The partitions $\{1|23\},\{2|13\},\{3|12\}$ give the lines $\langle(1,0)\rangle$,
$\langle(0,1)\rangle$, $\langle(1,1)\rangle$, and the partition into singletons gives the whole space.
Theorem 1 follows.

**5. The $K_4$ intrinsic value (target §6).** I re-verified the coordinates. The edges map bijectively
to $(v,m)$ with $e_{23}=a+m_1$, $e_{13}=b+m_2$, $e_{12}=c+m_3$. The classes of partitions take these
values:

| partition class | value |
|---|---|
| singletons | $(6+I(Z;J))/3$ |
| $1|3$ | $3$ |
| $2|2$ | $4-2I(m_\cdot;J)+I(Z;J)\ge 4-I(m_\cdot;J)\ge2$ |
| $2|1|1$ | $\ge5/2$ |

The bound $C_{\rm SK}\le2$ is also simply $C_S(X)=2$, the capacity with no Eve.

## Verification

Run from `attempts/multiterminal-secret-key-capacity-eavesdropper/code/` with `python3 -I`. All arithmetic
is exact (GF(2) bitmask ranks, `Fraction`).

- `referee_check.py 300` (seed 2026) takes about 1 s.
  - **(A)** 300 random binary 3-terminal FLS with $\bigcap N_i=0$ and random $W$ ($N\le6$). In every case
    three quantities agree: the linear rate $d-\max_T b(T)/\dim T$ computed from $B$, the closed form
    $d-\max_{\mathcal P}\beta_{\mathcal P}$ computed from $s_{\mathcal P},h_C$, and $\min$ over *all*
    linear $J=f(Z)$ of $\mathrm{CN}(X|J)$ computed from ranks only. There were 0 mismatches; 168
    instances have positive capacity, and in 92 Eve strictly lowers it.
  - **(B)** The $K_4$ numbers of Proposition 3.
  - **(C)** The exhaustive scan finds 14 gaps over 2824 row spaces, with values
    $(3/2,5/3)$ ×13 and $(3/2,2)$ ×1.
- `referee_scheme.py`: an explicit finite-$n$ construction of the §1 scheme with rank-certified
  omniscience and perfect secrecy.
  - $K_4$ matching-XOR, $n=2$: $\dim L=3$, rate $3/2$.
  - Binary triangle with sum-wiretapper, $n=2$: rate $3/2$.
  - Six random binary 3-terminal instances with capacity $5/2,3/2,3/2,1/2,1/2,1/2$: each is achieved
    exactly at $n=2$.
- `referee_k4_gaps.py`: for each of the 14 gap instances, the linear-intrinsic bound equals the
  partition bound, so every gap persists.
- I re-ran the target's `partition_complete.py` and `ternary_filters.py`. Their outputs match the text.

This does **not** establish codex Claim 1 (the affine-discussion converse), the GA-type dead ends, or the
two-party rank-2 criterion used in Proposition 4.

## Dead ends

None for the referee. I considered whether a known bound pushes the $K_4$ instance below 2. CN 2004
Theorem 4 (all degradations) gives exactly 2. GA Part I Corollary 1 (non-degraded $J$, second term
$S(X_M;J^{(s)}\|Z)\le I(X_M;J|Z)$) was checked by the target only over linear $J$. I did not extend
that search, so "open in $[3/2,2]$" means not settled by any bound checked, not proved open.

## Novelty and literature

**Versions read:**
- Csiszár–Narayan, IEEE T-IT 50(12) 2004, author copy (user.eng.umd.edu). Read: Theorems 1–4 and the
  statement of Theorem 4 including the $\tilde Z$ clause.
- VCKZ, arXiv:2112.00394v2 (26 Jul 2023), published as "Secret Key Agreement via Secure Omniscience",
  IEEE T-IT 69(12):8029–8053, Dec. 2023. I read §II (definitions, Theorem 1), §IV (Conjecture 1,
  Theorems 2–3) and the conclusion, which says that for PIN sources with cycles their aligned-omniscience
  strategy fails.
- Gohari–Anantharam Part I, 2008 Berkeley preprint. Read: Theorems 3–4 and Corollaries 1–2. The
  published IEEE T-IT 56(8) 2010 version was not read.
- Abstracts only:
  - VCKZ ITW 2022 (pp. 726–731), "Positivity of secret key capacity for hypergraphical sources with a
    linear wiretapper". It gives a single-letter capacity for *minimally connected* hypergraphical
    sources with a linear wiretapper; the full text is closed and was not read.
  - VCKZ ISIT 2021 (tree-PIN, pp. 1624–1629).
  - Poostindouz–Safavi-Naini arXiv:1903.06134 (tree-PIN with independent per-edge leakage).
  - Chan et al. arXiv:1910.01894 and 1904.11383 (rate-limited discussion and zero discussion, with
    helpers and wiretapper side information).

**Searches:** the arXiv API (all/abstract: "secure omniscience", "linear wiretapper", "wiretapper side
information", "finite linear source", "wiretap secret key capacity"), Crossref (author Vippathalla,
2019–2026), Semantic Scholar, and web search.

**Verdict:**
- No source states Theorem 1, the partition-completeness observation for $(q,m)=(2,3)$, or the $K_4$
  matching-XOR instance.
- The target's "previously only two-user FLS and tree-PIN were settled" needs a qualifier. VCKZ ITW 2022
  settles the capacity for minimally connected hypergraphical sources with a linear wiretapper. That
  class overlaps Theorem 1's but contains neither it nor the triangle/cycle cases.
- Novelty is probable but rests partly on an abstract-level check of the closed ITW 2022 paper.
- The target's citation should use the published T-IT title and venue, not only the arXiv title.

**Paper-worthiness (IEEE T-IT bar):**

| axis | score | reason |
|---|---|---|
| Correctness | 5/5 after repairs | |
| Novelty | 3 | |
| Significance | 2 | binary, three terminals, linear source and wiretapper; the new step beyond the prior in-repo framework is a four-subspace count |
| Exposition | 3 | |

This is **below the Note threshold as it stands**. A Note becomes plausible if one of the following is
added:
- an independently refereed affine-discussion capacity (codex Claim 1);
- a resolution of the $K_4$ matching-XOR instance, either a nonlinear scheme above $3/2$ or a converse
  below $2$;
- an all-$q$, $m=3$ capacity theorem.

*Strongest case for rejection:* the theorem combines a known converse (CN 2004 Theorem 4) with a
random-linear omniscience scheme. It is new only on a class too small (binary, $m=3$) to change the
general problem's status. The Lean gate is also unmet.

## References

- Target: [`2026-12-12-claude-opus-5-5-binary-three-terminal-linear.md`](2026-12-12-claude-opus-5-5-binary-three-terminal-linear.md).
  Prior attempt: [`2026-12-12-codex-new-r1-c.md`](2026-12-12-codex-new-r1-c.md).
- I. Csiszár and P. Narayan, "Secrecy capacities for multiple terminals," IEEE Trans. Inf. Theory,
  vol. 50, no. 12, pp. 3047–3061, 2004.
- P. K. Vippathalla, C. Chan, N. Kashyap, Q. Zhou, "Secret key agreement via secure omniscience," IEEE
  Trans. Inf. Theory, vol. 69, no. 12, pp. 8029–8053, 2023 (arXiv:2112.00394v2).
- P. K. Vippathalla, C. Chan, N. Kashyap, Q. Zhou, "Positivity of secret key capacity for hypergraphical
  sources with a linear wiretapper," Proc. IEEE ITW 2022, pp. 726–731 (abstract only).
- P. K. Vippathalla, C. Chan, N. Kashyap, Q. Zhou, "Secret key agreement and secure omniscience of
  tree-PIN source with linear wiretapper," Proc. IEEE ISIT 2021, pp. 1624–1629.
- A. A. Gohari and V. Anantharam, "Information-theoretic key agreement of multiple terminals—Part I,"
  IEEE Trans. Inf. Theory 56(8), 2010 (read: 2008 preprint).
- A. Poostindouz and R. Safavi-Naini, "Wiretap secret key capacity of tree-PIN," arXiv:1903.06134
  (abstract).
