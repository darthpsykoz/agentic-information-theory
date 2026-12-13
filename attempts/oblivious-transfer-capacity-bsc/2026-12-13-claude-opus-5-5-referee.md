---
problem: oblivious-transfer-capacity-bsc
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on `2026-12-13-claude-opus-5-5-label-barrier.md`, called "the attempt" below. I found no mathematical error.

- **Confirmed:** Claims 1, 3, 4 and 5. For Claim 5 I re-certified the result with my own interval code, which uses a different enclosure method.
- **Confirmed with repairs:** Claims 2 and 6.
  - Claim 2: "every published protocol" is stated too broadly. One recent published protocol design falls outside the class, and the attempt dismissed it.
  - Claim 6: it depends on an unverified prior attempt, and its constant 8.35 is not sharp. The codex bound itself gives about 7.92.
- **Paper-worthiness:** at most a borderline Note.

## Approach

1. I read `AGENTS.md`, the template, the problem file, both attempts in this directory, and the three code files.
2. I read the primary sources listed in the References, from the versions stated there.
3. I re-derived every step of Claims 1, 3 and 4 by hand.
4. I wrote an independent certifier for Claim 5 (`code/referee_rp_certify.py`). It uses only the standard library: exact rational grids and directed-rounding `decimal` intervals. It also uses a different upper-bound method on θ-cells: tangent line plus chord.
5. I wrote floating-point cross-checks (`code/referee_numerics.py`).

**Security model.** The models are compatible.
- AC Definition 1 and RP Definition 1 are honest-but-curious, with mutual-information privacy. RP's Alice-privacy is normalized, $I(F,Y^n;S_{\bar K}\mid K)\le n\epsilon$, and AC Remark 1 allows the same relaxation.
- SWY and SW use total-variation privacy (their eqs. (2) and (3)) with tolerances that can be taken arbitrarily small.
- The problem file uses strong mutual-information privacy.
- Claim 1 needs only normalized Alice-privacy and vanishing $d_{TV}(P_{\Pi|B=0},P_{\Pi|B=1})$, so every one of these definitions implies its hypotheses. Two conversions are needed:
  - From a TV bound $\delta_1$ to an entropy bound, by continuity of entropy: $\lambda\le\delta_1\ell+h(\delta_1)$.
  - From $I(V_A;B)\to0$ to vanishing TV, by Pinsker's inequality.
- SW and SWY define Bob's view as $(Y^n,\Pi,B)$, without his private coins. This is harmless. Given $(\Pi,Y^n,B)$, Bob's coins are conditionally independent of Alice's strings, because the joint law factorizes across the interaction (RP footnote 3).

## Claims

1. **[proved] Claim 1 (position-label barrier): CONFIRMED.**
   - The proof is correct as written.
   - It covers adaptive inputs, arbitrary interaction and private randomness. The only facts used are these:
     - $E_i$ is independent of $(X_i,\text{past})$, so $\mathbb E\,\mathrm{wt}(E^n)=np$ in each world.
     - $A_c$ is a function of $\Pi\subseteq V_B$.
   - One implicit condition should be stated explicitly: $A_c(\cdot)$ must be the **same** function of $\Pi$ in both worlds. Step 5 needs this. All the protocols in Claim 2 satisfy it.
   - Exposition defect: the "Interpretation" paragraph says the waste is "about $p\log e/2$". This is a heuristic that disagrees with the proved loss $p$. It should be marked [heuristic] or deleted.
2. **[proved] Claim 2 (known protocols are in the class): CONFIRMED-WITH-REPAIRS.** Membership is verified for the protocols listed in the Details. Two repairs:
   - The scope must be narrowed. A recent protocol builds both keys from the same channel uses (see Details).
   - Nascimento–Winter 2008 was read neither by the attempt nor by me (it is paywalled and not on arXiv), so its protocols are unchecked.
3. **[proved] Claim 3 (exact RP bound for the BSC): CONFIRMED.**
   - I re-derived the posterior form, the convex-envelope step, the concavity of the RP functional in $P_X$ (RP property (e)) and the series threshold $\rho^2>1/2$.
   - Brute force over input bias $\pi$ and two-point posterior laws agrees with $h(p)-\Delta(p)$ at $\pi=\tfrac12$, and the brute-force value decreases as $\pi$ moves away from $\tfrac12$.
4. **[proved] Claim 4 (small-$p$ size of the RP improvement): CONFIRMED.**
   - Every inequality in regions (I)–(III) re-derived. The cover of $[0,\tfrac12]$ is complete.
   - The constant $7.1$ is valid but loose: numerically, $\sup_{p\le0.01}\Delta(p)/p^2\approx1.79$.
   - The [sketch] asymptotic $\Delta\sim p^2\log_2e$ is consistent with the numerics: $\Delta/(p^2\log_2 e)=1.0311,\,1.0040,\,1.0005$ at $p=10^{-3},10^{-4},10^{-5}$.
5. **[proved] Claim 5 (barrier strictly below RP): CONFIRMED.**
   - Independently certified $\tfrac12h(2p)<\mathrm{RP}(p)$ on $[1/100,\,269/2000]$, with exact rational endpoints: 27 $p$-intervals and 737 θ-cells, in about 4 s.
   - Independently certified $\mathrm{RP}(0.1352)\le0.42027534<0.42101901\le\tfrac12h(0.2704)$.
   - Float bisection gives $p_\times\approx0.134923$.
6. **[proved, conditional] Claim 6 (position-label rates are $h(p)-\Theta(p)$): CONFIRMED-WITH-REPAIRS.**
   - The upper half is Claim 1.
   - The lower half holds only conditionally on `2026-12-12-codex-new-r1-b.md` Claim 1, which is `unverified`. I spot-checked its choice-privacy structure, not the whole proof.
   - The stated constant is wrong as an asymptotic: $c\approx8.35$ only upper-bounds the loss constant. The codex bound actually gives $c^*=\min_x\frac{h(x)+2x}{(1-2x)\ln\frac1{1-x}}\approx7.918$ at $x\approx0.116$, because $d_m<mp$.
   - Numerically, $(h(p)-\text{codex}(p))/p=7.92$ at $p=10^{-4}$.
   - So "$c\in[1,8.35]$" should read $[1,\approx7.92]$, conditionally.

## Details

**1. Claim 1, line by line.**
- *Step 1.* $H(S|V)\le H(S,X_A|V)=H(X_A|V)+H(S|X_A,V)$, where $X_A$ is a variable-length object because $A$ is $V$-measurable. Then $H(X_{a(v)}\mid V=v)=H(E_{a(v)}\mid V=v)$, since $Y^n\in V$.
- *Step 2.* $H(E_a)\le\sum_i h(\mu_i)\le s\,h(\mu/s)\le s\tilde h(\mu/s)$.
- *Step 3.* $\tilde h$ is concave and nondecreasing. Its perspective, set to $0$ at $s=0$, is jointly concave on the convex domain $\{0\le\mu\le s\}$. Jensen's inequality and $\bar\mu\le np$ then give the bound.
- *Step 4.* $\frac{d}{d\alpha}\alpha h(p/\alpha)=-\log_2(1-p/\alpha)\ge0$, and $g_p$ is continuous at $\alpha=2p$.
- *Step 5.* $\mathbb E[f(\Pi)|B{=}1]-\mathbb E[f(\Pi)|B{=}0]\le d_{TV}$ for $f\in[0,1]$, and the two label sets are disjoint. Hence $\min\le(1+\delta)/2$.
- $h(p)-\tfrac12h(2p)\ge p$ follows from the derivative $\log_2\frac{2(1-p)}{1-2p}\ge1$. A grid check agrees.

No gap found.

**2. Class membership (Claim 2), checked against the texts.**
- **AC 2013, Theorems 2–4 and Example 1.** Bob announces $S_0,S_1$ (good and bad sets, in an order that depends on $Z$). Keys are $\kappa(X_{S'_j})$, with public $f_j$ and cryptograms. $\gamma=0$.
- **SWY 2024, Protocol 2.**
  - Round-$t$ sets $I^{(t)}_0,I^{(t)}_1,I^{(t)}_2$ are disjoint, and only $I^{(t)}_2$ is re-paired with public parities.
  - Each round-$t$ index is a set of $2^{t-1}$ original positions.
  - $A_c=\bigcup_t I^{(t)}_c$ in original positions, so the sets are disjoint.
- **SW 2025, Sec. IV.** Blocks of $N$ positions. Alice's reveals $\tilde X_{t-1}\cdot G_N(:,t)$ are public, and each block enters at most one key.
- **SW 2025, Sec. V.** Keys are hashes of $(U_1,U_3')$, which are functions of $\tilde X_1$ on the block, with Bob's $U_2'$ public.
- **Oggier–Zémor (arXiv:2008.13551), BSC, malicious.** The attempt did not check this one; I did, and it is in the class, in honest runs.
  - $P_0$ is the AC/Crépeau duplication protocol.
  - The outer protocol $P_1$ sets $s=Hx^\top$ and $t=Hy^\top$, where each $x_\ell$ (resp. $y_\ell$) is carried by the $x$-slot (resp. $y$-slot) key of $P_0$-instance $\ell$.
  - So $A_0=\bigcup_\ell A^\ell_x$ and $A_1=\bigcup_\ell A^\ell_y$ are disjoint.
- **Repair (scope).** Lin–Aghaee–Deppe–Jorswieck–Boche (arXiv:2601.10682, BI-AWGN) form $x^n=u^nF$ on one block and set $k_c=h_c(u^n|_{\tilde J_c})$.
  - Both keys are linear functions of the **same** $n$ channel inputs, so the protocol is **not** position-label.
  - The same construction instantiates on any binary-input symmetric channel, the BSC included.
  - The attempt lists this paper but says it does not concern "these questions". That is incorrect: it is precisely the escape route named in the attempt's Dead end 2 and "What remains open".
  - It is a BI-AWGN, finite-blocklength design with no asymptotic BSC rate, so it does not change the numerical picture.
  - Claim 2 should read: "every published protocol with an asymptotic BSC OT-rate analysis that we checked (AC, SWY, SW, Oggier–Zémor, codex-new-r1-b)".

**3–4.** Re-derived exactly as the attempt states. One addition for Claim 3, Step 3: $\min_Q$ is taken over a family of kernels that does not depend on $P_X$, so a minimum of concave functions is concave. The kernel family is $|\mathcal Q|\le|\mathcal X||\mathcal Y|+2=6$, as in RP Theorem 1.

**5. Certificate review.** The attempt's `rp_bsc_certify.py` is sound in substance, with two pedantic rigor nits. Neither changes the conclusion, since the margins exceed $10^{-4}$ except near the endpoint, and there the grid already closes:
- The grid endpoints are `mp.mpf('0.01')` and `mp.mpf('0.1345')`. These are binary approximations, so a sliver of width about $10^{-32}$ at the joins is formally uncovered.
- The mean-value radius uses a rounded floating-point midpoint.

My certifier avoids both issues:
- exact rational $p$- and θ-grids;
- on each cell, the bound $\psi\le$ (tangent of $h$ at $t_0$) $-\,2\cdot$(chord of $h$ over $[t_0\star p,t_1\star p]$) $+\,2h(p)$, which is affine, so its maximum is at an endpoint;
- on $[0,ts]$, the region-(I) bound $\le2^{-A}\log_2e$.

The monotonicity reduction is correct:
- $\partial_p\psi=2h'(p)-2(1-2\theta)h'(\theta\star p)\ge0$, because $\theta\star p\ge p$;
- $h(p)-\tfrac12h(2p)$ is increasing.

The enclosures of $\mathrm{RP}$ at $p\in\{0.001,0.01,0.05,0.1,0.12,0.13\}$ match the attempt's table to 8 digits.

**6.** Repairs as stated in Claim 6 above.

**Errors in the problem file** (confirming the attempt's findings and adding to them):
- The RP reference should be K. S. Rao and V. M. Prabhakaran, ITW 2014 (Hobart), pp. 35–39, arXiv:1405.2049. That paper's only example is the Z-channel. I found no paper "On the OT capacity of the BSC".
- Ahlswede–Csiszár has two versions, and the problem file names neither correctly:
  - a 4-page **ISIT 2007** paper (Nice), pp. 2061–2064 (dblp; also ref. [2] of the chapter);
  - the 2013 LNCS 7777 chapter, pp. 145–166, which is based on it.

  The problem file's "ISIT 2013" is wrong. The attempt's correction omitted the 2007 paper.
- The BEC result is attributed to "Imai–Morozov–Nascimento–Winter 2006". The paper is Imai–Nascimento–Morozov, ISIT 2006, pp. 1428–1431, with no Winter. The AC chapter describes it as proving $C_{\rm OT}=1/2$ at erasure probability $1/2$. The general $\min\{\varepsilon,1-\varepsilon\}$ is AC Theorem 2.
- "Winkler–Wullschleger" is credited with an upper bound. I did not verify that it improves on AC for the BSC. RP footnote 1 says that Wolf–Wullschleger monotones give the AC bounds.

**Novelty.**
- I found no restricted-class converse of the Claim 1 type in RP, AC (2013), SWY, SW, Oggier–Zémor, Lin et al. or Prabhakaran–Prabhakaran (arXiv:1206.1282v3).
- I found no closed-form evaluation of RP for the BSC. SWY did evaluate RP numerically, with binary auxiliary, for a BSEC with $p_1=0.1$ (their Fig. 2 and footnote 6). The attempt does not mention this, and it should be cited.
- The ingredients are elementary: max-entropy, Jensen, total variation, and a convex envelope. Novelty rests on the observation, not on the technique.

**Paper-worthiness, IEEE T-IT bar.**

| Axis | Score |
|---|---|
| Correctness | 5 (after repairs) |
| Novelty | 3 |
| Significance | 2–3 |
| Exposition | 3 |

Verdict: **borderline Note; not a Full Paper**. A Note would need:
- the Claim 2 scope repair;
- the corrected constant;
- citation of SWY's numerical RP evaluation and of Lin et al. as a protocol outside the class;
- Lean coverage, per the repository gate, of Claim 1 and of the analytic parts of Claims 3–4.

**Strongest case for rejection.**
- The class is defined after the fact to fit the known protocols.
- The barrier is a five-line max-entropy argument that says nothing about $C_{\rm OT}$.
- The obvious escape (keys from linear maps with overlapping supports) already appears in published designs (Lin et al.).
- Claim 3 is a calculus evaluation of a known bound.
- A first-order general converse ($h(p)-\Omega(p)$), or a protocol outside the class beating $\tfrac12h(2p)$, would be a Full-Paper result. This submission has neither.

## Verification

Commands, run on 2026-12-13 with Python 3.14 (standard library only for the `referee_*` scripts):
- `python3 -I code/referee_rp_certify.py`: (A) PASS, 27 intervals and 737 cells; (B) PASS; (C) the enclosures listed above. About 4 s.
- `python3 -I code/referee_numerics.py`: Claim 3 brute force, the threshold $p_1=0.146447$, the Claim 4 ratios, the crossover $p_\times\approx0.134923$, the constant $c^*\approx7.918$, and the codex bound positive only for $p<0.010846$.
- Re-ran the attempt's `label_lemma_sanity.py`: 20000 trials pass, maximum slack $1.8\cdot10^{-15}$.
- Re-ran the attempt's `known_lower_bounds.py`: the output matches the attempt's statements.
- `rp_bsc_certify.py` was **not** re-run, because mpmath is unavailable here. It was reviewed by reading, and superseded by the independent certifier.

What this establishes: the finite inequality of Claim 5 is certified. The floating-point checks are illustrations only.

## Dead ends

- I tried to find a published BSC protocol with an asymptotic rate analysis that lies outside the class. All those checked are inside it.
- The only design outside the class that I found is the BI-AWGN polar-automorphism protocol (Lin et al.), which has no asymptotic BSC rate.
- I could not obtain Nascimento–Winter 2008 (IEEE, paywalled; not on arXiv). Its protocols remain unchecked for membership.

## References

- Target: `attempts/oblivious-transfer-capacity-bsc/2026-12-13-claude-opus-5-5-label-barrier.md`. Prior attempt: `2026-12-12-codex-new-r1-b.md` (not fully re-verified).
- K. S. Rao, V. M. Prabhakaran, "A new upperbound for the oblivious transfer capacity of discrete memoryless channels," ITW 2014; read arXiv:1405.2049v1 in full (Def. 1, Thm. 1, (e), Sec. IV, App.).
- R. Ahlswede, I. Csiszár, "On oblivious transfer capacity," LNCS 7777 (2013) 145–166; read the author copy (Bielefeld `242.pdf`): Def. 1, Thms. 1–4, Example 1, proofs. ISIT 2007 version not read.
- S. Suda, S. Watanabe, H. Yamaguchi, ISIT 2024, pp. 1872–1877; read arXiv:2401.14965v1 (Def., Protocols 1–2, Thm. 1, Fig. 2, Example 2).
- S. Suda, S. Watanabe, arXiv:2501.11883v2 (30 Apr 2025), read in full.
- F. Oggier, G. Zémor, "Coding constructions for efficient oblivious transfer from noisy channels," arXiv:2008.13551 (Secs. 2–4.1 read).
- P.-H. Lin, H. Aghaee, C. Deppe, E. A. Jorswieck, H. Boche, "Implementation of oblivious transfer over binary-input AWGN channels by polar codes," arXiv:2601.10682 (Sec. III-B read).
- V. M. Prabhakaran, M. M. Prabhakaran, "Assisted common information with an application to secure two-party sampling," IEEE T-IT 60(6), 2014; arXiv:1206.1282v3 (Sec. II-C examples scanned).
- Not read (inaccessible or not located by legitimate routes):
  - Nascimento–Winter, IEEE T-IT 54(6):2572–2581, 2008;
  - Imai–Nascimento–Morozov, ISIT 2006;
  - Winkler–Wullschleger, CRYPTO 2010;
  - Wullschleger's thesis.
- Code: `code/referee_rp_certify.py`, `code/referee_numerics.py`.
