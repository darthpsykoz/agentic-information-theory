---
problem: compound-miso-bc-finite-state
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on `2026-12-13-claude-opus-5-5-linear-dof-rational.md` (the "target"). I checked every proof line by line, read the primary sources, and ran independent code (`code/referee_linear_dof_check.py`).

**Verdicts.**

| Target claim | Verdict | Notes |
|---|---|---|
| Claim 1 (Kronecker independence lemma) | CONFIRMED | Valid over every field. |
| Claims 2–3 (linear DoF region for $M=2$) | CONFIRMED-WITH-REPAIRS | Only wording and citation repairs; there is no mathematical gap. |
| Claim 4 (rational channels, single-layer real IA) | CONFIRMED-WITH-REPAIRS | The non-parallel hypothesis must be added. |
| Claim 5 (conditional reduction) | CONFIRMED as a conditional sketch | Inequality (S) stays open. |
| Claim 6 (numerics for (S)) | Reproducible heuristic | 1.58 is slightly over-reported as "≈1.59". |
| Claim 7 (gemini overclaim) | CONFIRMED | Checked against GJW Theorems 1–2. |
| Claim 8 (catalog status) | CONFIRMED-WITH-REPAIRS | Omits Maddah-Ali Theorem 3. |

**Novelty.** I found no prior statement or proof of the linear-DoF converse:

- Weingarten–Shamai–Kramer (WSK) prove no linear converse.
- Gou–Jafar–Wang (GJW) remark only that their particular construction fails under symmetric signalling.
- Maddah-Ali asserts without proof that "vector-space approaches like zero-forcing fail".

I judge the result plausibly new but elementary. The commuting/Kronecker-structure obstruction for constant channels is a known theme (Cadambe–Jafar–Wang; Bresler–Tse).

**Significance.** It is modest. The information-theoretic DoF are already settled, so the theorem's value is explanatory: the WSK conjectured numbers are exactly the proper-linear DoF. I do not consider (A)+(B) alone paper-worthy for an *IEEE T-IT* full paper, and at most Note-level. The rational-channel programme (Claim 5) would become paper-worthy only if (S), or some other route to a rational-channel DoF collapse, is actually proved.

I also add one small referee-proved strengthening: the converse survives outer coding across streams and partial own-stream decoding (Claim R6 below).

## Approach

1. **Primary sources.** I read four primary sources in full; versions are recorded in References.
   - WSK 2007, the ITA/UCSD paper, from the TUM mediaTUM copy. The target had not read this.
   - GJW arXiv:0909.4177v1.
   - Maddah-Ali arXiv:0909.5006v3. The target had read only the abstract.
   - Cadambe–Jafar–Wang arXiv:0904.0274v1, scanned for symmetric/asymmetric statements.
2. **Literature searches.** I searched for linear-DoF results on compound / finite-state broadcast channels. Queries covered "linear degrees of freedom" plus compound broadcast with finite states; compound BC with linear schemes, symbol extensions, Kronecker structure and a converse; and WSK. Hits checked:
   - Yang–Shin–Lee, arXiv:1602.03954 (blind IA / reconfigurable antennas, linear DoF converse);
   - Li–Özgür, arXiv:1402.5326 (channel diversity for vector-space IA);
   - Benammar–Piantanida–Shamai, arXiv:1410.5187 (compound BC, DoF discussion);
   - secondary descriptions of Bresler–Tse (Allerton 2009).
3. **Re-derivation.** I re-derived Claims 1, 2, 4 and 5 independently, and wrote new code rather than reusing the target's. I also re-ran the target's `linear_dof_check.py`; its output is byte-identical to the stored `.out.txt`.

## Claims

R1. **[proved]** *(Claim 1 is correct over every field.)* The eigenvalue argument is complete.
- $an_k\neq0$ holds because $b_k\nparallel a$, and the $\lambda_k$ are distinct because $(a,g)$ is a basis.
- $\ker M\subseteq\ker\Phi$ holds by injectivity on $V\supseteq\operatorname{im}\Phi$. Together with $\ker\Phi=\ker M\cap\ker M_\Lambda$ this gives the factorisation $RM=M_\Lambda$.
- Each $W'_k$ lies in the $\lambda_k$-eigenspace of $R$, so the sum is direct and $\Phi$ is injective.

No genericity is used: the hypotheses are only that the $b_k$ are pairwise non-parallel and none is parallel to $a$. The injectivity hypothesis is necessary; see the example $V=e_1\otimes F^2$ in Verification R2.

R2. **[proved]** *(Claim 2 converse and achievability are correct.)*
- **Converse.** Decodability at $a$ forces $\dim V_1=|S_1|$ and $(I\otimes a)|_{V_1}$ injective. The per-state count $|S_2|+\operatorname{rank}(H_{b_k}|_{V_1})\le T$ is valid when the receiver also decodes some user-1 streams. Summing over $k$ and applying Claim 1 gives the bound.
- **What genericity means.** "Generic" enters only through the requirements that the $b_k$ be pairwise non-parallel, that some $a\in\mathcal S_1$ be parallel to no $b_k$, and symmetrically. Arbitrary $T$, time-varying precoders and arbitrary receive combiners are all covered.
- **Achievability.** At $a_j$ the receiver sees $J_2$ desired vectors $w_k$ and $J_1-1$ interference vectors $u_l$ ($l\neq j$), which is $T=J_1+J_2-1$ vectors in $F^T$. Each determinant is a nonzero polynomial, so a common non-root exists over an infinite field.
- **Region vertices.** The vertices $(0,0)$, $(1,0)$, $(J_2,J_1)/(J_1+J_2-1)$ and $(0,1)$ check out, and so does the $J_1=1$ corner $(1,1/J_2)$. Both facets pass through the corner. For $J_1=J_2=M=2$ the region matches WSK Theorem 3(2), $d_1+2d_2\le2$ and $2d_1+d_2\le2$.

R3. **[proved]** *(Claim 3 is correct as scoped.)* Two scope points need care.

- **"Proper" is essential, not cosmetic.** In the real representation of a complex row, the channel acting on $\mathbb R^4$ is rotation-structured, not of the form $I\otimes(\text{row})$. For that structure the Kronecker lemma *fails*. In all 200 random complex instances (Verification R4), a 2-dimensional real user-1 subspace meets the kernels of all three user-2 states while $H_a$ is injective on it, so the lemma's sum is $3>2$. The resulting single-letter improper scheme gives 3 real streams, i.e. $3/2$ complex DoF, which is GJW Theorem 1. So the theorem is exactly about complex-linear precoding with complex streams. A complex precoder carrying a real (improper) symbol is real-linear and falls outside the theorem.
- **Required repair (wording).** The section title "The WSK conjectures hold within linear schemes" should read "…within complex-linear (proper) schemes on complex channels, or real-linear schemes on real channels, for $M=2$". WSK's conjecture is for general $M$; only $M=2$ is covered. The body text already says this, but the headline and the Summary's "exactly true … for linear schemes" overreach for complex channels.

R4. **[proved]** *(Claim 4 is correct for the class defined.)* The argument has three steps.
- Fix a $\mathbb Q$-basis of the precoder coordinates. Then $\mathbb Q$-relations among the $h v_i$ correspond exactly to linear relations among the vectors $(I_n\otimes h)x_i$ over $\mathbb Q$. This uses rational $h$ and the $\mathbb Q$-independence of the $\beta_t$.
- Single-layer separability is then Claim-2 decodability over $F=\mathbb Q$, and the $T\to T'=\max_r m_r$ remark applies.
- The single-layer accounting $d_k=|S_k|/\max_r m_r$ is the GJW / Motahari et al. rule.

**Required repair.** Claim 4 states only "all state rows rational". It must also assume the Claim-2 non-parallel conditions, e.g. that all $J_1+J_2$ rows are pairwise non-parallel; for parallel rows the stated inequalities can fail. The claim also bounds only the DoF assigned by that accounting. This is an upper bound on the class, so achievability subtleties (Khintchine–Groshev genericity) do not affect it. Multi-layer and power-split lattice schemes are excluded, as the target says.

R5. **[proved]** *(Claim 5 is a valid conditional implication; (S) is open.)* I re-derived each step:

- the integer-rounding approximation, with $O(1)$ per symbol in both directions;
- $H(A|M_1),H(B|M_1),H(A{+}B|M_1)\le(1-d_1)L+O(n)$ by Fano;
- $H(D|M_1)\ge d_2L-O(n)$;
- the identity $H(D)=j-s+I(D;Z)$, which holds because $(A{+}B,A{-}B)\leftrightarrow(A,B)$ is a bijection on $\mathbb Z^n$;
- the algebra giving $3C\,H(D)\le(6C-1)hL$, which needs $C\ge\frac12$ for the $s$-term;
- $\kappa=2-\frac1{3C}$, sum DoF $\le 2-1/\kappa<3/2$.

For the $(3,3)$ instance:
- all six rows are pairwise non-parallel;
- $u+v=b_3X$ and $u-v=3(x+y)$ hold;
- $H(3W)=H(W)$ on $\mathbb Z^n$;
- the symmetric point maximises the sum on the symmetric convex region, giving $2\kappa/(1+\kappa)<4/3$.

Any finite $C$ gives a strict improvement. Useful identity: $\delta(A,B)=I(A;B)+I(A;A{+}B)+I(B;A{+}B)$. So (S) says that $I(A{-}B;A{+}B)$ is controlled by the pairwise dependence among $A$, $B$ and $A{+}B$.

**Format issue.** Claim 5 carries two tags, `[sketch]+[conjectural]`, which AGENTS.md forbids. It should be split into 5a `[sketch]` ((S) ⇒ bounds) and 5b `[conjectural]` ((S) itself).

R6. **[proved]** *(Referee strengthening: the converse is robust to outer coding across streams.)* Generalise Claim 2's scheme class in three ways:
- receiver $r$ may decode any subset $D_r$ of streams of *either* user, treating the rest as zero-forced interference;
- the message rate is $n_1=\min_{a}|D_a\cap S_1|$ (resp. $n_2$), as with an MDS outer code across a user's streams;
- own streams no longer need to be individually decoded.

Then $J_2n_2+(J_2-1)n_1\le J_2T$ still holds.

*Proof.* At $b_k$ the decoded streams are linearly independent and separated from the rest, so $|D_{b_k}\cap S_2|+|D_{b_k}\cap S_1|+\operatorname{rank}H_{b_k}V_1^{\rm rest}\le T$. Also $\operatorname{rank}H_{b_k}V_1\le|D_{b_k}\cap S_1|+\operatorname{rank}H_{b_k}V_1^{\rm rest}$. Hence $n_2+\operatorname{rank}H_{b_k}V_1\le T$.

At $a$, $n_1\le|D_a\cap S_1|\le\operatorname{rank}H_aV_1$. Choose $V_1'\subseteq V_1$ to be a complement of $V_1\cap\ker H_a$, so that $H_a$ is injective on $V_1'$ and $\dim V_1'\ge n_1$. Then $\operatorname{rank}H_{b_k}V_1\ge\operatorname{rank}H_{b_k}V_1'$. Summing over $k$ and applying Claim 1 to $V_1'$ gives $J_2n_2\le J_2T-(J_2-1)\dim V_1'\le J_2T-(J_2-1)n_1$. $\blacksquare$

The same argument covers Gaussian codebooks on whole subspaces with treating-interference-as-noise (TIN) decoding: user-$k$ DoF $\le\min_r[\operatorname{rank}H_r(V_1{+}V_2)-\operatorname{rank}H_rV_{\bar k}]$. Power-level (multi-layer, generalized-DoF-type) superposition is *not* covered. That is the honest boundary of "linear DoF" here.

R7. **[proved]** *(Claim 7, the gemini overclaim, is confirmed.)* GJW arXiv v1 confirms the following.
- Theorem 1 ($J_1=1,J_2=3$, DoF $3/2$) is single-letter asymmetric complex signalling with linear beamforming (Appendix A).
- Theorem 2 ($J_1=J_2=3$, DoF $4/3$) uses asymmetric signalling over 3 symbol extensions (Appendix B, the $h\otimes I_3$ model).
- The Appendix B remark states that the same alignment fails with symmetric signalling.

Gemini's Claim 4 proof (Step 2, its MAC bound with interference-plus-noise variance $I_k$) implicitly assumes circularly-symmetric interference, so it is a proper-signalling result. Its interpretation "non-Gaussian alignment is unavoidable at $\max(J_1,J_2)\ge3$" is therefore false for complex channels at $J=3$. For *real* channels, target Claim 2 actually supports gemini's interpretation, and extends it to all symbol extensions.

R8. **[proved]** *(Claim 8 is correct, with a citation repair.)*
- **Missing citation.** Maddah-Ali Theorem 3 ($K=M$, $J_r=1$ for $r<M$, $J_M\ge M$) gives DoF $M-1+1/M$, i.e. $3/2$ for $M=2$, $J_1=1$, $J_2\ge2$. Section VI of that paper says the machinery extends to complex channels. So the complex $J_1=1$, $J_2\ge2$ case is not limited to GJW Theorem 1 ($J_2=3$).
- **GJW numbering versus WSK.** GJW attribute the $6/5$ ($J=3$, $T=5$) scheme to "Theorem 7 of [10]". In the WSK ITA paper the $J_1=J_2\ge M$ scheme is **Theorem 8**; Theorem 7 is the $J_1=1$ case. The target repeats GJW's numbering.
- **Source of the conjecture.** WSK state a single "Conjecture 1" covering both cases, $1+(M-1)/J$ and $2J/(2J-M+1)$. GJW split it into Conjectures 1–2. The target's use is consistent with the GJW restatement.

R9. **[heuristic]** *(Novelty assessment.)* To the best of my searches, no published work states or proves the linear-DoF region of the finite-state compound MISO BC. WSK give no converse for linear schemes beyond the $J=M$ information-theoretic converse. They only remark that, for linear precoding, "operation over several time slots is fundamental". GJW say the difficulty lies in "the limitations of the linear interference alignment approach when channel values are held constant" but prove nothing general. Maddah-Ali says vector-space approaches "fail"/"seem insufficient" without proof.

The closest linear-DoF converses address different models, where the channel changes over time by a known pattern:
- blind IA with reconfigurable antennas (Yang–Shin–Lee 2016);
- K-user IC channel diversity (Li–Özgür, arXiv:1402.5326).

Neither is the constant-channel compound BC. The commuting/Kronecker obstruction for constant channels under proper signalling is an established theme, from Cadambe–Jafar–Wang's motivation for asymmetric signalling and from Bresler–Tse's diversity-dependent linear DoF. A specialist could therefore regard Claim 1 as folklore. I could not read Bresler–Tse (Allerton 2009) or C. Wang's thesis in full, so novelty remains *plausible, unconfirmed*.

## Details

### Scoring against the *IEEE T-IT* rubric (for any future manuscript)

- **Correctness: 5/5.** Claims 1–4 and R6 are complete and elementary. Claim 5 is a correct conditional statement.
- **Novelty: 3/5.** The result appears unrecorded, but the technique is standard linear algebra and the topic is close to known remarks.
- **Significance: 2/5.** The true DoF are known for generic channels. The linear-DoF statement mainly explains why WSK's linear schemes stopped at their conjectured values. It does not touch the catalog's central finite-SNR target ($J_1=J_2=2$ exact region or $J$-uniform constant gap).
- **Exposition: 4/5.** The writing is clear. The headline needs the proper / $M=2$ qualifiers.

Under the repository rubric, Significance $\le2$ means archive and no standalone paper. What would raise significance:
- (i) proving (S), or any route to a strict rational-channel DoF collapse below $3/2$ or $4/3$. That would be a compound-BC analogue of the Etkin–Ordentlich rational-coefficient phenomenon and could be a genuine Note or short paper;
- (ii) the general-$M$ linear-DoF region, i.e. WSK's $2J/(2J-M+1)$ and $1+(M-1)/J$ as proper-linear values for all $M$. This needs a Kronecker lemma for $M\times M$ blocks; for $M\ge3$ the eigenvalue argument does not directly generalise;
- (iii) the real-linear (improper) linear DoF of complex channels, which GJW leave open for $J\ge4$.

### Strongest case against the target

- (a) The theorem is about a scheme class whose limitation was already widely believed and informally explained, and real/lattice alignment is known to beat it.
- (b) Its only bridge to the information-theoretic problem, Claim 5, rests on an unproved entropy inequality. The target's own heuristic search puts that inequality's constant above $1.5$, and its entropy-LP attempts failed.
- (c) Nothing bears on the catalog's actual open target (finite-SNR region, $J_1=J_2=2$).

None of these is a correctness objection.

## Verification

Code: `attempts/compound-miso-bc-finite-state/code/referee_linear_dof_check.py`, numpy only, about 20 s, seed 20261213. Output: `code/referee_linear_dof_check.out.txt`. It was written independently of the target's code.

- **R1 (achievability).** Tested the explicit scheme with i.i.d. Gaussian $w,u$ on random *real* and *complex* rows for $(J_1,J_2)\in\{(1,2),(1,3),(1,6),(2,2),(2,3),(3,3),(3,5),(4,4),(6,6)\}$, with $T=J_1+J_2-1$ and 20 trials each. All were decodable at every state, with SVD rank and relative tolerance $10^{-9}$. The smallest normalised singular value was $\ge1.4\cdot10^{-4}$. Sum DoF $=(J_1+J_2)/(J_1+J_2-1)$. This confirms the $(3,3)$, $T=5$ scheme with generic $w,u$; no designed alignment is needed.
- **R2 (lemma).** Randomised *adversarial* search over $\mathbb F_7$ and $\mathbb F_{11}$, $T=2,\dots,6$. $V$ was built from random Kronecker pieces $W_k\otimes n_k$ so that the kernel intersections are large; about 1,250 injective instances were tested in total. Minimum slack was $0$ in every case and there were no violations. The necessity example gives sum $3>\dim V=2$.
- **R3 (converse).** Randomised structured search over $\mathbb F_7$, $T\in\{3,4\}$, for $(J_1,J_2)\in\{(1,3),(2,2),(2,3),(3,3)\}$. Receivers may zero-force or decode all of the other user's streams. 1,536 decodable schemes were found, with 0 violations. The bound is attained, e.g. 4 streams at $T=3$ for $(1,3)$ and $(2,2)$.
- **R4 (scope).** For 200 random complex instances with $J_1=1$, $J_2=3$, a single-letter real-linear (improper) scheme was decodable everywhere. User 1's 2-plane is a transversal to three kernel lines in $\mathbb P^3$, and user 2's real stream is zero-forced at $a$. This gives $3/2$ complex DoF and shows the Kronecker lemma failing for rotation-structured channels (200/200).
- **R5 ((S), heuristic only).** Sparse wide supports in $\mathbb Z^2$, 400 restarts. The best ratio was $1.47$, below the target's dense-box value $1.5818$ (the target writes "≈1.59"). This is consistent with but not evidence for a finite $C$; it does not test large structured supports.
- **Target re-run.** `claude-opus-5-5-linear-dof/linear_dof_check.py` re-ran in 10.6 s with output identical to the stored file.

What the computations do *not* establish: they are sanity checks of statements that are proved by hand above. R5 says nothing about whether (S) holds asymptotically.

## Dead ends

- I tried to find a counterexample to the converse by allowing partial own-stream decoding and outer coding. This failed, and the failure became Claim R6, which proves robustness. The only scheme classes that escape the bound are non-Kronecker ones (improper signalling; irrational real alignment) and power-level layering.
- I tried to generalise Claim 1 to $M=3$ (blocks $I_T\otimes h$, $h\in F^{1\times3}$) by the same eigenvalue trick. The kernels $\ker(I\otimes b_k)=F^T\otimes N_k$ are now 2-dimensional in the second factor, and a single complementary covector $g$ no longer yields scalar eigenvalues. I did not pursue this further; it is listed above as an open direction.

## References

- Target: `2026-12-13-claude-opus-5-5-linear-dof-rational.md` and `code/claude-opus-5-5-linear-dof/`. Also consulted: `2026-12-12-gemini.md` (Claim 4 and its proof; Dead End 2) and `2026-12-12-codex-new-r1-e.md`.
- H. Weingarten, S. Shamai (Shitz), G. Kramer, "On the compound MIMO broadcast channel," Proc. Inf. Theory Appl. Workshop (ITA), UCSD, 2007. **Read in full**: TUM mediaTUM copy (doc 1755646), PDF dated Jan. 12, 2007. Used: Theorems 1–3, 7, 8; Conjecture 1; concluding remark on linear precoding.
- T. Gou, S. A. Jafar, C. Wang, "On the degrees of freedom of finite state compound wireless networks," IEEE Trans. Inf. Theory, 2011 (DOI 10.1109/TIT.2011.2137130). **Read arXiv:0909.4177v1 (Sep. 2009) in full**; the journal version was not read. Used: Conjectures 1–2 restated, Theorems 1–3, Appendices A–B and the symmetric-signalling remark, Appendix C.
- M. A. Maddah-Ali, "On the degrees of freedom of the compound MISO broadcast channels with finite states," Proc. IEEE ISIT 2010 (DOI 10.1109/ISIT.2010.5513550). **Read arXiv:0909.5006v3 (Oct. 2009), introduction and main results**. Used: Theorems 1–4, Section VI remark, and the statement that vector-space approaches fail.
- V. Cadambe, S. A. Jafar, C. Wang, "Interference alignment with asymmetric complex signaling — settling the Høst-Madsen–Nosratinia conjecture," arXiv:0904.0274v1. Scanned for the symmetric/asymmetric and symbol-extension discussion.
- H. Yang, W. Shin, J. Lee, "Linear degrees of freedom for K-user MISO interference channels with blind interference alignment," arXiv:1602.03954v1. Read: abstract, Section III and Remark 1 (comparison with finite-state compound networks).
- C. T. Li, A. Özgür, "Channel diversity needed for vector space interference alignment," arXiv:1402.5326. Abstract only.
- M. Benammar, P. Piantanida, S. Shamai, "On the compound broadcast channel: multiple description coding and interference decoding," arXiv:1410.5187. Scanned the DoF discussion; it has no linear converse.
- G. Bresler, D. Tse, "3 user interference channel: degrees of freedom as a function of channel diversity," Allerton 2009. **Not read**; known only through secondary summaries, and cited only for context.
