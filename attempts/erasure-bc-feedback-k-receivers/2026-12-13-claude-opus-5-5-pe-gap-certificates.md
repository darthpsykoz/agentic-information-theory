---
problem: erasure-bc-feedback-k-receivers
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

I did not determine the four-receiver capacity region. I prove, with exact rational LP-duality certificates, that Wang's (2012) packet-evolution (PE) inner bound misses the permutation outer bound at explicit spatially independent four-receiver channels. The gap holds for every one of the 414,720 admissible orderings and for their convex hull, and the certified deficiency reaches 1.273%. This contradicts Wang's report that no gap above LP precision was ever found. Two further facts limit what Shannon-type converses can do here. Stage-wise Shannon and erasure-ratio LPs collapse to the single-stage LP (proved). The single-stage LP reproduces the permutation bound at every vertex tested, on about 4,000 random correlated channels (numerical). I also checked both earlier attempts and correct three errors in the gemini attempt and the problem file.

## Approach

The gemini attempt (`2026-12-12-gemini.md`) exhibits a "critical vertex" $R^*(\varepsilon)$ of the permutation outer bound. At this vertex, immediately decodable XOR queue schemes fall short. Its Claim 2 also shows that schemes sending every fresh symbol uncoded fall short in a narrow parameter set. Wang's PE schemes use code alignment and are strictly more general than immediately decodable XOR, and Wang's numerical experiments found no gap at all. Whether the gap survives code alignment is therefore the first question. If it does, Wang's empirical claim is wrong at explicit points, and the remaining question is sharply isolated: does coding fresh packets help, or is the outer bound loose?

I then tried the converse side, attempting to beat the permutation bound with LPs built from Shannon inequalities and erasure-ratio inequalities, including multi-stage versions meant to capture causality (Claims 4–5). This is where the direct attempt stalled.

**Notation.** Receivers are $0,1,2,3$, with problem-file receiver $i+1$ written as $i$. A *reception law* is $\Pr[\text{the set of receivers that get the slot} = S]$. $p(S)=p_\cup(S)$ is the probability that some receiver in $S$ receives. In the gemini ordering, $R^*(\varepsilon)$ is the unique point at which the four permutation facets $(1,0,2,3),(2,0,1,3),(2,1,0,3),(3,1,0,2)$ are tight. "$t_{\mathcal R}(R)$" means $\max\{t: tR\in\mathcal R\}$, and the deficiency is $1-t$, which is Wang's metric $\mathrm{def}_i$.

## Claims

1. **[proved]** *(Certified PE gap.)* Let $\Lambda^{\mathrm{relax}}$ be the region defined by constraints (6)–(11) of Wang's Proposition 3, with the ordering-dependent constraint (12) dropped. This region contains $\Lambda_l$ for every cardinality-compatible ordering $l$, and hence contains Wang's Corollary-1 inner bound $\mathrm{Co}(\bigcup_l\Lambda_l)$. For each channel below, $R^*$ lies on the permutation outer bound (exact: all 24 permutation functionals are $\le1$, and four equal $1$). An exact rational dual vector $y\ge0$ with $A^{\mathsf T}y\ge e_t$ certifies $t_{\Lambda^{\mathrm{relax}}}(R^*)\le B<1$:

   | channel | certified $1-B$ (PE deficiency at $R^*$) | gemini $T_1+T_2^{\rm Sh}$ at $R^*$ |
   |---|---|---|
   | indep. $\varepsilon=(1/5,2/5,3/5,4/5)$ | $\ge 0.0714\%$ | 0.99832 |
   | indep. $(17/20,9/10,93/100,97/100)$ | $\ge 0.2389\%$ | 0.97768 |
   | indep. $(1/4,9/10,97/100,98/100)$ | $\ge 0.1986\%$ | **1.00077** |
   | indep. $(23/25,197/200,989/1000,991/1000)$ | $\ge 1.0855\%$ | 0.98769 |
   | indep. $(0.984,0.997,0.998,0.998)$ | $\ge 1.2734\%$ | 0.98701 |
   | exclusive reception, $q=(16,3,2,2)/23$ (correlated) | $\ge 1.2844\%$ | 0.98668 |

   So Wang's PE inner bound does not contain the outer-bound vertex $R^*$ at these channels, under any ordering and after convex hull.
2. **[heuristic]** *(Numerical, not certified.)*
   - **The gap is not an artifact of ordering.** HiGHS gives the same value, to $10^{-15}$, for the relaxed LP and for Wang's own §VI-D lexicographic ordering. Constraint (12) therefore does not bind at these points.
   - **Agreement with gemini.** The six values coincide with the gemini immediately-decodable-XOR values in its Claim 3. In Wang's metric, gemini's "+1.3011% heavy-erasure limit" is a deficiency of $1.2844\%$, because $1/(1-0.012844)-1=0.013011$.
   - **Wang's own experiment is reproduced.** Along 300 random directions there is no gap: $t_{\rm lex}\ge 1-5\cdot10^{-14}$, and the relaxed $t\le 1+3\cdot10^{-15}$. The gap appears only at special vertices.
   - **Largest deficiency found.** Over 3,600 random independent channels and all of their strictly positive outer vertices, the largest deficiency found was $1.18\%$. On the exclusive-reception family the local maximum is $1.2848\%$, at $q\approx(0.6952,0.1332,0.0858,0.0858)$.
3. **[sketch]** *(Reordering lemma; it extends gemini Claim 2 to interleaved schemes.)* Call a feedback code *uncoded-first* if every message symbol, before the first slot in which some receiver receives it, enters the channel input only in uncoded slots of the form $X_t=X_{k,j}$. Fresh slots may be interleaved arbitrarily with other slots. Under public erasure knowledge, which the converse grants anyway, any uncoded-first code can be converted into a two-phase code of the type in gemini's Claim 2. The converted code has the same length distribution and the same error probability.

   Every PE scheme of Wang, cyclic or acyclic, is uncoded-first, because a packet with $S(X)=\emptyset$ can be a target only with $T=\{k\}$. Gemini's virtual-queue schemes are uncoded-first too. To my reading, so are Gatzianas–Georgiadis–Tassiulas CODE1/CODE2, which begin with uncoded transmissions, but I have not re-checked their pseudocode. Consequently, at $\varepsilon=(1/4,9/10,97/100,98/100)$, no uncoded-first scheme achieves $tR^*$ for $t>1/1.0007697=0.999231$, even with arbitrary nonlinear coding afterwards. This rests on gemini's Claim 2, which I re-derived line by line (see Details). It is consistent with Claim 1: $0.998014\le0.999231$.
4. **[proved]** *(Direct-sum collapse of stage-wise Shannon+ratio LPs.)* For any reception law, any $K$ and any $L\ge1$, let $\mathsf{LP}_L$ be the LP of `ebc4_shannon_ratio_lp.py`. Its ground set is $M_1..M_K$ together with stage outputs $Y_k^{(s)}$; it imposes Shannon inequalities, message independence, determinism and Fano; and for each of $L$ equal stages it imposes $\Delta_s(A,S)\le p(S)/L$ and $\Delta_s(A',S')/p(S')\le\Delta_s(A,S)/p(S)$ for $A\subseteq A'$, $S\subseteq S'$. Every such constraint is valid for every feedback code, but $\mathsf{LP}_L$ and $\mathsf{LP}_1$ have the same optimal value. Multi-stage versions of these constraints therefore cannot capture the "multi-time causal constraints" that the gemini attempt names as the remaining frontier.
5. **[heuristic]** *(Numerical, floating point.)* $\mathsf{LP}_1$ equals the permutation outer bound in two settings: at $R^*$ for the independent channels above, and at every strictly positive vertex of the outer polytope for random sparse correlated reception laws: 8×500 draws with 2–7 support sets each, discarding draws in which some receiver never receives. The minimum LP value found was $1-4\cdot10^{-15}$.
6. **[conjectural]** For $K=4$ and every reception law, the region of $\mathsf{LP}_1$ equals the permutation outer bound. If true, then together with Claim 4 it implies the following. Any proof that the permutation bound is loose for $K=4$ needs non-Shannon inequalities or auxiliary variables beyond the terminal ones. Gemini's Claim 5 reports that adding Ingleton does not help at three points.
7. **[proved]** *(Corrections.)*
   - **(a) Problem file.** The problem file says Wang (2012) "identified strict outer-bound looseness for $K\ge4$" and attributes a pitfall to Wang. Neither statement is in Wang's paper, in either the arXiv v1 or the author's journal PDF. Wang writes (§VI-D): "all our numerical experiments (totally $3\times10^4$) have $\mathrm{def}_i\le0.1\%$. Actually, in our experiments with $K\le6$, we have not found any instance … for which $\mathrm{def}_i$ is greater than the numerical precision of the LP solver." Both earlier attempts already noted this. Claim 1 now shows that Wang's empirical statement itself fails at explicit points.
   - **(b) Gemini's explicit code.** The explicit $\varepsilon=0$ binary code in gemini's Claim 1, with 5 transmissions for 2 copies, is **not decodable**: the copy-2 $A_2$ symbol appears in no transmission. A valid 5-transmission $\mathbb F_2$ code exists (Details), so the $5/2$ tightness statement survives.
   - **(c) Gemini's comparison with Wang.** The statement that gemini's gap is "over $13\times$ larger than the $0.1\%$ random-trial bound reported in Wang 2012" mixes two metrics. Gemini reports overshoot $1/t-1$, while Wang reports deficiency $1-t$. It also misreads Wang: Wang reported no gap above solver precision, so $0.1\%$ is an envelope, not an observed gap.

## Details

**Claim 1.**
- *Transcription.* `ebc4_wang_pe_lp.py` transcribes Proposition 3 exactly as printed in arXiv:1010.2436v1, which is identical to the author's journal PDF `11J_IT_FB.pdf`. Variables are $x_S$, $w_{k;S\to T}$ and the scale $t$; (10) is written as $w_{k;\emptyset\to\emptyset}p_\cup([K])\ge tR_k$.
- *Sanity checks.*
  - For $K=3$, the best ordering and the relaxation both give $t=1$ on random directions, matching Wang's Proposition 2.
  - For $K=4$, the LP never exceeds the outer bound.
  - It reproduces Wang's "no gap on random directions".
- *Containment.* $\Lambda_l\subseteq\Lambda^{\mathrm{relax}}$ because $\Lambda^{\mathrm{relax}}$ has a subset of the constraints. $\Lambda^{\mathrm{relax}}$ is a closed convex polyhedron, so it also contains the convex hull and its closure.
- *Certificate.* With the primal $\max t$ subject to $Az\le b$, $z\ge0$, only row (8) has a nonzero right-hand side ($b=e_0$). Any $y\ge0$ with $A^{\mathsf T}y\ge e_t$ componentwise gives $t\le b^{\mathsf T}y=y_0$. `ebc4_pe_certificate.py` builds $A$ in `Fraction` arithmetic from rational $\varepsilon$. It takes the HiGHS dual, rationalizes it with denominators up to $10^9$, and repairs it exactly:
  1. A $w$-column with a negative value is fixed by raising the dual of its own row (9), where it has coefficient $+1$.
  2. $x$-columns are then fixed by raising $y_0$, since row (8) has $+1$ on every $x_S$.
  3. Finally $y$ is divided by its $t$-column value.

  The script then asserts $y\ge0$ and $A^{\mathsf T}y\ge e_t$ in exact arithmetic. The bound $B$ is a rational number with 57–105-digit denominator.
- *Exactness of $R^*$.* $R^*$ is computed exactly (Gauss–Jordan over $\mathbb Q$), and the script asserts that $\max_\pi(\text{permutation functional})=1$ exactly and $R^*>0$.
- *The heavy-erasure row.* For $\varepsilon=(1-16t,1-3t,1-2t,1-2t)$ with $t=10^{-3}$, the deficiency is $1.2734\%$, close to the exclusive-reception value $1.2844\%$. I call the latter the heavy-erasure limit only informally: continuity of the deficiency as $t\to0$ is plausible but not proved here.

**Claim 3.**
- *Proof sketch of the reordering lemma.* Let the new transmitter first run, for each symbol in a fixed order, the uncoded transmissions until first reception, on fresh i.i.d. erasure vectors, and store the sequence of erasure vectors. It then simulates the original code. Whenever the original performs a fresh slot for $X_{k,j}$, the simulator consumes the next stored erasure vector of that symbol instead of using a channel slot. Because erasures are i.i.d. and independent of the past, this has the same law as the original. Coded slots are transmitted for real, and their inputs are computable because they depend only on messages and past feedback, all of which are known.

  The total number of slots and every receiver's multiset of time-labelled observations have the same joint law as in the original run. With public erasure knowledge the original decoders can therefore be reused.

  *Gap.* Symbols that the original never sends fresh within $n$ slots must be handled, for example by noting that they are then undecodable with probability bounded away from 0. I have not written this out, hence [sketch].
- *Independent check of gemini Claim 2.* I checked every inequality of gemini §2.
  - The genie side information for Rx 0–3 is exactly as listed.
  - Conditional on the Phase-1 erasure history, the residual blocks are independent and uniform, because Phase 1 is uncoded.
  - Step 4 uses $H(A_{10},A_{12}\mid A_{13},M_{23},Y_1)\le H(A_{12}\mid M_{23},Y_1)+H(A_{10}\mid M_{23},Y_1)$.
  - Part I uses $I(Y_{13};A_{01})+I(Y_{13};A_{03})\le I(Y_{13};A_{01},A_{03})$, which holds because $A_{01}\perp A_{03}$.
  - The $\beta$-split reproduces $\Phi_1$ term by term.

  I found no error. My generalization to arbitrary reception laws (`gemini_T1T2` in `ebc4_common.py`) reproduces gemini's $1.0007697159$ exactly.

**Claim 4 (proof).**
- *$\mathsf{LP}_L\le\mathsf{LP}_1$.* Given a feasible $h$ for $\mathsf{LP}_L$, merge the stage outputs: $h'(M_A,Y_S):=h(M_A,Y_S^{(0)},\dots,Y_S^{(L-1)})$. This is a polymatroid satisfying messages, determinism and Fano. Its $\Delta(A,S)=\sum_s\Delta_s(A,S)$ telescopes, so $\Delta\le p(S)$. The ratio inequality is the sum of the stage ratio inequalities.
- *$\mathsf{LP}_L\ge\mathsf{LP}_1$.* Given a feasible $h_1$ for $\mathsf{LP}_1$ with value $t$, define $h=\frac1L\sum_{j}h_1\circ\phi_j$. Here $\phi_j$ maps $M_k\mapsto M_k$, $Y_k^{(j)}\mapsto Y_k$, and $Y_k^{(s)}\mapsto\emptyset$ for $s\ne j$. Each $h_1\circ\phi_j$ is a polymatroid, so $h$ is one. Then:
  - $h(M_A)=h_1(M_A)=t\sum_AR_k$;
  - $h(\text{all})=h_1(\text{all})=h_1(M)=h(M)$;
  - Fano holds term by term;
  - $\Delta_s(A,S)=\frac1L[h_1(Y_S,M_A)-h_1(M_A)]$, so both stage constraints are the $\mathsf{LP}_1$ constraints divided by $L$.

  ∎ In words, a direct sum of $L$ independent sub-codes satisfies every stage-wise constraint.
- *Check.* As a numerical check, $\mathsf{LP}_2$ (equal stages, 12-element ground set, 4096 variables) at $R^*(1/5,2/5,3/5,4/5)$ gives $t=1-8\cdot10^{-16}$ (HiGHS, 552 s; `python3 -c` call of `t_shannon(pr,R,2)` in `ebc4_shannon_ratio_lp.py`).

**Claim 7(b).** `ebc4_index_code_check.py` reports that gemini's code fails at (Rx2, copy 2, $A_2$). The following rows (transmissions) over $\mathbb F_2$, with symbol order $(A_0,A_{12},A_{13},A_2,A_3)$ for copy 1 then copy 2, are decodable by all four receivers:
`1011010010 / 0010011100 / 1010001001 / 0100110001 / 0000100011`.

## Verification

Everything in the `code/` directory is self-contained Python 3 (numpy, scipy/HiGHS, fractions).

| command | output |
|---|---|
| `python3 code/ebc4_pe_certificate.py` | Claim 1 table, all exact assertions pass; < 1 s |
| `python3 code/ebc4_wang_pe_lp.py k3check` / `rstar` / `random 300` | Claim 2 sanity checks, lex = relaxed |
| `python3 code/ebc4_wang_pe_lp.py vsearch SEED 450` (seeds 11–18) | max deficiency $0.01182$ over random independent channels |
| `python3 code/ebc4_wang_pe_lp.py ersearch` | exclusive-reception local optimum $0.012848$ |
| `python3 code/ebc4_shannon_ratio_lp.py rstar 1` | $t=1$ at $R^*$ |
| `python3 code/ebc4_shannon_ratio_lp.py corr SEED 500` (8 seeds) | min LP value $1-4\cdot10^{-15}$ |
| `python3 code/ebc4_index_code_check.py` | Claim 7(b) |

What this does **not** establish:
- Claims 2, 5 and the vertex searches are floating point.
- Claim 1 is exact, but only at the six listed channels and only for the PE inner bound as printed in Wang's Proposition 3.
- Nothing here bounds the capacity at $R^*$ from above. The capacity region at $R^*$ remains open.

No Lean was run; the problem has `lean_status: pending`, with no frozen statement.

## Dead ends

- **Brute force over orderings.** I started a brute-force sweep over all $1!\,4!\,6!\,4!\,1!=414{,}720$ orderings at $R^*(1/5,\dots,4/5)$ and stopped it once I saw that the ordering-free relaxation already equals the lexicographic value. The relaxation makes the sweep unnecessary, and gives a single certificate for all orderings.
- **Multi-stage Shannon converse.** Adding stage-wise causality constraints, with free or equal stage lengths, cannot beat the single-stage LP (Claim 4). The obstruction is that the constraints are closed under direct sums of independent sub-codes. A converse must use a constraint that fails for time-sharing mixtures of non-achievable "fictitious" polymatroids, such as non-Shannon inequalities or genuinely per-slot auxiliary structure.
- **Single-stage Shannon+ratio LP on correlated laws.** No law or vertex was found where it beats the permutation bound (Claim 5). This includes the 4-cycle law of gemini's Claim 4.
- **Larger uncoded-first converse gaps.** I searched random correlated laws (8×3,000) for laws where gemini's Claim-2 functional exceeds 1 by more. The best found was $T_1+T_2^{\rm Sh}=1.00296$. For the exclusive-reception laws where the PE gap is largest, the functional is $<1$ (0.98668 at $q=(16,3,2,2)/23$). The genie used in Claim 2 is too weak to turn the 1.28% PE gap into an information-theoretic statement about uncoded-first schemes.
- **Fresh-packet mixing.** I tried a thought experiment: send $X_1^{\rm fresh}+Y_0$ with $Y_0$ in $Q_{0|\{1\}}$, to absorb the $Q_{0|\{1\}}$ excess that gemini's dual identifies as the bottleneck. With exclusive receptions this reproduces exactly the PE path (uncoded $X_1$, then $X_1+Y_0$), with the same expected cost, and gives no gain. I did not build an LP over general linear knowledge states. The free modular lattice generated by 8 subspaces is infinite, which is the obstruction to an exact LNC-capacity LP for $K=4$.

## Open after this attempt

Claim 1 and Claim 3 shift the question. All known achievability schemes for this channel are uncoded-first, and none of them reaches $R^*$. At one explicit channel, no uncoded-first scheme can reach it, even with nonlinear coding afterwards. Two questions follow:
- **(Q1)** Can coding fresh, not-yet-received packets reach $R^*$ for spatially independent $K=4$? A yes would refute Wang's remark that the dual-purpose uncoded Phase 1 "is indeed optimal".
- **(Q2)** If not, which non-Shannon or auxiliary-variable converse separates the capacity from the permutation bound? By Claims 4–6, Shannon+ratio LPs on terminal or stage-wise entropies will not do it.

The full region for $K=4$ remains open.

**Paper-worthiness.** Not on its own. Claim 1 corrects a published empirical statement with exact certificates. Together with gemini's Claim 2 it would make at most a short Note: novelty about 3/5, significance about 2–3/5. The capacity question at $R^*$ is untouched, and Claim 6 is only conjectural. A resolution of (Q1) or (Q2) would be paper-worthy.

## Novelty check

Where I looked (2026-12-13):
- Wang, arXiv:1010.2436v1 §§III, IV, VI-D, and the author's journal PDF (`engineering.purdue.edu/~chihw/pub_pdf/11J_IT_FB.pdf`, same Prop. 3 and same §VI-D statement; it also discusses cyclic vs acyclic PE, §V-C).
- Gatzianas–Georgiadis–Tassiulas, arXiv:1009.1254v4: abstract, Theorems 2–5, Conclusions ("only an outer bound … is known for $N\ge4$").
- Athanasiadou–Gatzianas–Georgiadis–Tassiulas, arXiv:1211.5358 §VI. Their $N=4$ optimality is for **identical** erasure probability $\epsilon$ across users, not the asymmetric case, which is consistent with Claim 1.
- Wang, ISIT 2013 "Linear network coding capacity for broadcast erasure channels with feedback, receiver coordination, and arbitrary security requirement" (two receivers only).
- Web searches: "linear network coding capacity region broadcast packet erasure channel feedback space-based Wang Han LP K receivers", and "broadcast erasure channel feedback four receivers capacity region outer bound not achievable linear network coding" (extended).

I found no published explicit instance at which Wang's PE inner bound is strictly inside the permutation outer bound, and no stage-collapse lemma for Shannon-type converses. The closest prior work is gemini's Claim 3, for immediately decodable XOR queue schemes, which this attempt extends to Wang's code-alignment PE bound. I did not access Wang's IEEE Xplore version, and I did not search exhaustively for non-arXiv 2015–2026 work. I make no priority claim beyond this.

## References

- Prior attempts: `2026-12-12-gemini.md` (Claims 1–3 checked; errors in 7(b)–(c) above), `2026-12-12-codex-new-r1-a.md` (fixed-$q$, private-ACK model; not re-verified here; its remark that Wang's numerical tests report no gap is consistent with §VI-D).
- C.-C. Wang, "On the capacity of 1-to-K broadcast packet erasure channels with channel output feedback," *IEEE Trans. Inf. Theory*, vol. 58, no. 2, 2012; arXiv:1010.2436v1 (read) and the author's journal PDF (read).
- M. Gatzianas, L. Georgiadis, L. Tassiulas, "Multiuser broadcast erasure channel with feedback — capacity and algorithms," *IEEE Trans. Inf. Theory*, 2013; arXiv:1009.1254v4 (read).
- S. Athanasiadou, M. Gatzianas, L. Georgiadis, L. Tassiulas, "Stable XOR-based policies for the broadcast erasure channel with feedback," arXiv:1211.5358 (read §VI).
- C.-C. Wang, "Linear network coding capacity for broadcast erasure channels with feedback, receiver coordination, and arbitrary security requirement," Proc. IEEE ISIT 2013 (author PDF, read the abstract and problem setup).
- L. Georgiadis, L. Tassiulas, "Broadcast erasure channel with feedback — capacity and algorithms," NetCod 2009 (cited via the papers above; not read).
