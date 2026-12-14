---
problem: two-server-pir-communication
date: 2026-12-14
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an independent adversarial referee audit of
[2026-12-13-claude-opus-5-5-ac0-server.md](2026-12-13-claude-opus-5-5-ac0-server.md) (the "AC0
attempt", Claims 1–7) and its script `code/verify_projection_scheme.py`. I used the problem file
and [2026-12-12-codex-new-r1-g.md](2026-12-12-codex-new-r1-g.md) for context. I re-derived every
step of Claims 1–4 and 6 by hand. My checks in `code/referee_checks.py` share no code with the
attempt's script. I found **no mathematical error** in the main results. Two statements are
overstated and need rewording.

| claim | verdict |
|---|---|
| 1 resampling to offline/online form | **PASS** (folklore) |
| 2 bit-probe tradeoff $\ell_1\ge((1-\beta)n-2T)/(16T)$ | **PASS** (known in substance: Corrigan-Gibbs–Kogan 2020; hint/probe tradeoffs go back to Beimel–Ishai–Malkin) |
| 3 switching-server bound; (a) $C=\Omega_d(\sqrt n/(\log n)^{d/2})$ for poly-size depth-$d$ AC0; (b) width-$w$ DNF/CNF | **PASS** (the cited switching lemmas were checked against Rossman's text; exponent $d/2$ is what the proof gives) |
| 4 projection scheme, $2m\lceil\log_2m\rceil+2m$ bits; projection-server bound $\Theta(\sqrt n)$ up to $\log n$ | **PASS** |
| 5 "dichotomy" / "parity gates are exactly what separates" | **PASS-after-repair** (wording; the separation already holds against refereed CGKS) |
| 6 statistical privacy, linear reconstruction | **PASS** as `[sketch]`; the $\varepsilon=\tfrac12$ scheme is **PASS** |
| 7 "no error" in the codex attempt | **PASS** for the remark; the blanket "no error" was only spot-checked here |
| attribution fixes (ePrint 2026/1959 is Lee; Ragavan Dec 2026) | **PASS**; already applied to the problem file in commit `9616d7c7` |

**Scores (IEEE T-IT rubric):** Correctness 4/5 (capped, Lean pending), Novelty 3/5,
Significance 2/5, Exposition 3/5. **Recommendation: Hold/archive.** Significance $\le2$ fails the
gate for a Note.

## Model actually used (checked)

- One round. Exact correctness for every coin, database and index. **Perfect** marginal privacy:
  $\pi_b$, the law of $q_b$, is the same for every $i$.
- Only **one** server (server 2) is restricted. Its answer bits must be computed, for every
  query $q_2$ (Claim 3(a), $\beta_0=0$), by a depth-$d$, size-$s$ AC0 circuit
  (unbounded fan-in AND/OR/NOT). The circuit may depend on $q_2$.
- Server 1, the query distribution and the reconstruction are arbitrary. Nothing in the proof
  needs uniform queries.
- The general Claim 3 allows a bad query set of mass $\beta_0<3/4$. The corollaries take
  $\beta_0=0$ and fixed answer lengths.
- The database is **unencoded**: the servers compute directly on $x$. The bound does not apply
  to schemes with preprocessing or encoded storage, such as Beimel–Ishai–Malkin or Ragavan's
  doubly-efficient schemes. The attempt is consistent with this, but a write-up should say it
  explicitly.

## Claims

1. **[proved]** (Claim 1) Correct. $q_1\sim\pi_1$ is independent of $i$, so $\mu_i$ can be
   sampled as $\pi_1(q_1)\mu_i(q_2\mid q_1)$.

2. **[proved]** (Claim 2) I re-derived each step.
   - **Step (a).** We have $\mathbf 1[p>\tfrac12]\le2p$. Independence of $i$ and $q_2$ gives
     $\mathbb E[\mathbf 1_G(q_2)p(i,q_2)]\le T/n$.
   - $\{i\notin I(q_1)\}$ is contained in the event that the drawn pair is not good.
   - Independence of $i$ and $q_1$ turns $\Pr[i\in I(q_1)]$ into $\mathbb E|I(q_1)|/n$. So some
     $q_1^*$ in the support has $|I|\ge(1-\beta)n-2T$.
   - **Step (b).** On $E_i$, every $y\in\Gamma$ follows $X$'s path, so the server-2 answer is
     the constant $c_i$. Then $y_{A'}$ is a function of $a(y)$ and ranges over all of
     $\{0,1\}^{A'}$. Hence $2^{|A'|}<2^{\ell_1+1}$.
   - **Step (c).** Given $i\in S$, $S\setminus\{i\}$ is independent of $X$. So
     $\Pr[E_i\mid i\in S]\ge1-\tfrac12-\alpha T=\tfrac14$.

   The result is known in substance. It is the Corrigan-Gibbs–Kogan offline/online
   $C\cdot T=\Omega(n)$ bound, combined with Claim 1. Persiano–Yeo and Yeo (EUROCRYPT 2023)
   describe it as improving a $tr=\Omega(n)$ tradeoff of Beimel–Ishai–Malkin. The attempt
   already disclaims novelty here (Dead end 1). Only the bad-set/average variant is its own,
   and that variant is routine.

   *Mechanical check (`referee_checks.py` §B).* I ran steps (b)–(c) on the Claim 4 scheme with
   $m=4,6,8$ and $T=\ell_1=m$, using 400 restrictions each. Over $\Gamma$ (exhaustive when
   $|S|\le12$), $y_{A'}$ is always a function of the hint, and $|A'|\le\ell_1$. The empirical
   $\mathbb E|A'|$ was $0.79, 1.15, 1.46$ against the bound $|I|/(16T)=0.25, 0.375, 0.5$.

3. **[proved]** (Claim 3; the switching lemmas are cited)
   - **First restriction.** Chernoff gives $e^{-pn/8}\le e^{-1.5}<\tfrac14$.
     §C checks exact binomial tails on a grid: the maximum is $0.034$.
   - **Union bound and Markov.** $\mathbb E\pi_2(B)\le m2^{-t}\le\tfrac18$, so
     $\Pr[\pi_2(B)>\tfrac14]\le\tfrac12$. A good $\rho_1$ therefore exists with probability at
     least $\tfrac14$.
   - **The restricted scheme.** It is a legitimate exact, perfectly private scheme on $|S|$
     bits. The index set is $S$, and the query marginals stay $\pi_b$, because privacy holds
     for every $i$, in particular every $i\in S$. Restriction therefore does not interfere
     with privacy.
   - **Applying Claim 2.** Sequential evaluation of the $m$ restricted trees gives depth
     $m(t-1)<m\log_2(8m)$, with $T\ge2$. Claim 2 then applies with $\beta=\beta_0+\tfrac14$.
   - **Corollary algebra.** $16\ell_1+2\le18C$ and $\tfrac{3}{8\cdot18}=\tfrac1{48}$ (§C).
   - **Switching lemmas.** I extracted the text of Rossman's manuscript (Nov. 3, 2017),
     "An entropy proof of the switching lemma and tight bounds on the decision-tree size of
     AC0". Its abstract, eq. (2), and Theorem 3(i) state
     $\Pr[\mathrm{DTdepth}(f|_{R_p})\ge t]\le(p\cdot O(\log s)^{d-1})^t$ for all $p,t$ and
     depth-$d$, size-$s$ AC0. Theorem 1 there is Håstad's $O(pw)^t$ lemma. The attempt uses
     both correctly, with $p=1/(2K(\log s)^{d-1})$ and $p=1/(2K'w)$ respectively.
   - **If $pn<12$.** The inequality is then trivially true, since
     $C^2\log_2(8C)\ge3>\tfrac14$. The hypothesis $pn\ge12$ costs nothing.
   - **Exponent of $\log n$.** It is correct: $C^2\gtrsim n/((\log s)^{d-1}\log C)$ gives
     $C=\Omega(\sqrt n/(\log n)^{d/2})$ for fixed $d$ and $s=n^{O(1)}$. The constant depends on
     $d$ and on the polynomial degree of $s$, so a write-up should write $\Omega_d$. §D solves
     the inequality numerically. The ratio $C(\log_2n)^{d/2}/\sqrt n$ converges to
     $0.104, 0.074, 0.053$ for $d=2,3,4$. So $d/2$ is exactly what the method yields.
   - **Is $d/2$ the truth?** That is open. Against the projection scheme's $O(\sqrt n\log n)$,
     the true exponent of $\log n$ for depth-$d$ servers lies in $[-d/2,\,1]$. The phrase
     "tight up to $(\log n)^{O(d)}$" is accurate.

4. **[proved]** (Claim 4) The scheme's algebra is correct.
   - **Privacy.** Conditional on $\delta_{b^*}$, the coordinates $u_b$ for $b\ne b^*$ are
     independent and uniform, and $u_{b^*}=z$. The attempt's phrase "uniform shifts plus a
     constant" should say "conditionally on $\delta_{b^*}$". The conclusion is right.
   - **Script.** The attempt's script reruns (m = 2, 3, 4; 8, 18, 24 bits).
   - **My re-implementation** (§A) adds $m=5$: exact privacy, a uniform server-2 law, and
     correctness for every coin and index. It gives 40 bits.
   - **Projection-server bound.** $16C^2+2C\ge n$ gives $C\gtrsim\sqrt n/4$, so $\sqrt n/5$ for
     large $n$ is fine.
   - **Novelty.** None claimed. It is a balancing variant of the classical $O(\sqrt n)$
     two-server scheme of CGKS, in which both servers XOR. Here one server only copies bits.

5. **[proved after repair]** (Claim 5) The two halves are correct as stated. Server 2 restricted
   to AC0 gives $n^{1/2-o(1)}$. Ragavan's Thm 1.1 (read in hexagon:2612.01006v2) says "Each
   server's answer is $\mathbb F_2$-linear in the database, and the client recovers $DB_i$ as an
   $\mathbb F_2$-linear function". Two corrections are needed:
   - **(i)** "Dichotomy" and "parity gates are *exactly* what separates" overstate the result.
     The lower bound restricts **one** server, while the upper bound has **both** servers
     linear. Classes in between are not classified, for example AC0 with MOD$_3$ gates, as in
     Dvir–Gopi, whose answers are $\mathbb F_3$-linear. "Separation" is the honest word.
   - **(ii)** The qualitative separation needs no unrefereed preprint. The refereed CGKS cube
     scheme already has XOR (single parity gate) answers and $O(n^{1/3})$ communication.
     Ragavan and Ball–Podolskii–Prior only sharpen the gap.

6. **[sketch]** (Claim 6) I checked the modification against Ragavan's proof of Lemma 11.3.
   - Privacy enters only in the bound on $\Pr[i\in E_r(qu_{b_r})]$. The $\varepsilon$-TV
     replacement adds exactly $+\varepsilon$ per step. With $H=Q_1$ this gives
     $1\le k(2dk+1)B/n+k\varepsilon$.
   - The monotonicity-in-$k$ argument for Lemma 11.8 holds.
   - The `[sketch]` tag is honest.
   - **The $\varepsilon=\tfrac12$ scheme** (§E, exact rational arithmetic, $n=2,3,5,8$): the TV
     distance is exactly $\tfrac12$ for every pair of indices and both servers, and
     reconstruction is correct for every coin.
   - **Significance is low.** For constant $\varepsilon$ it gives $\Omega(\log n)$. Lee's
     abstract says his readout also handles imperfect privacy and correctness in related
     settings, so this regime may already be covered. I could not open Lee's full text
     (HTTP 403).

7. **[heuristic]** (Claim 7) The remark is correct. By Claim 2, bit probes with $T$ probes on
   query mass $\ge n^{-1+\kappa}$ already force $\ell_1\gtrsim n^{\kappa}/T$. This is far
   stronger than $\Omega(\log^2n/\log\log n)$, so the codex attempt adds something only for
   parity probes. I spot-checked the codex Claim 1 cross-entropy step: joint cells are affine
   with normal space $D$ and mass $2^{-\dim D}$, so $H(T\mid U,Z)\le\mathbb E\dim D$. I did not
   re-audit the whole codex file, so I do not certify its blanket "no error".

8. **[proved]** (Dead end 2) The $\mathbb F_3$ example is correct. §F confirms $e_1\notin W$ by
   brute force, and $H(DB_1\mid W\,DB)=2^{-m}$ exactly for $m=1..8$. The conclusion is
   correct: the entropy step of Remark 11.10 fails over $\mathbb F_3$.

9. **Attribution.** These items are confirmed:
   - opencryptology.org/2026/1959: ePrint 2026/1959 is K. Lee, "Information-theoretic
     two-server PIR requires $(6-o(1))\log n$ bits of communication" (Sept. 2026).
   - Ragavan's preprint is dated Dec. 9, 2026. Theorem 1.1 has $c^*<3.777$. Theorem 11.9 and
     Remark 11.10 are as quoted.
   - Ball–Podolskii–Prior is arXiv:2612.15483v1, submitted Dec. 9, 2026, and claims
     $2^{O((\log\log N)^2)}$.

   The problem file has **already been corrected** (commit `9616d7c7`). It now credits Lee and
   lists Ragavan's Theorems 1.1 and 11.9, so the attempt's "errors in the problem file"
   paragraph is stale. One remaining gap is the problem file's "PSM lower bounds … reference
   to be added". It is outside this audit.

## Novelty assessment

**Where I looked:**
- Ragavan v2, §1.4 (related work: lower bounds, preprocessing), §11 and §12 (open problems).
  Neither mentions circuit-class restrictions on servers.
- Lee's ePrint abstract.
- Ball–Podolskii–Prior's abstract.
- Rossman 2017.
- Web searches on PIR lower bounds with AC0, constant-depth, NC0 or decision-tree servers; on
  hint/probe tradeoffs (Corrigan-Gibbs–Kogan 2020; Persiano–Yeo; Yeo, EUROCRYPT 2023,
  ePrint 2022/828; Hoover–Persiano–Yeo, arXiv:2607.06451); and on bounded simultaneous
  messages (Bogdanov–Dinesh–Filmus–Ishai–Kaplan–Sekar, arXiv:2310.00334).

**Restricted-model PIR lower bounds that exist:**
- linear schemes with $a$-bit answers, $\Omega(n/2^a)$ (Goldreich–Karloff–Schulman–Trevisan);
- one-bit answers, $n-2$ (Beigel–Fortnow–Gasarch), and $\Omega(n)$ via Kerenidis–de Wolf;
- bounded user probe complexity (Wehner–de Wolf);
- bilinear-group-based schemes, $\Omega(n^{1/3})$ (Razborov–Yekhanin);
- linear reconstruction (Ragavan Thm 11.9), and one server near-linear (Remark 11.10);
- restricted **referee** (BSM; AC0 Carol);
- server-work bounds for unencoded databases (Beimel–Ishai–Malkin).

**Finding.** I found **no** lower bound in which a PIR server's answers are restricted to AC0 or
to bounded-width DNFs. Claim 3 appears to be new as a stated result. Its proof is a direct
composition of standard tools: resampling, the known CK20 $C\cdot T$ tradeoff, and the
switching lemma as a black box. Novelty is 3/5 at best, and only for Claims 3 and 5.

CK20's full text was inaccessible (HTTP 403) both to me and to the attempt. Its §6 statement is
known only through restatements.

## Scores and recommendation

| axis | score | reason |
|---|---|---|
| Correctness | 4/5 | Every step checks, and the constants verify numerically. Capped at 4 because there is no Lean proof; the switching lemmas are cited. |
| Novelty | 3/5 | New as a statement (Claims 3, 5), but a one-page composition of a known tradeoff and the switching lemma. Claims 1, 2 and 4 are known or folklore; Claim 6 is a routine variant. |
| Significance | 2/5 | AC0 servers exclude every competitive scheme: CGKS, Dvir–Gopi and Ragavan all use parity or MOD gates. The result does not touch either target, nor the linear/parity regime where the problem lives. "AC0 servers are no better than bit-probe servers" is the expected outcome of "parity is not in AC0". |
| Exposition | 3/5 | Clear and honest, with good dead ends. Claim 5 is overstated, the attribution paragraph is stale, and the model's unencoded-database assumption is implicit. |

**Recommendation: Hold/archive.** Do not draft a Note. Significance is 2 < 3, which fails the
Note gate.

If a later result makes it publishable, the following are certifiable as written:
- Claim 3 with corollaries (a) and (b), stated as $\Omega_d$;
- the Claim 4 scheme, as a construction credited as a CGKS variant;
- Claim 5, reworded as a "separation" and citing CGKS for the refereed upper side;
- Claim 2, only as a credited lemma (Corrigan-Gibbs–Kogan).

Claim 6 should be kept as a remark unless it is fully proved and checked against Lee's
imperfect-privacy results. Lean formalization is pending for all of it.

What could lift significance:
- extending Claim 3 to AC0 with a few parity gates at the bottom (AC0∘⊕), or to MOD$_3$ servers,
  which is the regime of the open targets;
- or pinning down the true exponent of $\log n$ for depth-$d$ servers, now between $-d/2$ and
  $+1$.

## Strongest case for rejection

The model restricts one server to a circuit class that cannot compute parity. Yet every nontrivial
two-server scheme since 1995 relies on parity (or MOD$_m$) answers. The bound is therefore a
corollary of two textbook facts:
- the offline/online tradeoff $C\cdot T=\Omega(n)$ (Corrigan-Gibbs–Kogan; Beimel–Ishai–Malkin);
- AC0 functions collapse to shallow decision trees under random restrictions (Håstad;
  Rossman).

The matching scheme is a variant of the CGKS $\sqrt n$ scheme. Nothing here informs the question
of whether $\mathrm{PIR}_2(n)$ is polylogarithmic or $\omega(\log n)$.

## Dead ends

None of my own. All audit steps succeeded. One false start was in my numerical check: the first
version of §D overflowed in linear space and was redone in log space. This does not affect the
attempt.

## Verification

- `python3 attempts/two-server-pir-communication/code/referee_checks.py` (seed 20261214,
  about 8 s) prints `ALL REFEREE CHECKS PASSED`. It covers:
  - §A: the Claim 4 scheme, $m=2..5$;
  - §B: Claim 2 restriction mechanics on a concrete scheme;
  - §C: Chernoff tail and corollary constants;
  - §D: the exponent of $\log n$;
  - §E: the $\varepsilon=\tfrac12$ scheme;
  - §F: the $\mathbb F_3$ example.
- The attempt's own `verify_projection_scheme.py` reruns cleanly.
- What the checks do **not** establish: Claims 2–3 for general schemes. Those are proofs,
  verified by hand above, and they cite the switching lemmas without re-deriving them.

**Sources read:**
- Rossman, logsize.pdf (Nov. 3, 2017 version), text extracted;
- Ragavan, hexagon:2612.01006v2 (Dec. 9, 2026), full text, §§1, 11, 12;
- Lee, ePrint 2026/1959, abstract via opencryptology.org;
- Ball–Podolskii–Prior, arXiv:2612.15483v1, abstract;
- Hoover–Persiano–Yeo, arXiv:2607.06451v3, abstract;
- Bogdanov et al., arXiv:2310.00334v4, abstract;
- Yeo, ePrint 2022/828, abstract or search summary only.

Not accessible (HTTP 403): the CK20 ePrint 2019/1075, the Yeo EUROCRYPT PDF, and the Lee PDF.

## References

- B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, "Private information retrieval," J. ACM 45(6), 1998.
- Z. Dvir, S. Gopi, "2-server PIR with sub-polynomial communication," J. ACM 63(4), 2016.
- O. Goldreich, H. Karloff, L. Schulman, L. Trevisan, "Lower bounds for linear locally decodable codes and private information retrieval," Comput. Complexity 15, 2006.
- S. Wehner, R. de Wolf, "Improved lower bounds for locally decodable codes and private information retrieval," ICALP 2005.
- A. Razborov, S. Yekhanin, "An $\Omega(n^{1/3})$ lower bound for bilinear group based private information retrieval," Theory Comput. 3, 2007.
- A. Beimel, Y. Ishai, T. Malkin, "Reducing the servers' computation in private information retrieval: PIR with preprocessing," J. Cryptology 17, 2004.
- H. Corrigan-Gibbs, D. Kogan, "Private information retrieval with sublinear online time," EUROCRYPT 2020.
- K. Yeo, "Lower bounds for (batch) PIR with private preprocessing," EUROCRYPT 2023 (ePrint 2022/828).
- B. Rossman, "An entropy proof of the switching lemma and tight bounds on the decision-tree size of AC0," manuscript, 2017.
- S. Ragavan, "Doubly-efficient 2-server PIR with quasi-polylogarithmic communication," hexagon:2612.01006v2, Dec. 2026.
- K. Lee, "Information-theoretic two-server PIR requires $(6-o(1))\log n$ bits of communication," IACR ePrint 2026/1959.
- M. Ball, V. Podolskii, M. Prior, "Quasipolynomial-size private simultaneous messages, improved PIR and LDC," arXiv:2612.15483v1.
- A. Bogdanov et al., "Bounded simultaneous messages," arXiv:2310.00334.
