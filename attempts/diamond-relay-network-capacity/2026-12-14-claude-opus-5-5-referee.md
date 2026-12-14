---
problem: diamond-relay-network-capacity
date: 2026-12-14
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on
`2026-12-13-claude-opus-5-5-endpoint-reduction.md` (the "endpoint-reduction attempt") and its script
`code/2026-12-13-claude-opus-5-5-checks.py`. I re-derived every analytic claim independently and re-ran
the script. My own symbolic and high-precision checks are in
`code/referee_2026-12-14_endpoint_checks.py`.

**Verdict.** The analytic claims (1, 2, 4, 5) are correct. Two need minor repairs to their wording; no
statement changes. The heuristic claims (3, 6, 7) reproduce. I upgrade part of Claim 3 to a proved
closed form: the Gaussian-Marton deficit at $c_{\rm th}$ is exactly
$\frac{(1-r)(1+r^2)^2}{4r^2}(c-c_{\rm th})^2+O(|c-c_{\rm th}|^3)$ on both sides, with $r=r_{\rm th}(P)$.
At $P=1$ the coefficient is $(15-5\sqrt5)/8\approx0.477458$.

None of this resolves the problem, and novelty and significance are both low. Every proved claim is a
short corollary of Saeedi Bidokhti–Kramer (SBK, T-IT 2016) or of the Traskov–Kramer multi-letter
characterization combined with a Shannon identity. **Recommendation: Hold/archive** (no manuscript).

The type is `survey` because this report proves no new theorem about the problem. The new exact
coefficient in R3 is a refinement of a heuristic inside the audited attempt.

## Approach

1. Read the problem file (already corrected in commit `9616d7c7`: it now names the open interval
   $(c_{\rm th}(P),\tfrac12\log(1+4P))$ and the example $c=1$ bit, $P=1$), both 2026-12-12 attempts, and
   the audited attempt.
2. Read the primary sources (versions listed below), independently re-derived each proof, and checked
   each constant symbolically (sympy) or to 25–40 digits (mpmath).
3. Re-ran the attempt's script. It reproduces every printed number (runtime about 1 min).

## Claims (per-claim verdicts on the audited attempt)

Notation as in the attempt (nats; $f,g,h$, $r_{\rm th}$, $c_{\rm th}$, $R_{\rm CS}$, $G$, $K$).

1. **[proved] Claim 1 — PASS.**
   - SBK arXiv v1, Thm 5, (68)–(69): $\rho^{(2)}=\sqrt{1+1/(4P^2)}-1/(2P)=r_{\rm th}(P)$, verified
     symbolically.
   - With $P=r/(1-r^2)$ one gets $\frac{1+2P(1+r)}{1-r^2}=\frac1{(1-r)^2}$, so (68) $=c_{\rm th}$. This was
     checked by hand and to 40 digits at five rational $r$.
   - At $P=1$: $c_{\rm th}=0.69424191363\ldots$ bit and $B=1.16096404744\ldots$ bit, matching SBK §V
     ("$C\le0.6942$ and $C\ge1.1610$").
   - At $c=\tfrac12$ bit, (32) and (35) meet at $r=(\sqrt5-1)/4$, giving $\tfrac12\log_2\frac{5+\sqrt5}2=0.927602980537\ldots$
     bit. The individual bounds are slack ($0.96471>0.92760$), and $0.5<c_{\rm th}$, so Theorem 5 applies.
   - The "catalog error" it reports has since been fixed in the problem file.
2. **[proved] Claim 2 — PASS (one simplification recommended).**
   - Independently re-derived: $f'=\frac r{(1+r)^2}$, $g'=-\frac{r^2}{(1-r)(1+r)^2}$, $h'=-\frac r{1-r^2}$ at
     $P=r/(1-r^2)$, so $f'-2g'+h'\equiv0$ (sympy, general $r$).
   - All three pairwise crossing slopes equal $1-r$, including $1+\frac{g'}{g'-h'}=1-r$. Along
     $dr/dc=(1-r)/f'$, all three Marton terms move with slope $1-r$.
   - The left-side argument ("active constraints $f$ and $2c+h$") is correct. R3 below confirms that
     $R_{\rm cov}<R_{\rm CS}$ on both sides of $c_{\rm th}$. However, Theorem 5 is not needed for that side.
   - The sandwich $G\le K\le R_{\rm CS}$ holds for every $c$. Both outer functions equal
     $R_{\rm CS}(c_{\rm th})+(1-r_{\rm th})(c-c_{\rm th})+O((c-c_{\rm th})^2)$ on **both** sides. This gives
     differentiability and $R_{\rm CS}-K=O((c-c_{\rm th})^2)$ directly, which is stronger than the stated
     $o(\cdot)$.
   - **Right end:** the attempt does not prove this; it cites Claim 2 of `2026-12-12-codex-new-r1-g.md`. I
     verified the cut-set side, $B-R_{\rm CS}(B-\delta)=\delta/(1+A)+O(\delta^2)$ (R4: ratio
     $0.1666666863$ at $\delta=10^{-7}$ against $1/6$).
   - I also checked the leading-order bookkeeping of the codex rare-flag scheme. Cost
     $v=2A\delta/(1+A)$, and the gain $t(J-\ln2)\approx v/2$, so both targets meet at
     $B-\delta/(1+A)$.
   - I did not re-referee the codex achievability proof line by line. The "first order at both ends"
     statement is therefore PASS **conditional on** codex Claim 2. That claim was re-derived and sharpened
     independently in Claim 4 of `2026-12-12-gemini.md`.
3. **[proved] Claim 3 (the Gaussian-Marton part) — PASS, upgraded.**
   - $f$ is increasing and $c+g$, $2c+h$ are decreasing, so $G(c)=\min\{R_{\rm CS}(c),R_{\rm cov}(c)\}$ near
     $c_{\rm th}$, where $R_{\rm cov}=f(r)$ at the crossing $f=2c+h$.
   - Implicit differentiation, done symbolically, gives
     $R_{\rm CS}''=\frac{(1-r)(r^3-r^2-r-1)}{r}$ and $R_{\rm cov}''=\frac{(1-r)(1+r)(r^3-3r^2-r-1)}{2r^2}$, hence
     $$R_{\rm CS}(c)-G(c)=\frac{(1-r)(1+r^2)^2}{4r^2}\,(c-c_{\rm th})^2+O(|c-c_{\rm th}|^3),\qquad r=r_{\rm th}(P),$$
     with the coefficient positive on $(0,1)$.
   - At $P=1$ the coefficient is $\frac{15-5\sqrt5}8=0.4774575\ldots$ (nats per nat$^2$; multiply by $\ln2$
     for bits per bit$^2$). The mpmath ratios are 0.47729 (right) and 0.47763 (left) at $\varepsilon=10^{-4}$.
     This confirms the attempt's extrapolated 0.47–0.48.
   - **Consequences:**
     - Left of $c_{\rm th}$, where $K=G$ by SBK Thm 5, $R_{\rm CS}-K$ is *exactly* this quadratic.
     - Right of $c_{\rm th}$, $0\le\limsup(R_{\rm CS}-K)/(c-c_{\rm th})^2\le\frac{(1-r)(1+r^2)^2}{4r^2}$.
   - The attempt's sentence that a Gaussian superposition $U$ does not improve the second order is still only
     a grid search, and stays [heuristic].
4. **[proved] Claim 4 (equivocation lemma) — PASS.**
   - Every step re-derived:
     - Fano;
     - $I(W_1;Y|W_2)=h(Y|W_2)-h(Z)\le h(Y|X_2)-h(Z)$, because $X_2$ is a function of $W_2$;
     - $I(W_2;Y)\le nc-H(W_2|Y)$;
     - $I(X_1;X_2|Y)\le H(X_1X_2|Y)\le H(W_1W_2|Y)$, where the $X_k^n$ are finitely valued.
   - R5 checks the inequality and the Shannon identity on six random finite super-letter "codes", some with
     many-to-one relay maps, using 20-digit quadrature. The minimum slack over all checked inequalities is
     $-2\times10^{-16}$, i.e. zero to rounding.
   - The inequality holds with equality when the relay maps are injective, as it should.
5. **[proved] Claim 5 — PASS after minor repair.**
   - (a) The single-letterization is correct: Jensen applies to the jointly concave Schur complement
     $p_1-q^2/p_2$, with uncentered moments, which is legitimate for the LMMSE bound. The symmetrization and
     uniqueness are correct; a non-symmetric maximizer would force $p_1=p_2=P$ through the midpoint.
   - **Repair 1:** $F_k$ is *not* continuous on $T$ at $p_2=0$. Along $q^2\le p_1p_2$ the ratio $q^2/p_2$
     can tend to anything in $[0,p_1]$. It is upper semicontinuous, and that is all the compactness step
     needs: the superlevel sets are closed and nested and shrink to $\{x^*\}$. Continuity is used only at
     $x^*$, where $p_2=P>0$. The output-divergence identity is exact.
   - (b) ($\Rightarrow$) is immediate. ($\Leftarrow$) is correct; each of the four inequalities was re-derived.
   - **Repair 2:** no "Gaussian discretization" is needed. $X^n=f(W)$ takes finitely many values, so it is
     SBK Thm 1 with $U$ constant (Remark 1 there; equivalently Traskov–Kramer's lower bound) applied to
     super-letters. Only the routine continuous-output extension (output quantization) and the usual
     power-constraint expurgation are needed.
   - The "iff" is essentially a restatement of the Traskov–Kramer $n$-letter characterization (SBK (8)–(11)),
     using identity (15) of SBK. It is correct but nearly tautological.
6. **[heuristic] Claim 6 — PASS as stated.**
   - The attempt's grid reproduces (agreement within $9\times10^{-7}$ bit).
   - R6 evaluates (67) at $r=r_{\rm cut}$ in 40-digit arithmetic. Its minimum over $N>0$ (401-point log grid,
     $10^{-10}$ to $10^{10}$) exceeds $R_{\rm CS}$ by $2.5\times10^{-12}$ to $2.0\times10^{-11}$ bit at
     $C=0.75,\ldots,1.05$. The infimum is approached as $N\to0$, where the right side of (67) equals $c+g=R_{\rm CS}$
     exactly. So Gaussian-input Thm 3 coincides with $R_{\rm CS}$ at these points.
   - It is also implied analytically by Claim 1(a) of `2026-12-12-gemini.md` (degraded $U=Y+N$). The audit
     point (ii) is also right: in SBK v1 the summed bound is Thm 2, (12)/(18), and the separate bound with $Q$
     is Thm 3, (22).
7. **[heuristic] Claim 7 — PASS as stated.**
   - I reparametrized independently: centered binary per-relay laws $\{-qL,(1-q)L\}$ with
     $P(\text{high})=q$, a symmetric $2\times2$ joint law, Nelder–Mead, and mpmath quadrature for $I(S;S+Z)$.
   - This reproduces 0.806976 / 0.678721 / 0.604196 at $w=0.6/0.7/0.8$.
   - The Gaussian frontier values were recomputed through Lambert $W$. **Side finding:**
     `2026-12-12-gemini.md`, Claim 2(c), writes $u(r)=-\frac{1-r^2}{W_{-1}(-(1-r^2)/e)}$. That branch gives
     the root $u<1$. The root in $[1,e]$ is $u=-\frac{1-r^2}{W_0(-(1-r^2)/e)}$, the principal branch. The
     attempt's code uses `brentq` on $[1,e]$ and is unaffected. Gemini's parametric frontier is correct
     apart from this branch label.
8. **Claim 8 [conjectural]** — correctly labelled; no evidence either way beyond Claims 3 and 7.

**Audit items in the attempt.**
- (i) is correct and already acted on.
- (ii) is correct, verified against SBK v1.
- (iii) is correct: gemini's quadrature has no error bounds.

## Details

**Literature and novelty (what I read, and versions).**
- **SBK (Saeedi Bidokhti–Kramer)**, arXiv:1510.00994 **v1** (4 Oct 2015, the only arXiv version), full text:
  Thms 1–5, (1), (6)–(22), (32)–(70), Remarks 1, 10–18. Published in IEEE Trans. Inf. Theory **62**(12),
  2016; I did not access the journal version.
- **SBK ISIT 2014**, arXiv:1401.6135v1 (abstract).
- **Kang–Liu–Chong**, arXiv:1104.3300 **v2** (full text downloaded; Theorem statements and abstract read).
  Published in IEEE T-IT **61**(11):6049–6059, 2015 (DOI 10.1109/TIT.2015.2479923, per bibliographic index).
  Their bound single-letterizes the Traskov–Kramer $n$-letter bound and is superseded by SBK Thm 3 (SBK
  Remark 18).
- **Traskov–Kramer**, ITW 2007, pp. 343–348: bibliographic record only; no open full text found. Its content
  is used via SBK (8)–(11).
- **Saeedi Bidokhti–Kramer–Shamai**, arXiv:1702.01828 **v3** (M-relay C-RAN; Thm 5 and Remark 4: "recovers
  [SBK Thm 5] for $M=2$"). Nothing new for two relays.
- **Dikshtein–Saeedi Bidokhti–Shamai**, arXiv:2205.01748v1 (conferencing relays; a different model). It
  generalizes the SBK upper bound.
- **Different models, not applicable:**
  - Wu–Özgür–Peleg–Shamai, primitive diamond **relay** channel: a Gaussian broadcast first hop and
    bit-pipe second hop, the dual of this model. Known to me from the NSF-PAR record; the full text was not
    read here.
  - Gündüz–Liu–Liu, arXiv:2610.12034 (the same dual model).
  - Guo–Draper–Yu, arXiv:2606.22313 (primitive relay/diamond with correlated noise).
  - Yang–Liu–Kang–Shamai, arXiv:1609.00833 (two-user downlink).
  - Kosut–Effros–Langberg, arXiv:2202.01878 (cooperation facilitator).
- **Searches:**
  - arXiv API, sorted by date: `abs:diamond AND abs:relay`; `abs:"diamond network" AND abs:capacity`;
    `abs:"multiple access diamond"`; `abs:diamond AND abs:"orthogonal broadcast"`;
    `abs:diamond AND abs:Marton`; the C-RAN downlink query.
  - Web searches for the same, plus Kang–Liu, Traskov–Kramer and Wu–Özgür–Peleg–Shamai.
- **Finding:** no work since 2016 improves SBK for the two-relay symmetric Gaussian bit-pipe diamond on
  $(c_{\rm th},B)$, or states Claims 2–5. Their content, however, is:
  - Claim 2 and R3: the tangency of the SBK Gaussian-Marton curve and the cut-set curve at the SBK
    threshold, which is visible in SBK Fig. 3;
  - Claims 4–5: a repackaging of the $n$-letter characterization through SBK identity (15).
  A specialist would regard these as routine observations.
- **Methodological pointer for future converse work:** Claim 5(a) shows that near-cut-set codes have
  nearly Gaussian outputs and nearly decodable relay messages. That is the structural input a Wu–Özgür
  concentration-of-measure converse would need; such converses beat the cut-set bound for the primitive
  relay channel. Nobody has tried that route on this model; it is the most promising lead the attempt
  surfaces.

**Scores (IEEE T-IT rubric, for a hypothetical manuscript built on Claims 2, 4, 5 and the R3 coefficient).**

| Axis | Score | Reason |
|---|---|---|
| Correctness | 4/5 | All proved claims re-derived; two wording repairs; no Lean formalization (cap 4). |
| Novelty | 1/5 | Corollaries of SBK 2016 plus a Shannon identity; the two curves touch at $C=0.6942$ in SBK Fig. 3. |
| Significance | 1/5 | No new bound, capacity point, or technique; the open interval is unchanged. |
| Exposition | 3/5 | Clear and honest labels; the claim list mixes known (Claim 1), corollary and heuristic material. |

**Strongest case for rejection.** The problem is whether $K<R_{\rm CS}$ anywhere on $(c_{\rm th},B)$. The
attempt does not move either bound at any interior point:
- the endpoint facts are first-order consequences of the known matching regimes;
- the "reduction" is equivalent to the known $n$-letter characterization;
- the numerical evidence for looseness is a non-certified single-letter search.
A referee would say: "nothing here a specialist could not write down in an afternoon from SBK."

**Recommendation: Hold/archive.**
- A Note requires Novelty $\ge3$ and Significance $\ge3$; both are 1.
- Results a future manuscript **may** include as a lemma section (each verified here):
  - Claim 2 in the strengthened sandwich form, $R_{\rm CS}-K=O((c-c_{\rm th})^2)$;
  - the exact second-order Gaussian-Marton coefficient $\frac{(1-r)(1+r^2)^2}{4r^2}$;
  - Claim 4;
  - Claim 5 with Repairs 1–2.
- Such a manuscript would be justified only alongside a genuine interior result: a strict improvement on
  $R_{\rm CS}$ at some $c\in(c_{\rm th},B)$, or a non-Gaussian achievability strictly beating $G$ with
  certified numerics. Claims 3 (the $U$ part), 6 and 7 must not appear as theorems.

## Verification

- Re-ran `code/2026-12-13-claude-opus-5-5-checks.py`. Output matches every number in the attempt: Part A,
  Part B (max discrepancy $8.2\times10^{-7}$ bit, at $C=0.95$), Part C (exact zeros; slopes), Part D.
- `code/referee_2026-12-14_endpoint_checks.py` (sympy + mpmath + scipy, ~2–4 min) has seven parts:
  - **R1:** constants to 25 digits and the (68) identity.
  - **R2:** symbolic slope identities for general $r$.
  - **R3:** exact second derivatives and the closed-form coefficient, cross-checked by 40-digit root finding
    at $\varepsilon=10^{-2},10^{-3},10^{-4}$ on both sides.
  - **R4:** the right-end cut-set slope.
  - **R5:** random finite super-letter codes checking Claim 4, the Shannon identity and the Claim 5(b)
    monotonicity steps.
  - **R6:** SBK (67) at $r_{\rm cut}$.
  - **R7:** the binary-law wideband Lagrangian and the Lambert-$W$ frontier.
- R1–R3 are symbolic or exact. R4–R7 are high-precision floating point, **not** interval arithmetic, and
  support only the labels given.
- Environment: sympy and mpmath are not in the project venv. I used a throwaway venv with `numpy`, `scipy`,
  `sympy`, `mpmath`.

## Dead ends

None of my own; this is an audit. I did not attempt a line-by-line re-referee of the codex right-endpoint
achievability proof. That is the one input to "first order at both ends" that I verified only at leading
order.

## References

- Audited: `attempts/diamond-relay-network-capacity/2026-12-13-claude-opus-5-5-endpoint-reduction.md`;
  context: `2026-12-12-codex-new-r1-g.md`, `2026-12-12-gemini.md`.
- S. Saeedi Bidokhti and G. Kramer, "Capacity bounds for diamond networks with an orthogonal broadcast
  channel," IEEE Trans. Inf. Theory, vol. 62, no. 12, 2016; arXiv:1510.00994v1 (read).
- S. Saeedi Bidokhti and G. Kramer, "Capacity bounds for a class of diamond networks," Proc. IEEE ISIT 2014;
  arXiv:1401.6135.
- W. Kang, N. Liu, and W. Chong, "The Gaussian multiple access diamond channel," IEEE Trans. Inf. Theory,
  vol. 61, no. 11, pp. 6049–6059, 2015; arXiv:1104.3300v2.
- D. Traskov and G. Kramer, "Reliable communication in networks with multi-access interference," Proc. IEEE
  ITW, Lake Tahoe, 2007, pp. 343–348 (not read; cited via SBK).
- S. Saeedi Bidokhti, G. Kramer, and S. Shamai, "Capacity bounds on the downlink of symmetric, multi-relay,
  single receiver C-RAN networks," arXiv:1702.01828v3.
- M. Dikshtein, S. Saeedi Bidokhti, and S. Shamai, "Bounds on the capacity of the multiple access diamond
  channel with cooperating base-stations," arXiv:2205.01748v1.
- X. Wu, A. Özgür, M. Peleg, and S. Shamai, "New upper bounds on the capacity of primitive diamond relay
  channels" (a different, dual model; record only).
