---
problem: gaussian-z-interference-channel
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on
`2026-12-12-claude-opus-5-5-sato-window-gaussian-user2-slice.md` (commit 2a4e7ccd; called "the attempt" below).

**Verdict.** No claim is refuted. The catalog scope error is real, and the cited theorem numbers are correct.

- **Claims 1, 2, 4 and 5:** CONFIRMED. Claims 3 and 5(c) need minor wording repairs.
- **Claim 6 `[sketch]`:** CONFIRMED as a sketch.
- **Claim 7 (numerical):** CONFIRMED, and upgraded here to a proof for all parameters. A one-line series argument (Referee Lemma R) gives $\beta^*<k^2$, hence $\lambda_S(\text{HK-GS})<k^2<k^3$.

One computational hazard came up. Double-precision evaluation of $\beta^*$ loses digits when $P_2/(1+gP_1)$ is tiny, and an unfiltered double-precision random scan then produces false "counterexamples" to Claim 7. Rechecked in 90-digit arithmetic, they vanish.

**Novelty and paper-worthiness.** Novelty is low and no paper is warranted. Claims 1–2 are published. The slice theorem (Claim 4) is a modest operational repackaging of the entropy-power-concavity argument of Costa (1985) and Polyanskiy–Wu (2016), and of the remark "Gaussian $X_2$ implies Gaussian $X_1$ optimal" (Liu, arXiv:2209.00163, Remark 1). Claim 6 lies inside the Nair–Zhao Theorem 4 computation, evaluated at $\alpha=1$.

## Approach

1. I read `AGENTS.md`, the template, the problem file, both earlier attempts (`2026-12-12-codex-new-r1-g.md` and the target) and their code and logs.
2. I fetched the primary sources listed under References, including the Gohari–Nair accepted manuscript.
3. I re-derived every `[proved]` step by hand.
4. I wrote independent scripts that import nothing from the attempt's code:
   - `code/referee_zic_checks.py`, log in `code/referee_zic_checks.log`;
   - `code/referee_claim7_highprec.py`, 90-digit `decimal`, log in `code/referee_claim7_highprec.log`.

Notation is the attempt's: $g=a^2$; weights $R_1+\lambda R_2$ with $\lambda=1/\mu$; and $k$, $T_1$, $\beta^*$, $\lambda_0$, $\lambda_1$, $\lambda_2$ as defined in its Claims section.

## Claims

1. **[proved]** *Verdict on the attempt's Claim 1 (Sato support for $\mu\ge 1/k$): CONFIRMED.*
   - The attempt's own self-contained proof (Details §1) is correct line by line:
     - EPI step $N(X_1+G_{1/g})\ge(1+\tau)+(1/g-1)$;
     - maximum-entropy step;
     - derivative sign $(1+g\tau)-\lambda g(1+\tau)$, with $(1+g\tau)/(g(1+\tau))$ decreasing to $k$ at $\tau=P_1$.
   - The attribution is accurate:
     - Costa–Nair–Ng, ITA 2017, §I-A item (i), states verbatim that the outer bounds of Sato 1978 [13] and Kramer 2004 [9] make Sato's point maximise $\lambda R_2+R_1$ for $\lambda\le(1+a^2P_1)/(a^2(1+P_1))$.
     - Polyanskiy–Wu (arXiv v2, Remark 2) confirm that this bound coincides with Sato's 1978 bound and Kramer's Theorem 2.
   - $k>1$ iff $g<1$, so the interval $[1/k,1)$ is nonempty.

2. **[proved]** *Verdict on the attempt's Claim 2 (Costa support for $\mu\le1/\lambda_2$): CONFIRMED.*
   - The cited result is Gohari–Nair–Ng, ISIT 2021, Proposition 1 (author PDF read).
   - $\lambda_2$ is exactly $1+\mu_1$, from their Theorem 1 with $N_1=1$, $N_2=(1-g)/g$ and power $P_2/g$ (degraded normalisation). I re-derived this by hand and checked it numerically to relative error $5\times10^{-13}$.
   - The attempt's repair is correct and needed. $\mu_1$ *decreases* in $\mathbb E\|X_2\|^2/n$ (e.g. 29.7 at half power vs 11.66 at full power for $P_2=1$, $g=1/2$). A code that uses less than full power therefore needs the noise-padding step, and adding independent Gaussian noise to $X_2$ raises only the positive term $h(Y_2)$.
   - $\lambda_1$ is checked against the source, Gohari–Nair, IEEE TIT 68(2) 2022, Theorem 4 (accepted author PDF). The formula is reproduced exactly. Their Fig. 7 example ($a=0.8$, $P_1=P_2=1$, slopes $-0.1323$ outer and $-0.3839$ HK-GS) is reproduced by my $\lambda_1$ and $\lambda_0$.

3. **[proved]** *Verdict on the attempt's Claim 3 (catalog scope error): CONFIRMED-WITH-REPAIRS (wording only).*
   - By Claims 1–2, the problem file's acceptance criterion ("an exact value of $F_\mu$ at one nontrivial $(\mu,P_1,P_2,a)$ … would count") is met by published results at every $(P_1,P_2,a)$, for $\mu\in(0,1/\min(\lambda_1,\lambda_2)]\cup[1/k,1)$.
   - The "Open gap" bullet ("for $\mu\in(0,1)$ the HK inner bound … does not match") is false on that set.
   - The newest sources agree that only the corner *slopes* of $\mathcal C$ are open:
     - Costa–Nair–Ng, *Entropy* 26(11):898, 2024, Remarks 2–3;
     - Gohari–Nair–Zhao, ISIT 2024, Remark 3;
     - Nair–Zhao, 2026 author PDF, §I-B, where $\beta_{\rm Sato}(\mathcal C)$ and $\beta_{\rm CPW}(\mathcal C)$ are called "lower and upper bounds … known".
   - The brackets $1/\min(\lambda_1,\lambda_2)\le\mu_C\le1/\lambda_0$ and $1/\lambda_S(\text{HK-GS})\le\mu_S'\le1/k$ are valid. Both need the HK-GS slopes to be exact, not merely sufficient, and they are:
     - Costa–Nair–Ng, *Entropy* 2024, Theorem 2, states $\beta_{\rm backoff}=\lambda_0$ as the *smallest* such $\beta$;
     - Theorem 1 there states $\beta_{\rm Sato}=\min(T_1,\beta^*)$ as the *largest*.
   - **Repair.** The attempt calls $W=(\mu_C,\mu_S')$ "the open set". That is imprecise, because $\mu_C$ and $\mu_S'$ are themselves unknown. The set of $\mu$ on which $F_\mu$ is currently unsettled is $(1/\min(\lambda_1,\lambda_2),\,1/k)$. $W$ is the (unknown) sub-window on which the true boundary is curved. The attempt's proposed corrected statement already uses the right interval.
   - Table §3: all 28 entries reproduced to 4 decimals (log, section R5).

4. **[proved]** *Verdict on the attempt's Claim 4 (Gaussian-user-2 slice): CONFIRMED.*
   - I re-derived each step of the proof. The steps checked are:
     - the chord inequality $z\le y+P_2(y-x)/(1-g)$ from concavity of $N$ on $[1/g,(1+P_2)/g]$ vs $[1,1/g]$;
     - $y\le x/g$ via $N(0^+)\ge0$;
     - $m\in[1,x]$ and $p\in[0,P_1]$;
     - the identities $y=m(1+gp)/g$ and $y+P_2(y-x)/(1-g)=m(1+gp+P_2)/g$;
     - membership of $(R_1,R_2)$ in $\mathcal P_\alpha$;
     - the reduction from $s<P_2$ to $s=P_2$ by monotonicity of $\mathcal P_\alpha$ in $P_2$.
   - The achievability profile $N(t)=\min(m(p+t),P_1+t)$ (Gaussian satellite plus cloud codebook) is the standard asymptotic evaluation. The left side of the claimed inequality is a single-letter-normalised mutual-information expression, so no Fano $o(1)$ enters.
   - Independent checks:
     - exact-rational identity checks (500/500);
     - $10^5$ random feasible $(x,y)$ landing in $\mathcal P_\alpha$ (worst violation $9\times10^{-16}$);
     - three-point program max $=$ achievable-profile max $=S_{\rm Sup\text{-}GS}$ by vertex enumeration, over 70 instances (errors $1\times10^{-16}$ and $3\times10^{-13}$);
     - 300 single-letter non-Gaussian $X_1$ (PAM and Gaussian mixtures, exact quadrature) never exceed $S_{\rm Sup\text{-}GS}$ (max excess $-3.9\times10^{-6}$);
     - a Hermite consistency test: the Nair–Zhao second-order coefficient with $c_3=0$ (Gaussian $X_2$) never shows a gain at the Gaussian optimum $\alpha^*(\lambda)$ over $2\times10^4$ random points (max $-2.2\times10^{-7}$). Claim 4 requires exactly this.

5. **[proved]** *Verdict on the attempt's Claim 5: (a), (b) CONFIRMED; (c) CONFIRMED-WITH-REPAIRS.*
   - **(a)** The block-concatenation argument is valid. Numerically, the second differences of $S_{\rm Sup\text{-}GS}$ in $P_1$ are $\le-1.4\times10^{-8}$ over 150 random $(P_2,g,\lambda)$ instances (6900 chords).
   - **(b)** The slopes $T_1$ and $(P_2+1-g)/(gP_2)$ coincide with Nair–Zhao 2026 §II-B. Bisection reproduces them to $2\times10^{-6}$.
   - **(c)** The contrapositive is immediate for multi-letter TIN witnesses. The "in particular" sentence about Nair–Zhao Theorem 4 (a single-letter $\mathcal R_{\rm Sup}$ statement with an auxiliary $U_1$) needs one more sentence. Either a single-letter superposition point with i.i.d.-Gaussian $X_2$ lies in the slice (random superposition codebook for user 1, used as the super-letter $X_1^n$), or one reruns §4 with conditional entropy powers: a geometric mean of concave functions is concave. Either route is routine. The factual remark that $c_3\ne0$ in Nair–Zhao's perturbation is correct ($c_3=-b_3(a^2\alpha P_1/P_2)^{3/2}$).

6. **[sketch]** *Verdict on the attempt's Claim 6 (Hermite-3 TIN at Sato's point): CONFIRMED as a sketch.*
   - At $\alpha=1$ the two squared $X_2$-terms in the Nair–Zhao ε²-expansion merge into $\lambda(b\rho_3^{3/2}+c\rho_4^{3/2})^2$, as written in the attempt.
   - The cancelling choice of $c$ leaves $b^2(\rho_1^3-\lambda\rho_2^3)$, which is negative iff $\lambda>k^3$.
   - The nonemptiness condition $k^2<1+(1-g)/P_2$ is algebraically identical to Nair–Zhao's $a^2(1+P_1)>P_2+\sqrt{P_2(P_2+1-a^2)}$. Put $u=g(1+P_1)$ and $s=\sqrt{1+(1-g)/P_2}$; both sides reduce to $u>P_2(s+1)$.
   - This is Nair–Zhao's own computation read at $\alpha=1$. Their derivation explicitly allows $\alpha\in[0,1]$, so "mild endpoint extension" is an accurate description.

7. **[proved]** *Verdict on the attempt's Claim 7: CONFIRMED, and strengthened to all parameters (Referee Lemma R).*
   - Write $x=P_2/(1+gP_1)$ and $w=x/(1+x)$. From the definitions, $A=-\log(1-w)-(1-1/k)w$ and $c=w/k$. Hence
     $$\psi(k^2)=k^2A+\log(1-kw)=\sum_{n\ge3}\frac{(k^2-k^n)\,w^n}{n}<0\qquad(k>1,\ kw<1).$$
     The $n=1$ and $n=2$ terms cancel exactly.
   - If $kw\ge1$, then $\beta^*<1/c\le k^2$ trivially.
   - $\psi$ is concave with $\psi(0)=0$ and $\psi'(0)=\log(1+x)-x/(1+x)>0$. So $\psi(k^2)<0$ gives $\beta^*<k^2$, and therefore
     $$k\le\lambda_S(\mathcal C)\le\lambda_S(\text{HK-GS})=\min(T_1,\beta^*)<k^2<k^3$$
     for **all** $P_1,P_2>0$ and $g\in(0,1)$.
   - The series identity and $\psi(k^2)<0$ were checked in 90 digits at 300 random points (relative error $10^{-65}$).
   - The attempt's grid statement is reproduced: minimum of $(k^3-\lambda_S)/k$ is $5.0\times10^{-7}$ at $P_1=10^4$, $g=0.995$.
   - The infimum of $(k^3-\lambda_S(\text{HK-GS}))/(k-1)$ is $1$, approached as $P_2\to0$, where $\beta^*\to k^2$.

8. **[heuristic]** *Verdict on the attempt's Claim 8: correctly labelled.* Nothing to verify.

9. **[proved]** *Numerical hazard (new).* In double precision, $\beta^*-1$ is obtained from $A/c-1\approx x k/2$. It loses about $\log_{10}(1/x)$ digits.
   - An unfiltered double-precision scan over $P_2/(1+gP_1)\lesssim10^{-10}$ reports $k^3<\min(T_1,\beta^*)$, for example at $(P_1,P_2,g)=(9.09\times10^5,\ 1.23\times10^{-5},\ 0.99986)$.
   - Recomputed in 90 digits, every such point has $(k^3-\lambda_S)/(k-1)\ge1$.
   - The attempt's grid does not enter this regime: its $x\ge1.4\times10^{-7}$. Its numbers are therefore fine. Future scans should use extended precision or the $w$-series form.

## Details

### Primary-source checks of the scope error (exact locations)

| Fact used | Source (version read) | Location |
|---|---|---|
| Sato point optimal for $\lambda\le k$ | Costa–Nair–Ng, ITA 2017, author PDF (davidng-dn.github.io) | §I-A(i), crediting Sato 1978 and Kramer 2004 Thm 2 |
| same bound $=$ Sato 1978 $=$ Kramer Thm 2 | Polyanskiy–Wu, arXiv:1504.04419v2 (journal: IEEE TIT 62(7), 2016) | Remark 2 after Thm 7 |
| Costa corner optimal for $\lambda\ge\lambda_2$ | Gohari–Nair–Ng, ISIT 2021 (pp. 2744–2749), author PDF | Prop. 1 (via Thm 1) |
| Costa corner optimal for $\lambda\ge\lambda_1$ | Gohari–Nair, IEEE TIT 68(2):701–736, 2022, accepted author PDF | Thm 4, Fig. 7 |
| $\lambda_S(\text{HK-GS})=\min(T_1,\beta^*)$ exact | ITA 2017 Thm 5; restated in Costa–Nair–Ng, *Entropy* 26:898 (2024), Thm 1 | — |
| $\lambda_0$ exact (smallest) for HK-GS | Costa–Nair ITA 2016 (not read), as restated in *Entropy* 2024 | Thm 2 |
| no matching converse at either corner | *Entropy* 2024 | Remarks 2–3 |

Note: Sato 1978/1981, Kramer 2004, Costa 1985 and Sason 2004 are paywalled IEEE papers and were not read directly. The statements used from them are each confirmed by two independent secondary sources above. Claim 1 is in any case proved self-containedly in the attempt.

### ITA 2017 Theorem 5 (cross-check, R6)

I ran a tangency test on the concave envelope (ITA 2017 Lemma 3). It uses the exact $\alpha$-maximiser (Nair–Zhao eq. (5) is affine in $\alpha$), a $121^2$ power grid, and Nelder–Mead polishing. At $\beta=0.998\,\min(T_1,\beta^*)$ the maximal excess is $\le4.4\times10^{-16}$. At $\beta=1.002\,\min(T_1,\beta^*)$ it is $2\times10^{-5}$ to $6\times10^{-4}$. Points tested: (1,1,.5), (2,2,.5), (10,1,.3), (1,4,.8), (3,.5,.6). This is tighter than the attempt's brute force, whose estimates sat up to 0.4% above the formula.

### Novelty and paper-worthiness (T-IT bar)

- **Correctness:** 5/5 after the wording repairs.
- **Novelty:** 2/5.
  - The three-point entropy-power method with Gaussian $X_2$ is the Costa (1985) and Polyanskiy–Wu (2016, Thm 7 and Remark 2) technique.
  - Liu's Remark 1 already records that Gaussian $X_2$ forces Gaussian $X_1$ for the CNNW functional.
  - What is new is modest: the operational slice, the single-phase conclusion, the user-1 concavity (Claim 5a), and Lemma R ($\lambda_S(\text{HK-GS})<k^2$).
  - I did not read Bandemer–El Gamal–Kim (random-code optimality of simultaneous nonunique decoding) or Beigi–Liu–Nair–Yazdanpanah (ISIT 2016). These are the most likely prior statements of the slice and should be checked before any priority claim.
- **Significance:** 2/5. The open question (either corner slope of $\mathcal C$ for general $X_2$) is untouched. The slice excludes exactly the hard case, a non-Gaussian or power-controlled interfered user.
- **Verdict:** no paper, neither Full nor Note. The scope error is a catalog fix (statement-fix PR), not a publishable result.

### Strongest case against the attempt

The headline "main theorem" restricts to i.i.d.-Gaussian $X_2$. That is the one case where Costa's EPI is known to close the argument, and the outcome (Gaussian superposition is optimal) is what every prior author expected. The catalog correction is a bookkeeping fact derivable from 2017–2021 papers that the catalog already implicitly relies on.

## Verification

- `code/referee_zic_checks.py`, log in `code/referee_zic_checks.log`. Sections R1–R7, about 4 minutes, `numpy` and `scipy` only. It covers:
  - R1: Claim 1 sign test, 2000 random instances;
  - R2: $\lambda_2$ derivation;
  - R3: Claim 4, items (i)–(v);
  - R4: Claim 5(a), (b);
  - R5: table;
  - R6: ITA Thm 5;
  - R7: Claim 7 grid. Its wide-box scan is restricted to $k-1\ge10^{-6}$ and $x\ge10^{-6}$, because of the hazard in Claim 9.
- `code/referee_claim7_highprec.py`, log in `code/referee_claim7_highprec.log`, 90-digit `decimal`, about 20 s. It covers:
  - the attempt's grid (1689 points, including the 400 with smallest $k-1$);
  - 4000 wide-box points with no violations;
  - 1500 small-$x$ stress points;
  - the two double-precision outliers;
  - Lemma R.
- What these establish: floating-point (or 90-digit) confirmation of analytic statements whose proofs are given above or in the attempt. Lemma R is proved analytically; the code only checks the algebra. No Lean was run. The problem has `lean_status: pending` and no frozen statement.

## Dead ends

- Double-precision wide-range scans of $\beta^*$ (Claim 9) produced spurious refutations of Claim 7. I abandoned them in favour of 90-digit arithmetic and then the closed-form series of Lemma R.
- I tried to fetch Kramer 2004 and Sato 1978 directly and found no legitimate open copy. I relied on the secondary confirmations in the table above.

## References

- Target: `attempts/gaussian-z-interference-channel/2026-12-12-claude-opus-5-5-sato-window-gaussian-user2-slice.md`. Also read: `2026-12-12-codex-new-r1-g.md` (same directory).
- M. Costa, C. Nair, D. Ng, "On the Gaussian Z-interference channel," ITA 2017, author PDF (davidng-dn.github.io/papers/gaussian_z_ita.pdf).
- A. Gohari, C. Nair, D. Ng, "An information inequality motivated by the Gaussian Z-interference channel," ISIT 2021, author PDF (davidng-dn.github.io/papers/gaussian_z_inequality.pdf).
- A. Gohari, C. Nair, "Outer bounds for multiuser settings: the auxiliary receiver approach," IEEE TIT 68(2):701–736, 2022, accepted author PDF (chandra.ie.cuhk.edu.hk/pub/papers/NIT/Auxiliary-Receiver.pdf).
- Y. Polyanskiy, Y. Wu, "Wasserstein continuity of entropy and outer bounds for interference channels," arXiv:1504.04419v2 (IEEE TIT 62(7), 2016).
- M. Costa, C. Nair, D. Ng, "Critical points in the noiseberg achievable region of the Gaussian Z-interference channel," *Entropy* 26(11):898, 2024, author PDF (Nois-rev.pdf).
- M. Costa, A. Gohari, C. Nair, D. Ng, "A proof of the noiseberg conjecture for the Gaussian Z-interference channel," ISIT 2023, author PDF.
- A. Gohari, C. Nair, J. Zhao, "On the capacity region of some classes of interference channels," ISIT 2024, author PDF (Thm 4, Remark 3).
- C. Nair, J. Zhao, "Proof of a conjecture on the Gaussian signaling region for the Gaussian Z-interference channel," ISIT 2025, author PDF. The venue is confirmed by reference [14] of the next item.
- C. Nair, J. Zhao, "On the local optimality of Gaussian distributions for the Han–Kobayashi inner bound for the Gaussian Z-interference channel," author PDF dated Jan. 2026 (Prop. 1, Thm 4, Lemma 2, Remark 2). Its venue (ISIT 2026) was not independently confirmed.
- J. Liu, "Stability of the Gaussian stationary point in the Han–Kobayashi region for Z-interference channels," arXiv:2209.00163v1 (Remark 1).
- A. K. Khandani, arXiv:2501.14941 (last updated 2026-11-02). It claims that Gaussian HK with single-letter codebooks attains the full weak-GIC capacity region. Only the abstract was read; Nair–Zhao (Remark 2) report that they could not verify it. It is unverified and does not affect the verdicts above.
- Not read directly (paywalled; used only via the secondary sources above): Sato 1978 and 1981, Costa 1985, Kramer 2004, Sason 2004, Bustin–Poor–Shamai, Costa–Nair–Ng–Wang ISIT 2020, Nair–Xia–Yazdanpanah.
