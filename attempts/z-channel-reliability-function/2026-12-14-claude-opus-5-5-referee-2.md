---
problem: z-channel-reliability-function
date: 2026-12-14
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on `2026-12-13-codex-scheduled.md`, called [S] below. [S] extends the exact Z-channel reliability interval $[R_1,R_{\rm cr}]$ from $p\ge0.49$ down to $p\ge0.459684$. I audited every step, together with the unrefereed results it relies on:

- the reveal lemma and prefix-list argument of `2026-12-12-codex-new-r1-d.md`, called [Z1];
- the truncated Krawtchouk estimate of `../dmc-zero-rate-error-exponent/2026-12-12-codex-serial-r1.md`, Claim 2, called [K].

I found no mathematical error. I re-certified [S]'s numerical range independently with ball arithmetic over whole $z$-tiles. I also proved a small sharpening: the same theorem holds for every $p\ge0.45859984$ ($z\ge0.6772$).

Floating-point exploration puts the limit of [S]'s tools at $p\approx0.4585$. A sketched constant-weight straight-line floor would move it to about $p\approx0.442$.

Verdict: correct, but an incremental advance of low significance. **Hold/archive** as a standalone manuscript.

The earlier referee file, `2026-12-13-claude-opus-5-5-referee.md`, refereed `2026-12-12-claude-opus-5-5-shadow-composition-ceiling.md`, not [S] or [Z1]. Its verdict was: no false headline claim, low novelty, not paper-worthy. Its Claim 5 recomputed [Z1]'s test in floating point only.

## Approach

1. Re-derived [S] Claims 1–3 by hand, including the envelope minimisation and the closed forms of $A$ and $B$.
2. Re-derived the load-bearing results imported from other files:
   - [Z1] Claim 2 (reveal lemma, constant $\lambda$), Claim 4 (the range $z\ge0.7$), and the prefix-list straight line;
   - [K] Claim 2, which nobody had refereed before.
3. Wrote new code (`code/referee2_*.py`):
   - exact and high-precision checks of the reveal identities on small configurations;
   - an `arb` ball-arithmetic certificate in which $z$ is a ball covering each tile, so no monotonicity in $z$ is assumed between grid points;
   - a floating-point study of how far the method can be pushed.

## Claims

Notation and units (nats) as in [S]: $z=\sqrt p$, $T=-\ln p$, $q=z/(1+z)$, $a=\ln2-\ln(1+z)$, $S=\ln2-h(q)$, $r=R_1=h(\tfrac12-\sqrt{q(1-q)})$, $t=R_{\rm cr}=\ln2-\tfrac{1+z}2h(q)$.

1. **[proved]** Audit of what [S] proves. [S] Claim 3 states that $E_-(R,p)=E_+(R,p)=E_r(R,p)=a-R$ on $[R_1,R_{\rm cr}]$ for every $p\in[0.459684,1)$. This is correct as stated, given the dependencies listed in Claim 5 below, which I also checked.
   - **Lower bound.** Gallager's random-coding bound at $\rho=1$ with uniform input.
   - **Upper bound at $R_1$.** The chain of steps is:
     - expurgate to a constant-weight subcode with small maximum ambiguity;
     - apply the constant-composition sphere-packing exclusion of light weights ([S] Claim 1);
     - apply a Z-specific overlap ("reveal") lemma ([S] Claim 2);
     - apply the truncated first-LP (Kalai–Linial/MRRW-type) Krawtchouk lower bound on short-pair energy ([K] Claim 2).

     This is the Z-channel analogue of Barg–McGregor's BSC Theorem 17. It is neither the McEliece–Omura minimum-distance bound nor an asymmetric-distance bound.
   - **Upper bound on $(R_1,R_{\rm cr}]$.** The Shannon–Gallager–Berlekamp prefix-list straight line, anchored at $(R_1,a-R_1)$ and at $E_{\rm sp}(R_{\rm cr})=a-R_{\rm cr}$.
   - **Definition of "first binary LP threshold".** $R_1=h(\tfrac12-\sqrt{q(1-q)})$ is the rate at which the first MRRW linear-programming bound on relative distance equals $q$. Above it, every binary code has exponentially many pairs at relative distance below $q+\epsilon$.
2. **[proved]** [S] Claim 1, the composition converse, is correct. It is the classical constant-composition sphere-packing bound (Haroutunian; Csiszár–Körner) restricted to one admissible test channel. Every test channel $V\ll W_Z$ is itself a Z-channel, so the restriction loses nothing.
   - The monotonicity criterion $1/w_0-1+x>e$ (the paper uses $11/4$) is correct; I re-derived the derivative identity.
   - **Verdict: PASS.**
3. **[proved]** [S] Claim 2 is a correct generalisation of [Z1] Claim 2 from constant $\lambda$ to piecewise-constant $\lambda(x)$.
   - **Ingredients checked by hand:** the uniform posterior, $\mathbb E[1/L_T]\le e^{-\sqrt n}$, the shorter-shell cap, Cauchy–Schwarz outside $I$, the reveal derivative, the tangent inequality (valid for every $\lambda>0$), integration with factor $e^{\Lambda(x)}$, and the closed forms of $A$ and $B$.
   - **Exact checks:**
     - the identity $\mathbb E[1/L_T]=\Pr_I(\text{compatible})/(Kp^{ns})$ holds exactly on 40 random configurations (K1);
     - the derivative formula $\tfrac{d}{du}\mathbb E\ln(K/L_u)=\mathbb E\sum-b_j\ln b_j$ holds to $10^{-40}$ (K2).
   - **Verdict: PASS.**
4. **[proved]** The numerical part of [S] Claim 3 is sound, and the 2,200 rational tiles do cover the continuum $z\in[0.678,0.70]$.
   - Coverage rests on endpoint monotonicity:
     - $r$ and $a$ decrease in $z$;
     - $t$ decreases, since $\tfrac{d}{dz}[(1+z)h(q)]=\ln\tfrac{1+z}z>0$;
     - $h(q)$ and $B$ increase (the integrand $e^{-Tx}$ increases in $z$);
     - $G(\cdot,w_0)$ increases in $s$;
     - $D(x\|p)$ decreases in $p$ for $x>p$.

     I verified each of these, and every enclosure in `composition_reveal_certificate.py` points the right way.
   - **Independent re-certification.** Without any monotonicity assumption, ball arithmetic with $z$ a ball covering each of 22,000 tiles re-certifies all eight scalar conditions on $[0.678,0.70]$. The minimum margins are $2.9\times10^{-6}$ (rate slack) and $6.4\times10^{-5}$ (overlap).
   - **Verdict: PASS.**
5. **[proved]** The dependencies are correct.
   - **(a) [K] Claim 2, the truncated Krawtchouk estimate. PASS.** I re-derived:
     - the Jacobi-matrix domination $(nv'-i)G\succeq cnG$, which holds iff $s>\tau(v')$ because $2\sqrt{\tau(1-\tau)}=1-2v'$;
     - nonnegativity of the linearisation coefficients;
     - the location of the maximum of the generating function on the circle (at angle $0$ iff $i\le nv'$);
     - the diagonal cost $f(0)\le e^{nh(s)+o(n)}=o(M)$, using $h(s)<h(\tau(v))\le R$.

     The final exponent identity holds to $10^{-41}$ in check K4. One remark: the estimate is stated for $q\le v<\tfrac12$ only. At $v\ge\tfrac12$ the identity fails, and my first test run showed this.
   - **(b) Prefix-list straight line. PASS.** The rate split $m/n\to(t-R)/(t-r)$ gives effective prefix rate exactly $t$ and the chord $a-R$, which I verified algebraically. $E_{\rm sp}(t)=a-t$ needs $\max_QE_0(\rho,Q)\le a+(\rho-1)t$ for all $\rho\ge0$, not only $\rho\le1$. A grid over $z\in[0.60,0.995]$, $\rho\in[0,60]$ and 4001 values of $Q$ gives maximum excess $3\times10^{-16}$ (check K5, floating point). [D] proves it analytically and has been refereed.
   - **(c) [Z1] Claim 4 ($z\ge0.7$). PASS.** I re-checked every rational inequality and monotonicity step of its analytic proof. As a cross-check, a ball-arithmetic certificate of its test with $\lambda=9/5$ covers $[0.70,0.995]$ in 590 tiles, with minimum margin $4.8\times10^{-4}$.
6. **[proved]** (Sharpening.) $E_-(R,p)=E_+(R,p)=a-R$ on $[R_1,R_{\rm cr}]$ for every $p\ge0.45859984$ ($z\ge0.6772$). At $z=0.6772$ the interval is about $0.07644$ to $0.18395$ bits per use.
   - **Proof.** On $[0.6772,0.678]$ apply [S]'s own argument with eight equal tangent pieces
     $$\lambda=(1.716,1.645,1.585,1.536,1.493,1.456,1.423,1.394)$$
     and a per-tile floor $w_0\in[0.3460,0.3462]$. Ball arithmetic certifies all eight conditions on 800 tiles of width $10^{-6}$, with minimum margins $2.9\times10^{-6}$ (rate), $4.6\times10^{-6}$ (composition) and $9.9\times10^{-6}$ (overlap); see `code/referee2_certificate.py`, Part B.
   - **For $z\ge0.678$.** [S] together with Claim 4 above.
7. **[heuristic]** (Ceiling of [S]'s tools, floating point.)
   - **Composition floor.** With the exact constant-composition sphere-packing floor ($w_0\approx0.3461$ at $z=0.678$), optimal tangent schedules give thresholds of:
     - $z=0.677784$ with 1 piece;
     - $z=0.677278$ with 2 pieces;
     - $z=0.677148$ with 4 pieces;
     - $z=0.677115$ with 8 pieces;
     - $z\approx0.67710$ with the pointwise-optimal tangent ODE $F'=-m\ln(1-(\sigma-F)/m)$.

     So the method is exhausted near $p\approx0.4585$, and Claim 6 is within $10^{-4}$ of that limit.
   - **Obstruction.** The reveal bound is tight at the floor weight $w=w_0$. Raising $w_0$ requires a better converse for light constant-weight codes than single-letter sphere packing.
8. **[sketch]** (A constant-weight straight line would move the threshold to $p\approx0.44$.)
   - **Bound.** For constant-weight-$w$ codes at rate $r$, choose the prefix coordinates at random. All but an exponentially small fraction of codewords then have prefix and suffix weight fractions within $\epsilon$ of $w$. Keep a largest exact weight class. Apply the SGB product lemma: its suffix codes are subsets of the code's suffixes, hence constant-weight. Then use Plotkin plus the pair inequality on suffix lists of size $L=e^{\sqrt n}$. This gives
     $$E(r;w)\le\Big(1-\frac r{R_2}\Big)Tw(1-w)+\frac r{R_2}E_{\rm sp}(R_2,w)\qquad(R_2>r).$$
   - **Effect.** Numerically this raises the excluded floor to $w_0\approx0.3855$ and the threshold to $z\approx0.6645$ ($p\approx0.4416$).
   - **Status.** I did not write the full proof or certify it, so this is a sketch only.

## Details

**Envelope step of [S] §3.** $G(s,w)=As^2/(1-w)-B(w-s)$ is convex in $w$ with minimiser $w^*=1-s\sqrt{A/B}$, so the minimum over $w\ge w_0$ is taken at $\max(w_0,w^*)$.
- Where $w^*\ge w_0$, the slope of $s-G$ in $s$ is $1-B-2\sqrt{AB}$.
- Where $w^*<w_0$, the slope is $1-B-2As/(1-w_0)$, which decreases in $s$.
- The two slopes agree at the switch, and the second is still positive at $s_q$ by the certified condition.

So $\sup_{s\le s_q}(s-G)=s_q-G(s_q,w_0)$. Since $Ts_q+S=a$ exactly (check K4: $h(q)=\ln(1+z)-q\ln z$), the overlap condition is equivalent to $TG(s_q,w_0)>r-S$. Strictness and continuity cover cutoffs $v\downarrow q$.

**Closed form of $B$ for $N$ equal pieces.** On piece $k$ the integral is
$$c_k\,e^{-\Lambda_k-\lambda_kx_{k+1}}\big(e^{(\lambda_k-T)x_{k+1}}-e^{(\lambda_k-T)x_k}\big)/(\lambda_k-T),$$
where $\Lambda_k$ is the mass of $\lambda$ to the right of the piece. For $N=2$ this reproduces [S]'s two-term formula. K3 checks it against direct ODE integration: maximum difference $2\times10^{-6}$, which is the Euler step error.

**Expurgation.**
- Restricting to a largest weight class and ML re-decoding does not increase the total error mass.
- Uniform tie-breaking gives ambiguity at most twice the error.
- Keeping the better half gives maximum ambiguity at most $4(n+1)P_{e,\min}$.
- Small maximum ambiguity excludes repeated codewords.

All of this is correct. Excluding a limiting weight fraction $\le w_0$ along subsequences, and then applying the reveal lemma with $w_n\ge w_0$, is logically sound.

**Dependency-reduced enclosures used in my certificate.**
- $\tfrac12-\sqrt{q(1-q)}=(1-\sqrt z)^2/(2(1+z))$;
- $(1+z)h(q)=(1+z)\ln(1+z)-z\ln z$.

Both are exact identities, verified to $10^{-47}$. Without them, naive ball evaluation of $r$ over-widens by a factor of about 20.

**Presentation defects in [S]** (none affects correctness):
- Claim 3 is labelled `[proved]` while it rests on [K] Claim 2, which had not been refereed before this report. It is now checked here.
- The 2,200-tile certificate needs the monotonicity facts listed in Claim 4, but [S] states only one of them ("$B$ increases with $z$").
- [S] uses $11/4$ where $e$ suffices.
- "First binary LP threshold" should be identified explicitly as the MRRW first LP bound inverted at relative distance $q$.

## Verification

All scripts are new and do not import the authors' code.

- **`code/referee2_certificate.py`** (python-flint `arb`, 160-bit; about 1 s):
  ```
  A (target scheme): certified 22000 ball tiles on [0.678, 0.7]; min margins: 0.0714, 0.0387, 2.93e-06, 8.69e-05, 0.136, 0.0178, 0.477, 6.44e-05
  B (sharpened): certified 800 ball tiles on [0.6772, 0.678]; min margins: 0.0744, 0.032, 2.93e-06, 4.57e-06, 0.144, 0.0178, 0.483, 9.92e-06
  C (Z1 Claim-4 test, lambda=9/5): certified 590 ball tiles on [0.70, 0.995]; min overlap margin 0.000484 nats
  ```
  The margins are, in order:
  1. $t-r$;
  2. $1/w_0-1+x-e$;
  3. $r-I(w_0,x)$;
  4. $a-r-w_0D$;
  5. $w_0-s$;
  6. the switch condition;
  7. the slope condition;
  8. the overlap condition.

  Rational auxiliary parameters are proposed in floating point, and certification uses only balls.
- **`code/referee2_checks.py`** (about 4 s):
  - K1: exact `Fraction` identity on 40 configurations.
  - K2: 40-digit derivative identity, error $1.8\times10^{-40}$.
  - K3: $A,B$ closed forms (floating point).
  - K4: Krawtchouk exponent identity and $Ts_q+S=a$, error $<2\times10^{-41}$.
  - K5: supporting line for $\rho\le60$ (floating point, excess $3\times10^{-16}$).
- **`code/referee2_sharpen_float.py`** (about 4 s): Claims 7–8, floating point only.
- I also re-ran [S]'s script; it reproduces its printed margins.
- **What is certified.** The scalar inequalities of Claims 4 and 6 and the K1, K2 and K4 identities. The asymptotic arguments are hand-checked, not machine-checked.
- **Lean.** No Lean work was done; the problem has `lean_status: pending` and no frozen statement.

**Primary-source log.**
- **Barg–McGregor**, IEEE T-IT 51(12), 2005. Read arXiv cs/0407011 via ar5iv (version not labelled on that page): Theorem 17 (BSC, $0.046\le p<\tfrac12$, $R_1=\bar R(2\rho(1-\rho))$), Theorem 2 (Litsyn's distance-distribution bound), and the pruning/reverse-union overlap method.
- **Not re-read this session:**
  - SGB 1967 Parts I–II: the product lemma and the list sphere-packing bound, used as stated in [Z1] and [S];
  - Gallager 1968;
  - Csiszár–Körner;
  - Burnashev 2015 (arXiv 1603.04564, abstract only).
- **Searches:**
  - "Z-channel reliability function error exponent below critical rate exact";
  - "binary asymmetric channel reliability function below critical rate … 2024–2026".

  They found Chen–Alajaji's Z-channel Poor–Verdú report (TR11), which conjectures but does not prove exactness and says nothing exact below the critical rate. They found no exact subcritical result for the Z-channel or any asymmetric binary channel. Consistent with both earlier files, I found no prior exact interval for the Z-channel.

**Four-axis triage (IEEE T-IT bar).**

| Scope | Correctness | Novelty | Significance | Exposition |
|---|---|---|---|---|
| [S] alone | 4/5 (cap: Lean pending; dependencies are attempt-level) | 2/5 | 2/5 | 3/5 |
| [Z1] + [S] + [K] combined | 4/5 | 3/5 | 2/5 | 3/5 |

- **Novelty, [S] alone.** The increment over [Z1] is the classical constant-composition exclusion inserted into [Z1]'s reveal lemma, plus a two-piece tangent.
- **Significance, [S] alone.** It moves $p$ from $0.49$ to $0.4597$. The interval covers less than 0.11 bits per use, only in the high-noise regime, and the tools stall at $p\approx0.4585$.
- **Combined package.** It would be the first exact subcritical interval for an asymmetric channel, which is a genuine Barg–McGregor analogue. But it holds only for $p\gtrsim0.46$, against $0.046$ for the BSC, and its LP1 route has a hard ceiling at $p^*\approx0.00558$ that it is nowhere near.

**Strongest case for rejection.**
- The result is a narrow-window Z-channel transcription of Barg–McGregor's 2005 method, with a different overlap device.
- The noise range ($p\ge0.4586$, out of the LP1-feasible range $p>0.0056$) is dictated by a lossy overlap lemma rather than by the problem.
- The gain over the prior attempt is about $0.03$ in $p$, and further tuning gains about $10^{-3}$.
- Every ingredient except the reveal lemma is classical: constant-composition sphere packing, SGB straight lines, MRRW/Kalai–Linial polynomials.
- The proof spans three unpublished files and has no Lean formalisation.

**Recommendation: Hold/archive** (Novelty 2, Significance 2 for [S]; the combined package still has Significance 2).

If a consolidated Note is attempted later, for example after Claim 8 is proved and certified to reach $p\approx0.44$, or after a stronger overlap lemma, it may include only:
- (i) the composition converse ([S] Claim 1);
- (ii) the reveal lemma with piecewise tangents ([S] Claim 2 / [Z1] Claim 2);
- (iii) the truncated Krawtchouk estimate ([K] Claim 2), credited as an LP1/Kalai–Linial-type bound;
- (iv) the prefix-list straight line and $E_{\rm sp}(R_{\rm cr})=a-R_{\rm cr}$;
- (v) the main theorem for $p\ge0.45859984$ (Claim 6 here) or for $p\ge0.459684$ ([S]), with the ball-arithmetic certificate.

It must not include Claims 7–8 as theorems.

## Dead ends

- **Adding pieces to the tangent schedule** (8 pieces, then the pointwise-optimal ODE) gains only $\Delta z\approx2\times10^{-5}$ beyond 4 pieces.
- **The pair-inequality composition localisation** of the shadow attempt (Claim 3 there) excludes only $w\lesssim0.20$ here. It is dominated by sphere packing ($w\lesssim0.346$).
- **Naive interval evaluation** of $r(z)$ over a tile over-widens by about 20 times because of the dependency through $q(1-q)$. It is fixed by the closed form $(1-\sqrt z)^2/(2(1+z))$.

## References

- **Target [S]:** `2026-12-13-codex-scheduled.md` and `code/composition_reveal_certificate.py`.
- **[Z1]:** `2026-12-12-codex-new-r1-d.md`.
- **Shadow attempt:** `2026-12-12-claude-opus-5-5-shadow-composition-ceiling.md`. Its referee: `2026-12-13-claude-opus-5-5-referee.md`.
- **[K]:** `../dmc-zero-rate-error-exponent/2026-12-12-codex-serial-r1.md`. **[D]:** `../dmc-zero-rate-error-exponent/2026-12-06-gemini-4-neon-supporting-line-liminf-equivalence.md`.
- A. Barg and A. McGregor, "Distance distribution of binary codes and the error probability of decoding," *IEEE Trans. Inf. Theory* 51(12):4237–4246, 2005 (arXiv cs/0407011).
- C. E. Shannon, R. G. Gallager, E. R. Berlekamp, *Inform. Control* 10, 1967.
- R. J. McEliece, E. R. Rodemich, H. Rumsey, L. R. Welch, *IEEE Trans. Inf. Theory* 23(2), 1977 (first LP bound).
- I. Csiszár and J. Körner, *Information Theory*, 2nd ed., 2011 (constant-composition sphere packing).
- Chen and Alajaji, Queen's Univ. technical report TR11 (Z-channel Poor–Verdú bound), seen via search only.
