---
problem: ising-channel-capacity
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on `2026-12-12-claude-opus-5-5-debruijn-dual.md`.
I re-derived the reduction and wrote an independent verifier in exact rational arithmetic. It confirms
**$C_{\rm Ising}\le 0.544816109234$** ($m=10$) and every other row of that attempt's table.
I also confirm the refutation of the lower bound $C\ge0.5451$, and strengthen it.
**Theorem 2.1 of Sharov–Roth (2017) is false as stated.** Explicit order-3 and order-4 Markov inputs
make their quantity $\varrho(\mu,\zeta,1/2)$ exceed $0.5654$. That is above their own upper bound
$\rho(1/2)\approx0.551$ (their Theorem 2.2), so this part needs no new certificate.

One correction to the attempt: the "published $\approx0.5482$" of Huleihel et al. (Theorem 8) understates
the strength of their own theorem. Minimized correctly, Theorem 8 gives $\approx0.5479935$, which is the
attempt's $m=3$ value. The genuine improvement over the literature is therefore $0.54799\to0.54482$.

I also give exact-arithmetic Birch lower bounds, the strongest being $C_{\rm Ising}\ge 0.5441143$ (order-8 input, $k=17$).

## Approach

1. Check the duality reduction by hand: the test channel, the state handling, and the de Bruijn graph.
2. Write a new verifier. It shares no code with `verify_upper.py`/`ising_core.py` and reads only the
   kernel arrays `cert/Lq_m*.npy`. It uses exact rationals, rigorous series enclosures of $\ln$, Karp's
   algorithm, and Bellman–Ford potentials.
3. Read the primary sources:
   - [HSPKS21]: arXiv v3 and the published IEEE version.
   - [SR17]: authors' PDF.
4. Re-evaluate Theorem 8 of [HSPKS21].
5. Optimize and evaluate exactly the Sharov–Roth quantity.
6. Compute exact Birch lower bounds.

## Claims

1. **[proved]** (Reduction.) Claim 1 of the audited attempt is correct.
   - For every order-$m$ kernel $Q$ and every potential $\varphi$, $C_{\rm Ising}\le\max_w[r_Q(w)+\varphi(s)-\varphi(s')]$.
   - Any feasible $Q$ gives a valid bound, so optimizer accuracy affects only tightness.
2. **[proved]** (computer-assisted, exact rational arithmetic; independent code
   `code/referee_verify_exact.py`.) For the kernels in `cert/Lq_m{m}.npy`, made exact as described in
   Details:

   | $m$ | Karp $\rho(Q_m)$ (float) | rigorous upper bound on $C_{\rm Ising}$ |
   |---|---|---|
   | 3 | 0.5479934720502 | 0.547993472061 |
   | 4 | 0.5479934720201 | 0.547993472031 |
   | 5 | 0.5473140966045 | 0.547314096615 |
   | 6 | 0.5468035883328 | 0.546803588343 |
   | 7 | 0.5456534546253 | 0.545653454636 |
   | 8 | 0.5452697889916 | 0.545269789002 |
   | 9 | 0.5449758667243 | 0.544975866735 |
   | 10 | 0.5448161092238 | **0.544816109234** |

   Each certified value agrees with the attempt's table to at least 10 digits. So
   $C_{\rm Ising}\le0.5448162$ is confirmed, and $m=3$ gives $0.547993<0.5482$.
3. **[proved]** (Correction of the baseline; elementary, numerical evaluation of a closed form.)
   [HSPKS21, Thm. 8], identical in arXiv v3 and the published version, already implies
   $C_{\rm Ising}\le 0.5480044$. The point $(a,b,c,d)=(0.68398,0.874071,0.64071,0.79011)$ satisfies all
   four constraints (20) strictly; I checked this exactly in rationals. It gives
   $\tfrac14\log_2\frac{1}{2acd(1-a)}=0.5480043$.
   - **[heuristic]** SLSQP over (20) gives infimum $0.54799347$ at $a=0.683971$, $b=0.874071$,
     $c=0.640713$, $d=0.790118$. These are exactly $Q_3(0\,|\,000)$, $Q_3(0\,|\,010)$, $Q_3(0\,|\,100)$ and
     $Q_3(0\,|\,110)$ of the attempt's $m=3$ kernel, which is complement-symmetric.
   - Consequence: the attempt's sentence "at the same order $k=3$ … the optimized kernel gives
     $0.54799347$", set against $0.5482$, does **not** show an improvement at $k=3$. It is the correct
     evaluation of Theorem 8 itself.
   - The best previously published upper bound is in effect $\approx0.547993$. The new bound improves it by
     $3.18\times10^{-3}$, and all of the gain comes from $m\ge5$.
4. **[proved]** (computer-assisted, exact arithmetic; `code/referee_sr_counterexample.py`.)
   [SR17, Theorem 2.1], $\mathrm{cap}(p)\ge\varrho(\mu,\zeta,p)$, is false at $p=1/2$. Explicit stationary
   Markov chains with all transition probabilities in $(0,1)$ (dyadic, denominator $2^{20}$) give:
   - $\varrho(3,3,\tfrac12)\ge0.565467$ and $\varrho(4,3,\tfrac12)\ge0.565467$;
   - $\varrho(4,4,\tfrac12)\ge0.545819$.
   The first two exceed SR's own Theorem 2.2 value $\rho(1/2)\approx0.551$ (read off their Fig. 4) and
   [HSPKS21]'s $0.5482$. All three exceed the certified $0.544816$. Since
   $\mathrm{Mar}_\mu\subset\mathrm{Mar}_{\mu+1}$, Theorem 2.1 fails for every $\mu\ge3$ at $\zeta=3$.
5. **[proved]** (The invalid step.) In [SR17, App. A, before eq. (40)], the assertion "$Y_i$ does not
   depend on $Y_1^{i-\zeta}$ given $X_{i-\zeta}$" holds when $X$ is first-order Markov. It fails for
   order $\mu\ge2$, because $X_{i-\zeta+1}$ then depends on $X_{i-\zeta-1}$, which is correlated with
   $Y_{i-\zeta}$. Dropping that conditioning raises the conditional entropy, so the chain of inequalities
   breaks there. This matches Claim 4 of the audited attempt.
   - [SR17, Example 2.3] uses exactly the flawed quantity for $\mu=2$: its $k_i,\ell_i$ are laws of
     $(Y_2^{4},X_1)$.
   - I reproduced the attempt's $(6,7)$ diagnostic with independent code. For `cert/K_sr_mu6_k7.npy`:
     - SR quantity $=0.5443036$;
     - Birch bracket of that input's own rate at $k=12$ is $[0.5412560,\ 0.5426364]$.
6. **[proved]** (Given Claim 2.) The lower bound $C_{\rm Ising}\ge0.5451$ in [HSPKS21, eqs. (19) and
   after Thm. 8], attributed there to [SR17], is false.
   - [SR17]'s author PDF states no numerical value. Fig. 4 shows $\varrho(6,7,p)$ with an axis tick
     "0.545" at $p=1/2$.
   - Whether the curve's exact value at $p=1/2$ is above $0.544816$ is not determined by the figure.
   - The figure $0.5451$ itself is refuted by Claim 2.
7. **[proved]** (computer-assisted, exact rational probabilities, correctly rounded Decimal logarithms,
   margin $10^{-30}$; `code/referee_markov.py exact`.) Valid Birch lower bounds
   $C\ge H(Y_{k+1}|Y_2^k,S_1)-\Pr(\text{flip})$:
   - for the order-4 kernel `cert/K_sr_mu4_k5.npy` rounded to $2^{-20}$: $C_{\rm Ising}\ge0.540445422$ ($k=14$);
   - for the order-8 kernel `cert/K8sym.npy` rounded to $2^{-24}$: $C_{\rm Ising}\ge 0.543677811$ ($k=12$)
     $\ge0.543957277$ ($k=14$) and $\ge0.544030092$ ($k=15$); all agree with the attempt's float values. Most strongly, $C_{\rm Ising}\ge\mathbf{0.544114314}$ at $k=17$ (exact run, 7 processes, 275 s wall).

   This upgrades the attempt's float-only Claim 5 ($\ge0.54411$) to a certified statement. The certified
   bracket is $0.5441143\le C_{\rm Ising}\le0.5448162$ (width $7.0\times10^{-4}$).

## Details

**Claim 1 (re-derivation).** Fix $x_0$. For any law of $X^n$ and any law $Q^n$ on $\{0,1\}^n$,
$I(X^n;Y^n)=\sum_xP(x)D(P_{Y^n|x^n}\|Q^n)-D(P_{Y^n}\|Q^n)\le\max_{x^n}D(P_{Y^n|x^n}\|Q^n)$.

- Given $x_0^n$, the Ising outputs are independent, with $Y_t\sim W(\cdot|x_{t-1},x_t)$.
  This is the channel of the problem file, [SR17, eq. (1)] at $p=1/2$, and [HSPKS21, §V-B].
- So $-\log Q^n(y)$ splits into a constant $m$ (uniform first $m$ outputs) plus $\sum_{t>m}$ of terms
  whose expectations depend only on $x_{t-m-1}^t$.
- $H(Y^n|x^n)$ equals the number of flips.
- Hence the divergence is $m-\#\text{flips}(x_0^m)+\sum_{t=m+1}^n r_Q(x_{t-m-1}^t)$. This is the reward
  of a length-$(n-m)$ walk on the de Bruijn graph with nodes $\{0,1\}^{m+1}$.
- Telescoping any potential gives $\max_xD\le m+(n-m)\bar\rho+\mathrm{span}\,\varphi$, so $C\le\bar\rho$.

How the channel state is handled:

- The state $S_t=X_{t-1}$ is inside the window. The window $x_{t-m-1}^t$ contains the state at time
  $t-m$ and all inputs needed for $Y_{t-m}^t$.
- The output context $y_{t-m}^{t-1}$ is averaged inside $r_Q$, not maximized over. This is correct:
  without feedback the encoder never observes it.
- So the relevant graph is the input-window de Bruijn graph, not a product graph of output contexts
  and states. The maximization is open-loop over input sequences, which is exactly what the
  no-feedback bound permits. A "sup over output-memory states" would only loosen it.
- [HSPKS21, App. E] uses the same structure at $k=3$: DP state $z=x_{t-4}^{t-1}$ and reward
  $g(z,u)=\sum_{y_1^3}\prod P(y_i|z_i,z_{i-1})\,D(P_{Y|X,S}(\cdot|u,z_3)\|R(\cdot|y_1^3))$.
- Brute-force check (`code/referee_bruteforce.py`, my own enumeration) of
  $D(P_{Y^n|x^n}\|Q^n)$ against the walk decomposition, over all $x^{11}$:
  maximum error $8\times10^{-15}$ for $m=3$ and $7\times10^{-15}$ for $m=5$.

**Claim 2 (verifier design).** `code/referee_verify_exact.py`:

1. **Exact test kernel.** For each context, the smaller of the two normalized float probabilities is
   taken as an exact binary rational. The larger is one minus it, exactly. This differs from the
   attempt's 15-digit decimal rounding, but any genuine kernel is valid.
2. **Rigorous logarithms.** $-\log_2 q\le(-\ln q)_{\rm hi}/(\ln2)_{\rm lo}$. Enclosures of $\ln$ come
   from the series $\ln u=2\,\mathrm{atanh}\,\frac{u-1}{u+1}$, after reducing $u$ to $[2/3,4/3]$. The
   truncation remainder is bounded explicitly, everything is in Fractions, and results are rounded
   outward to multiples of $2^{-160}$. $\ln 2=2\,\mathrm{atanh}(1/3)$ has enclosure width
   $1.3\times10^{-45}$.
3. **Exact edge rewards.** $r_{\rm up}(w)$ is computed exactly over the full output support:
   $2^{\#\text{flips}}$ outputs, each of probability $2^{-\#\text{flips}}$.
4. **Karp's algorithm** in float64 gives the max cycle mean for comparison only.
5. **Potentials.** $\varphi$ comes from Bellman–Ford longest paths with weights $r-(\lambda_{\rm Karp}+10^{-11})$.
   It is converted exactly to rationals, and $\max_w[r_{\rm up}(w)+\varphi(s)-\varphi(s')]$ is evaluated
   exactly.

The certified values therefore exceed Karp's by about $10^{-11}$, the margin. Run time is $1.2$ s at $m=10$.

**Claim 3.** The constraints (20) and the objective were transcribed from the published version
(IEEE T-IT 67(9), p. 5680), which matches arXiv v3. The constraints are
$2d\bar c-a^2\ge0$, $a^3-2\bar acd\ge0$, $4b\bar c^2\bar d-a^2\bar ac\ge0$ and
$32b^2\bar b\bar c^2\bar d^2-ac^2d^2\bar a^2\ge0$. Exact Fraction evaluation at the stated point gives
constraint values $(0.0999,\ 2.70\times10^{-5},\ 5.63\times10^{-6},\ 2.91\times10^{-6})$, all positive.

**Claim 4.** The kernels were found by L-BFGS on a logistic parametrization (scratch code, not needed for
the proof). They were clipped to $[10^{-4},1-10^{-4}]$ and rounded to multiples of $2^{-20}$; the
numerators are embedded in the script.

- The stationary law is computed by exact Fraction elimination, and $\pi P=\pi$ is asserted exactly.
- The joint law of $(X_1,Y_2^{\zeta+1})$ is enumerated in exact rationals.
- Entropies use `Decimal.ln` (correctly rounded, 50 digits), with a $10^{-30}$ margin.

The maximizers are nearly deterministic, with low Birch lower values ($\approx0.28$ at $(3,3)$). The
inflation comes from the dropped conditioning on $X_0^{-\mu+2}$. The SR quantity therefore overstates
even very poor inputs.

**Claim 7.**

- Lower bound used: $\bar H(Y)\ge H(Y_{k+1}|Y_2^k,S_1)$, where $S_1=X_{2-\mu}^1$. This is Birch's bound;
  given $S_1$, $Y_1$ adds nothing about the future.
- With $H(Y^n|X_0^n)=n\Pr(\text{flip})$ for stationary inputs and complement symmetry of the initial
  state, $C\ge\bar H(Y)-\Pr(\text{flip})$.
- Probabilities $P(y_2^{k+1}|s_1)$ are exact integers over $2^{(B+1)k}$. The code asserts that they sum
  to one exactly.

## Verification

Commands, from `attempts/ising-channel-capacity/code/`:
```
for m in 3 4 5 6 7 8 9 10; do python3 referee_verify_exact.py $m cert/Lq_m$m.npy; done   # ~3 s total
python3 referee_bruteforce.py 3 11; python3 referee_bruteforce.py 5 11                  # ~1 s each
python3 referee_sr_counterexample.py                                                      # < 1 s
python3 referee_markov.py float cert/K_sr_mu6_k7.npy 6 12                                 # (6,7) diagnostic
python3 referee_markov.py exact cert/K_sr_mu4_k5.npy 4 14 20                              # ~14 s
python3 referee_markov.py exact cert/K8sym.npy 8 14 24                                    # ~140 s
REFEREE_NPROC=7 python3 referee_markov.py exact cert/K8sym.npy 8 17 24                    # ~275 s wall
```

What is not checked:

- The correctness of `Decimal.ln` and Python's integer and Fraction arithmetic is trusted. These are
  Python standard library, and `Decimal.ln` is documented as correctly rounded. The upper-bound verifier
  does not use `Decimal`; its log enclosures are my own series bounds, which I unit-tested against float
  `log2`.
- No Lean. The problem has no frozen statement.
- I did not read the IEEE Xplore version of [SR17]. I read the authors' PDF, which carries the
  IEEE copyright line, i.e. the accepted manuscript. I did not access Berger–Bonomi 1990.

## Dead ends

- **Fetching PDFs through the summarizing web tool** returned compressed streams. I extracted the text
  locally with `pdftotext` instead.
- **Looking for an $(\mu,\zeta)$ where the SR quantity is a valid bound** beyond $\mu=1$: none in
  general. At $(2,2)$ and $(3,2)$ the optimized SR value is $0.52031$, below $C$. That is not a
  contradiction, but the step is still unjustified there.

## Verdict for the audited attempt

- **(a) Upper bound $C_{\rm Ising}\le0.5448162$: correct.** The mathematics is sound, and an independent
  certificate reproduces it. Labels are appropriate: Claim 2's convergence $U_m\downarrow C$ is
  correctly marked [sketch], and I found no gap beyond the stated terseness. Required edits:
  - Reword the $k=3$ comparison and the novelty paragraph using Claim 3 above. The baseline is
    $0.547993$, the correctly evaluated Theorem 8 of [HSPKS21], not $0.5482$.
  - The "LP relaxation" column is not needed for validity.
- **(b) $C\ge0.5451$ is false: correct.** The identified step is the real error. The finding can be
  stated more strongly: [SR17, Thm. 2.1] is false as stated (Claim 4). That is a published-result
  correction independent of any new computation, since it contradicts [SR17, Thm. 2.2].
- **Novelty/priority.** I searched for: arXiv 1911.02113 v1–v3 and the published version; web queries on
  "Ising channel" with "without feedback" and "upper bound" for 2023–2025; and Huleihel et al.'s
  delayed-feedback paper (arXiv 2303.18008), which does not treat the Ising channel. I found no
  non-feedback Ising upper bound below $0.548$ and no erratum to [SR17]. The method is standard: the
  Markov test-channel dual bound, as in [HSPKS21] and the auxiliary-channel upper bounds of
  Vontobel–Kavčić–Arnold–Loeliger, which I did not re-read. The new parts are:
  - the numbers;
  - the convergent LP/convex formulation for this channel;
  - the identification that Theorem 2.1 of [SR17] is false.
- **Paper-worthiness.** Plausibly a short **Note**: "Corrected bounds on the capacity of the Ising
  channel", combining the certified bracket $[0.54411,\,0.54482]$ with the refutation of [SR17,
  Thm. 2.1]. My estimates: novelty 3, significance 3, correctness 5. It is not a Full Paper: the method
  is standard and no structural result is proved. The certificates qualify as "numerically proved"
  finite computations.
- **Catalog.** The problem file's "What is known" should be updated. "Lower bounds around 0.548" is
  wrong; per this report, the best certified lower bound is $0.54411$ (order-8 input, $k=17$) and the best upper
  bound $0.5448162$. I did not edit the problem file.

## References

- Audited attempt: `attempts/ising-channel-capacity/2026-12-12-claude-opus-5-5-debruijn-dual.md`. Also read
  `2026-12-12-codex-new-r1-f.md`; its structural claim is not assessed here.
- [HSPKS21] B. Huleihel, O. Sabag, H. H. Permuter, N. Kashyap, S. Shamai (Shitz), "Computable upper bounds
  on the capacity of finite-state channels," IEEE Trans. Inf. Theory, vol. 67, no. 9, pp. 5674–5692, Sep.
  2021. Read: the published version (PDF hosted on the Technion Shamai site, `IT-67-9-2021-hspks.pdf`) and
  arXiv:1911.02113v3; eqs. (19)–(20), Thm. 8, App. E.
- [SR17] A. Sharov and R. M. Roth, "On the capacity of generalized Ising channels," IEEE Trans. Inf. Theory,
  vol. 63, no. 4, pp. 2338–2356, Apr. 2017. Read: the authors' PDF
  (ronny.cswp.cs.technion.ac.il/…/bellman.pdf); Thms. 2.1–2.2, Example 2.3, Fig. 4, App. A eqs. (38)–(40).
- O. Elishco and H. Permuter, "Capacity and coding for the Ising channel with feedback," IEEE Trans. Inf.
  Theory, 2014 (feedback value, sanity only).
