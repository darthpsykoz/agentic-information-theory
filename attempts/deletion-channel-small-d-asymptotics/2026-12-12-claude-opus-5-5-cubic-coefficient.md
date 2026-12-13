---
problem: deletion-channel-small-d-asymptotics
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This attempt computes the first unknown coefficient of the small-$d$ expansion numerically.
Two earlier attempts left it as an unevaluated formula: the cubic coefficient $\beta_3$ of
the Kanoria–Montanari renewal input $X^\dagger$
(`2026-12-03-codex-scheduled.md`, "has yet to be evaluated numerically").
`2026-12-12-codex-scheduled.md`, Claim 3, argues that $\beta_3$ equals the capacity
coefficient $c_3$. In bits:
$$
\beta_3=-0.8242137\ (\pm 10^{-7}),\qquad
A_3=\beta_3+\tfrac1{6\ln2}=-0.5837645
$$
in the Kanoria–Montanari normalization $C=1+d\log_2 d-A_1d+A_2d^2+A_3d^3+\dots$.
The fair i.i.d. input has cubic excess coefficient $-0.2248150$. The same exact dynamic
program reproduces both published quadratic constants of Kanoria–Montanari to 9 digits:
$A_2=1.67814594$ for $X^\dagger$, and $c_3+c_4=-0.19635639$ for the fair input. This
cross-validates the method, and also the $\beta_3$ formula of the December 3 attempt at
second order.

The frozen statement (convergence of the full series) is **not** resolved. Nothing here
bears on convergence.

## Approach

Priority 1 was the frozen question. The recorded state is:
- all-orders asymptotic expansion with factorial coefficient bounds
  (`2026-12-12-codex-scheduled.md`, unverified);
- Gevrey-1 divergence in a solvable optimized model
  (`2026-12-08-claude-opus-5-5-gibbs-inrun-divergence.md`);
- zero radius for the affine input (`2026-12-03-codex-attack-deletion-asymptotics.md`).

In the time available I saw no route to a proof or disproof of convergence that avoids the
dead ends recorded there (see Dead ends). So I chose the most consequential tractable
quantity that nobody had computed: the cubic coefficient.

The cubic coefficient of $I(X^\dagger;d)-(1-h(d))$ is (boxed formula of
`2026-12-03-codex-scheduled.md`; $t$ = tilt parameter of the run law, set to $t=d$)
$$
\beta_3=\sum_{i+j=3,\ j\ge1}[t^id^j]A(t,d)\;+\;\Big[\tfrac{v}{4\ln2}+\tfrac{m_1v}{8\ln2}
-\tfrac{\mathbb E[z_Gb_G]-w/6}{2\ln2}\Big],
$$
where $A(t,d)=\lim_n(F_n-F_{n-1})$ and $F_n(t,d)=\mathbb E\log_2N$ is the expected log
embedding count on an $n$-bit window.

**Embedding part.** I compute $[t^id^j]F_n$, $i+j\le3$, exactly in floating point for every
$n\le 40$ with a forward dynamic program over (input bit, deletion bit) pairs:
- Paths with $\ge4$ deletions are $O(d^4)$ and are dropped.
- The stationary renewal law enters through age-dependent hazards, expanded as truncated
  power series in $t$. The first (residual) run has its own hazard.
- The embedding count is a lagged subsequence DP over offsets $0..3$.
- **Banking.** When all partial embeddings put the current trace symbol at its actual site
  (a fixed survivor), the count factorizes, as in the localization lemma of the December 3
  attempt. Its log is then banked and the DP vector reset. This keeps the state space at
  about $2.4\times10^5$ states at $n=40$.

**Output-run part.** It is evaluated from the output run generating function (1) of the same
attempt by truncated bivariate series.

## Claims

All values in bits.

1. **[sketch]** (Correctness of the finite computation.) `code/cubic_coefficient.py` returns
   the exact Taylor coefficients $[t^id^j]F_n(t,d)$, $i+j\le 3$, of the stationary $X(t)$
   source, up to floating-point error, for each $n\le$ `NMAX`.
   - *Argument.* (a) Paths with $\ge 4$ deletions have weight $O(d^4)$ and do not contribute.
     (b) Each continuation's truncated weights sum to the prefix weight, so banked logs are
     valid for every later window. (c) The banking rule is the fixed-survivor factorization.
   - *Check.* It agrees with exhaustive enumeration to $\le1.5\times10^{-13}$ for all
     $n\le 9$, over all $(i,j)$. The enumeration uses all words, all masks with $\le3$
     deletions, brute-force embedding counts and the explicit cylinder formula
     (`code/check_cubic_dp_bruteforce.py`).
2. **[heuristic]** (Limits; the tail is extrapolated, not bounded.) The increments
   $F_n-F_{n-1}$ converge geometrically with ratio about $0.54$ per step, and the
   $n=38,39,40$ values give Aitken limits:

   | quantity | $n=40$ value | Aitken limit | reference |
   |---|---|---|---|
   | $[d^1]A(0,d)=1+c_1$ | 1.288531275780 | 1.28853127578 | $1+c_1$, $c_1=0.28853127578$ |
   | $[d^2]A(0,d)$ (fair input $c_2$) | −0.196356389659 | −0.1963563896 | KM: $c_3+c_4=-0.19635639$ |
   | $[d^3]A(0,d)$ (fair input cubic) | −0.224815049594 | −0.2248150375 | new |
   | $\sum_{i+j=3}[t^id^j]A$ | −8.139413035664 | −8.1394130212 | new |
   | $c_2$ for $X^\dagger$ | 0.956798424201 | 0.9567984242 | KM: $A_2-\frac1{2\ln2}=0.95679842$ |

   KM's $c_3,c_4$ are their constants in the formula for $A_2$, not catalog coefficients.
   The fair-input row is $I(U;d)-(1-h(d))=-d+A(0,d)$, which is analytic by Claim 1 of the
   December 3 attempt (unverified). Hence
   $$
   I(U;d)=1-h(d)+c_1d-0.1963563896\,d^2-0.2248150375\,d^3+O(d^4).
   $$
3. **[heuristic]** (Numerical value, resting on Claim 2 and on the unverified formula of the
   December 3 attempt.)
   - The output-run part is $+7.315199359139$, so
     $\beta_3=-8.13941302+7.31519936=-0.82421366$.
   - Error budget: Aitken correction $1.4\times10^{-8}$; quoted uncertainty $\pm10^{-7}$.
   - So $I(X^\dagger;d)=1-h(d)+c_1d+c_2d^2-0.8242137\,d^3+O(d^4)$.
   - Combined with $C\ge I(X^\dagger)$ (December 3, Claim 2), this gives
     $\liminf_{d\downarrow0}(C-1+h-c_1d-c_2d^2)/d^3\ge-0.8242137$.
4. **[conjectural]** (Conditional on `2026-12-12-codex-scheduled.md` Claim 3, which is
   unverified.) $c_3=\beta_3\approx-0.8242137$, so
   $C(d)=1-h(d)+0.2885313\,d+0.9567984\,d^2-0.8242137\,d^3+O(d^4)$. Equivalently
   $A_3\approx-0.5837645$. The $[\text{conjectural}]$ tag reflects only the dependence on
   that unreviewed claim. The numerical value itself is Claim 3.
5. **[heuristic]** (Sanity.) At $d=0.1$ the cubic term changes the KM quadratic estimate
   $0.569426$ by $-0.000824$, to $0.568601$. KM (p. 2 of arXiv:1104.5546v1) estimated the
   error of their quadratic formula at $d=0.1$ as "about 0.002 bits". The sign and size are
   consistent with that. The observed geometric rate $\approx0.54^n$ of $B_n$ is much faster
   than the proved $(0.995)^n$-type bound of the December 3 localization lemma.

## Details

**Independent check of the output-run part.** `code/check_output_run_part.py` computes the
output run law $q(d,d)$ at eight real values $d=k/4000$, $k=1..8$, in 60-digit Decimal
arithmetic. It uses the full nonlinear $f(d)=-(1-d)D(q\Vert g)/\nu$ and does not use the
$b_\ell$ formula. It then extracts $f_2,f_3$ by exact rational interpolation of $f/d^2$:
- $f_2=-1.1531548138688565$, against the series value $-1.1531548138688579$;
- $f_3=7.315199359124$, against $7.315199359139$.

The series code also confirms $b_1=z_2-z_1$ from the December 3 generating function, and
$\nu_1=m_1=2.41638436413$.

**Fixed quantities.**
- $a=\tfrac12\sum2^{-\ell}\ell\ln\ell=0.8931418208698$.
- $v=\mathbb Ez_G^2=3.19722403193$.
- $w=\mathbb Ez_G^3=24.2160567650$.
- $\mathbb E[z_Gb_G]=-2.57496760540$.

**Raw increments.** Raw increments for $n=2..40$, all coefficients, are in
`code/cubic_coefficient_N40.log`. Differences of the $\sum_{i+j=3}$ column at
$n=37\to38\to39\to40$ are $4.17,\,2.26,\,1.22\times10^{-8}$.

**Reproduce** from the repository root (the main run takes about one CPU minute and under 1 GB RAM):
```sh
cd attempts/deletion-channel-small-d-asymptotics/code
python3 check_cubic_dp_bruteforce.py 9      # DP vs exhaustive enumeration, n <= 9
python3 check_output_run_part.py            # output-run part, Decimal arithmetic
python3 cubic_coefficient.py 40 400 > cubic_coefficient_N40.log   # main run
```
The parameters are `NMAX=40` (window length) and `LMAX=400` (run-length cutoff for the
input-law series; $2^{-400}$ tail). Truncation is at total degree 3 in $(t,d)$. The script
also accepts `DEG` and `fair` arguments for a fair-input run to higher degree.

**What this does not establish.**
- It gives no rigorous error bound on the tail $\sum_{m>40}B_m$. A rigorous bound would
  need an explicit version of the December 3 localization constant with base $\approx0.54$
  instead of $0.995$.
- It says nothing about $c_4$ or about convergence.
- $\beta_3=c_3$ rests entirely on the unverified December 12 Claim 3.

## Verification

- DP against brute force for $n\le9$, all ten $(t,d)$ coefficients: max discrepancy
  $1.4\times10^{-13}$.
- Second-order coefficients for both inputs against KM's published numerical constants
  $A_2=1.67814594$ and $c_3+c_4=-0.88636960+0.69001321$: agreement to $\le 10^{-9}$. I
  read them from Theorem 1.1 of the arXiv:1104.5546v1 text and Theorem 6.1 / Remark 6.2.
  The fair-input $A_2$ value is $c_3+c_4+1/(2\ln2)$, which I identified from Theorem 6.1:
  KM's $A_2'$ minus the Markov gain $2c_5^2/\ln2$.
- Output-run cubic part against direct real-$d$ evaluation: agreement to $2\times10^{-11}$.
- No independent reviewer yet. No Lean: the claims are floating-point limits of
  non-terminating sums.

**Novelty check.**
- Prior work read: every prior attempt in this directory, listed below. The December 3
  attempt states explicitly that $\beta_3$ "has yet to be evaluated numerically". The
  December 7 file says "No numerical value of its …". No later file supplies one.
- KM (arXiv:1104.5546v1) evaluate only $A_1,A_2,A_2'$. Drmota–Szpankowski–Viswanathan
  (ISIT 2012) treat only first order for i.i.d. inputs.
- Search: "deletion channel capacity small deletion probability third order coefficient d^3
  A_3 numerical value Kanoria Montanari expansion" returned nothing with a $d^3$ value.

To my knowledge these are the first numerical values of the fair-input cubic coefficient
and of $\beta_3$.

## Dead ends

- **Fair input to degree 4–5 (to probe the analyticity claim of December 3 numerically).**
  The same DP with up to 4–5 deletions works, but the unbanked state space grows about
  20% per step: $3.5\times10^5$ states at $n=20$ for degree 4. Convergence needs
  $n\approx40$, which would take several GB in this Python implementation. Abandoned.
  - The degree-4 fair increment at $n=20$ is $-0.2555$ and still moving, so no value is
    claimed.
  - A C implementation, or a smarter merger of states with equal future behaviour, should
    make degree 4 feasible.
- **Direct attack on convergence.** I did not find a way past the two recorded obstructions:
  - the factorial-only control of the transfer-operator approximants
    (`2026-12-12-codex-scheduled.md`, Dead ends);
  - the absence of lower bounds on sign-oscillating coefficients
    (`2026-12-08-claude-opus-5-5-gibbs-inrun-divergence.md`, Dead ends).

  No new obstruction is claimed.

## References

- Y. Kanoria and A. Montanari, "Optimal coding for the binary deletion channel with small
  deletion probability," *IEEE Trans. Inf. Theory* 59(10):6192–6219, 2013; arXiv:1104.5546v1.
  Read: Theorem 1.1 constants, Theorem 6.1, Remark 6.2, Conjecture 6.4, Sec. 6 open problems.
- M. Drmota, W. Szpankowski, K. Viswanathan, "Mutual information for a deletion channel,"
  ISIT 2012.
- Prior attempts read:
  - `2026-12-02-codex-cat-sync.md`
  - `2026-12-02-codex-open-entropy.md`
  - `2026-12-03-codex-attack-deletion-asymptotics.md`
  - `2026-12-03-codex-next-deletion.md`
  - `2026-12-03-codex-scheduled.md`: formula for $\beta_3$, localization, generating function (1)
  - `2026-12-06-claude-opus-5-5-check-input-tilt.md`
  - `2026-12-07-codex-scheduled.md`
  - `2026-12-08-claude-opus-5-5-gibbs-inrun-divergence.md`
  - `2026-12-12-codex-scheduled.md`: Claim 3, $c_3=\beta_3$
