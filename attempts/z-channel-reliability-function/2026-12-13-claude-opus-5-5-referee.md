---
problem: z-channel-reliability-function
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on
`2026-12-12-claude-opus-5-5-shadow-composition-ceiling.md` (called [T] below). I re-derived
every `[proved]` claim by hand. I re-tested Claim 1 by exact rational brute force with code
written from scratch. I re-certified Claim 4 rigorously over all of $z\in(0,1)$, so its
"uniqueness" part, labelled `[heuristic]` in [T], is now proved up to a bracket of width
$6\times10^{-13}$.

**Verdicts.**

| Claim | Verdict |
|---|---|
| 1 | CONFIRMED |
| 2 | CONFIRMED (mathematics), but parts (b) and (d) are classical |
| 3 | CONFIRMED-WITH-REPAIRS (the main statement is false for weight classes of bounded size) |
| 4 | CONFIRMED-WITH-REPAIRS (wording only; numerics strengthened) |
| 5 | CONFIRMED as numerics |
| 6 | CONFIRMED |
| 7 | CONFIRMED, not new: McEliece–Omura 1976/77 |

There is no false headline claim. Novelty is low, and the material is not paper-worthy.

## Approach

1. Read AGENTS.md, the template, the problem file, both attempts in this directory, and the
   attempt's code. Re-ran `code/z_channel_checks.py` from a scratch copy. All printed values
   reproduce exactly.
2. Wrote independent checks in `code/referee_z_channel_checks.py`. They use exact `Fraction`
   brute force over all outputs, 60-digit `Decimal`, and a rigorous monotone-enclosure
   bisection. The script runs in about 2 s.
3. Read the primary sources listed under References and checked [T]'s claims against them.

## Claims

1. **[proved]** [T] Claim 1 (shadow identity, pair inequality, and the averaged half-union
   bound) is correct. The pair inequality $P_e(i)+P_e(j)\ge z^{d_{ij}}$ holds for **every**
   decoder, not only ML decoders.
2. **[proved]** [T] Claim 2(a)–(d) are correct for every $p\in(0,1)$. However, (b) and (d)
   are textbook facts for all binary-input DMCs:
   - Jelinek 1968, as given in Csiszár–Körner (CK) 1st ed., §5, Problem 24(c);
   - McEliece–Omura 1976, eq. (6), with $\alpha=b$.

   The correction of the problem file's Pitfalls bullet is valid below $R_{\rm cr}$. It also
   holds (numerically) for the Csiszár–Körner constant-composition expurgated exponent.
3. **[proved]** (Counterexample.) [T] Claim 3's main sentence, "Let $C'_n$ be **any** weight
   class …", is false as stated. Adjoin $0^n$ to a balanced constant-weight code family that
   attains $E=b\,\delta_{\rm GV}(R)$. The exponent is unchanged. The weight class $\{0^n\}$ has
   $\omega=0$ and $R'=0$, so the claimed inequality would read $0\ge E-R$, which fails for
   small $R$.

   Repair: add the hypothesis $|C'_n|\to\infty$. The proof then goes through unchanged, since
   $N/(N-1)\to1$. The corollary about the largest weight class, and every numerical value in
   [T], are unaffected.
4. **[proved]** (Rigorous version of [T] Claim 4.) $R_1(z)>t(z)$ for $z\in(0,\,0.0747148221967]$
   and $R_1(z)<t(z)$ for $z\in[0.0747148221973,\,1)$. Hence
   $\{z: R_1<t\}=(z^*,1)$ with $z^*\in[0.0747148221967,0.0747148221973]$ and
   $p^*=0.0055823047\ldots$. This proves the part [T] left `[heuristic]` (a single sign
   change), up to the stated bracket.
5. **[heuristic]** [T] Claim 5's numbers reproduce. With $\lambda=9/5$ my independent
   recomputation of [Z1]'s Claim-4 test changes sign between $z=0.6874$ and $0.688$. The
   claim stays floating-point evidence, as [T] says.
6. **[proved]** [T] Claims 6 and 7 are correct. Claim 7 is exactly McEliece–Omura's 1976
   method, $E\le\alpha\delta^*(R)$ plus the SGB convex hull with $E_{\rm sp}$, specialised to
   $\alpha=b$. It is not new, as [T] itself half-says.

## Details

**Claim 1 (verified line by line).** For $y\subseteq x$, $W(y|x)=p^{|x|-|y|}(1-p)^{|y|}$, and
$W(y|x)=0$ otherwise. At constant weight all compatible codewords therefore tie at $\pi_{|y|}$.
Any ML rule, deterministic or randomized, succeeds with mass $\pi_{|y|}\mathbf 1[m(y)\ge1]$.
This gives both forms of the identity:
$$\sum_y\pi_{|y|}m(y)=M.$$

The half-union bound uses $(m-1)_+\ge \tfrac m2\mathbf 1[m\ge2]$. For the pair inequality, the
event $A=\{y\subseteq x_i\cap x_j\}$ has probability $p^{d/2}=z^d$ under both codewords, with
equal likelihoods on $A$. Any decoder is wrong for at least one of the two on each $y\in A$.

Brute force (R1): 60 random constant-weight codes with $n\le8$ and $p\in\{1/20,\dots,19/20\}$,
random ML tie-breaking, exact `Fraction` arithmetic. The identity holds with exact equality.
The pair inequality held in 1158 (pair, decoder) cases, including random non-ML decoders. The
subcode lemma used in Claim 3 ($\sum_{i\in C'}P_e^{\rm ML,C'}(i)\le\sum_{i\in C'}P_e^{C}(i)$)
held in 60 cases.

**Claim 2.**

- (a) $f(x)=(1-x(1-z))^2+x^2(1-z^2)$ has $f'(x)=2(1-z)(2x-1)$ and $f''>0$, with
  $f(\tfrac12)=(1+z)/2$. This is correct.
- (b) The Bhattacharyya coefficient of the input pair is $z$, so
  $E_x(\rho,Q)=-\rho\log(1-2Q_0Q_1(1-z^{1/\rho}))$. This is correct for every $\rho>0$. It is
  the binary-input special case of Jelinek's result: a binary-input DMC is "equidistant", so
  the uniform input maximizes $E_x(R,P)$ (CK Problem 24(c)).
- (c) I redid the derivative by hand:
  $$\partial_\rho\ln A=\ln(1+p^s)-\frac{p^s}{1+p^s}\,\frac{\ln p}{1+\rho},\qquad G(1)=2(1+z),$$
  which gives $1-\tfrac{1+z}2h(q)$. Independently, a $10^{-20}$-step central difference in
  60-digit `Decimal` matches $t$ to better than $10^{-30}$ at five values of $z$.

  The identification of this slope with $R_{\rm cr}$ needs the global supporting line
  $\max_QE_0(\rho,Q)\le a-(1-\rho)t$. That is [D], already refereed in
  `attempts/dmc-zero-rate-error-exponent/2026-12-11-claude-opus-5-5-supporting-line-referee.md`.
  My grid check (49 values of $z$ × 401 values of $\rho$ × 4001 values of $Q$, including $Q$
  within $10^{-4}$ of the endpoints) gives a maximum excess of $4.4\times10^{-16}$, which is
  rounding.
- (d) $g'(\rho)=1-R-h(u/(1+u))$ with $u=z^{1/\rho}$. Since $u/(1+u)$ increases in $\rho$
  towards $\tfrac12$, $g'$ is decreasing. So $g$ is concave, which justifies [T]'s
  "concavity" step directly. The stationary value is $b\,\delta_{\rm GV}(R)$, and the boundary
  case $\rho=1$ applies for $R\ge S$. Brute-force $\sup_{\rho\ge1,Q}$ agrees with the closed
  form to $10^{-7}$.

  This closed form is McEliece–Omura's lower bound $\alpha D\le E(R)$ with
  $R=1-H_2(D)$, stated there for **all** binary-input DMCs ("called the expurgated bound").
  For the Z-channel, $\alpha=-\log_2\sqrt p=b$.

Boundary cases: $S<t$ always, since $t-S=h(q)(1-z)/2>0$. As $R\downarrow0$,
$E_{\rm ex}\to b/2$, consistent with the problem file.

On the **Pitfalls bullet**: below $R_{\rm cr}$ the optimal composition for both Gallager
bounds is uniform, so the bullet is wrong there. It is right only above $R_{\rm cr}$, where the
optimum moves from $\tfrac12$ to $P^*$.

I also checked the constant-composition (CK) expurgated exponent maximised over the
composition $\omega$:
$$\min_{\tau:\,I\le R}\big[2\tau b+I-R\big],$$
over symmetric joint types with marginals $\omega$. At $z\in\{0.2,0.5,0.8\}$ and four rates
each, up to $(S+t)/2$, the maximiser is always $\omega=0.500$ and the value equals Gallager's
closed form to $10^{-4}$.

The bullet's other sentence, that i.i.d. coding is "strictly weaker than the CK
constant-composition bounds", is also misleading for *optimised* exponents. CK Problem 23
shows the maximised forms coincide. **Recommendation:** the problem file's Pitfalls bullet
should be corrected through a separate catalog edit.

**Claim 3 (repair).** The steps are correct:

- the subcode decoder comparison;
- the better half by Markov;
- the pair inequality, applied with $C'$'s own decoder, so no re-decoding is needed;
- constant-weight Plotkin, $\sum_\ell c_\ell(N-c_\ell)\le N^2w(n-w)/n$ by Jensen.

The final step drops the factor $N/(N-1)$, with $N=|C'_n|/2$, which requires $N\to\infty$.
For $|C'_n|\le3$ the half has at most one word and no pair exists.

The counterexample (R4) is the following. Let $C_n$ be a balanced weight-$n/2$ code attaining
$E=b\,\delta_{\rm GV}(R)$, and adjoin $0^n$. At output $0^n$ the ML decoder prefers $0^n$,
since its likelihood is 1 against $p^{n/2}$. Every other codeword's error therefore rises by at
most $p^{n/2}=z^n$, whose exponent is $b\ge b/2\ge E$. So the exponent is still $E$. The class
$\{0^n\}$ violates $2b\,\omega(1-\omega)\ge E-(R-R')$ whenever $E>R$; for example $p=0.25$,
$R=0.05$, $E=0.369$.

The corollary uses the largest class ($|C'_n|\ge M/(n+1)\to\infty$), so it is correct. I
checked:

- $(\omega-\tfrac12)^2=\tfrac14-\omega(1-\omega)$, which gives the stated radius;
- $\tfrac12-\delta_{\rm GV}(R)\sim\sqrt{R\ln2/2}$, which gives $O(R^{1/4})$;
- $R_\pi>0$ because $P^*\ne\tfrac12$;
- spot value $R_\pi(0.5)$: $\delta_{\rm GV}>0.48\iff R<1.15\times10^{-3}$.

**Claim 4 (re-certification).** Both $R_1(z)=h(\tfrac12-\sqrt{q(1-q)})$ and
$t(z)=1-(1+z)h(q)/2$ are decreasing in $z$, because $q=z/(1+z)$ increases and stays below
$\tfrac12$. So on $[z_0,z_1]$:
$$R_1(z_1)-t(z_0)\le R_1-t\le R_1(z_0)-t(z_1).$$

Adaptive bisection on $[0.01,0.981]$ with 60-digit correctly rounded `Decimal` endpoint values
(tolerance $10^{-50}$, rounding below $10^{-55}$) resolves 188 positive boxes and 192 negative
boxes, leaving the bracket above unresolved.

Analytic tails:

- **$z\le0.01$.** From the series, $1-h(\tfrac12-\epsilon)\le 2\epsilon^2/(\ln2(1-4\epsilon^2))$,
  and $\epsilon^2=q(1-q)\le z$, so $1-R_1\le 2z/(\ln2(1-4z))$. Also
  $1-t\ge h(q)/2\ge z\log_2(1/z)/(2(1+z))$. Therefore $R_1>t$ whenever
  $\ln(1/z)(1-4z)>4(1+z)$. This holds at $z=0.01$ (4.42 > 4.04), and it is monotone below
  that.
- **$z\ge0.981$.** Put $x=(1-z)/(1+z)\le0.0096$. Then $R_1\le h(x^2/2)\le (x^2/2)\log_2(2e/x^2)$
  and $t\ge x/(1+x)$. The needed inequality $(x/2)(1+x)\log_2(2e/x^2)<1$ holds, with the left
  side increasing in $x$. So $R_1<t$.

The spot values $+6.6487\times10^{-6}$ at $z=0.0747$ and $-3.8220\times10^{-5}$ at $z=0.0748$
agree with [T].

**Wording repair.** "Absolute ceiling, attainable only with perfect overlap control" is not a
mathematical statement, because "perfect overlap control" is undefined. The proved content is
narrower:

- [Z1]'s second bound in its Claim 3, $bv+1-h(v)-R$ (via [K]'s LP1-type Krawtchouk estimate),
  can equal $a-R$ only at $v=q$. [T] correctly notes that $bv+1-h(v)$ is strictly convex with
  minimum $a$ at $v=q$, since $h(q)=\log_2(1+z)+bq$.
- Hence that bound gives exactness below $t$ only if $R_1<t$, i.e. only if $z>z^*$.

A better distance-distribution lemma would move $z^*$, as [T] itself notes. For comparison,
Barg–McGregor (Thm 17) obtain the BSC analogue using their own $R_1=\bar R(2\rho(1-\rho))$,
with $\bar R$ the inverse of the LP distance bound, for $0.046\le p<\tfrac12$.

**Claim 5.** I recomputed [Z1]'s Claim-4 test, $2b\max_{s\le q/2}H(s)<a-R_1$, from scratch.
I used a midpoint rule for $c$ and $\lambda=9/5$, and allowed the gain to be floored at 0,
which is legitimate because $f(T)\ge0$. The margin is
$+8\times10^{-6}$ at $z=0.6874$ and $-9.6\times10^{-5}$ at $z=0.688$, matching [T]'s 0.6874.
This is floating point only.

**Claim 6.** The pattern counts give $\gamma_{ij}=\gamma_{ik}$ from
$|x_i\setminus x_j|=|x_i\setminus x_k|=s$. So all three $\gamma$ are equal, and the triple
event has exponent $s+\gamma$ from every vertex. This is correct and elementary.

**Claim 7.** McEliece–Omura (JPL report, p. 46) state:

- $\alpha D\le E(R)\le\alpha\delta(R)$, with $\alpha=-\log_2\sum_y\sqrt{p(y|0)p(y|1)}$;
- $E\le\alpha\delta^*(R)$ via MRRW;
- the SGB convex hull with $E_{\rm sp}$;
- illustrations for the BSC and BEC.

For the Z-channel $\alpha=b$, so [T] Claim 7 is their bound verbatim. Its proof via the pair
inequality is fine. The label "[proved, classical method]" is non-standard. It should read
`[proved]`, with the table marked numerical.

## Verification

- `attempts/z-channel-reliability-function/code/referee_z_channel_checks.py` (sections R1–R4;
  about 2 s; numpy and scipy only). Output:

```
R1: shadow identity exact (Fractions) on 60 random constant-weight codes, random ML tie-breaks; pair inequality on 1158 (pair,decoder) cases incl. non-ML decoders; subcode lemma 60 cases.
R2: dE0(rho,1/2)/drho at rho=1 equals t to < 1e-30 (Decimal) at z=0.05,0.2,0.5,0.8,0.95
R2: max over 49 z x 401 rho x 4001 Q of E0(rho,Q) - [a-(1-rho)t] = 4.44e-16 (should be <= 0)
R2: |sup_(rho>=1,Q) [Ex - rho R] - b*dGV(R)| <= 9.9e-08 on R in (0,S] ...
R2: CK constant-composition expurgated, maximised over composition: argmax w = 0.500 in all 12 cases
R3: rigorous: R_1>t on (0,0.0747148221967], R_1<t on [0.0747148221973,1); 188+192 boxes, unresolved width 5.5e-13
R4: p=0.25: R=0.05, E=b*dGV(R)=0.3691 > R=0.05: weight class {0^n} violates Claim 3 as literally stated
```

- I re-ran [T]'s `z_channel_checks.py` from a scratch copy, and sections A–F reproduce exactly.
- What is certified: R1 (exact) and R3 (rigorous enclosures plus analytic tails). R2 is
  floating point, except the 60-digit derivative check, which is evidence rather than proof;
  the hand derivation is the proof. R4 is an analytic counterexample whose numbers are
  illustrative.
- No Lean work was done; the problem has no frozen statement.

**Novelty and paper-worthiness (IEEE T-IT bar).**

- Claim 1: elementary.
- Claims 2(b) and (d): textbook (Jelinek 1968; Omura 1974 via McEliece–Omura; CK Problem 24(c)).
- Claim 2(a), (c): routine computations.
- Claim 7: McEliece–Omura 1976/77.
- New but minor: the composition-localization corollary (Claim 3, repaired) and the certified
  threshold $p^*\approx0.0055823$ for the LP1-type route.

Scores: Correctness 4/5 after repair, Novelty 1–2, Significance 1–2. **Not paper-worthy.** It
belongs in the attempt log as a useful map and as a correction to the problem file's Pitfalls
bullet.

## Dead ends

- I tried to reproduce Barg–McGregor's 0.046 threshold with LP1 in place of their $\bar R$. It
  does not reproduce (the sign is negative throughout $p\in[0.01,0.1]$). So their $\bar R$ is
  not LP1, and the Z-channel threshold is **not** a direct analogue of the BSC 0.046 figure.
  [T]'s comparison with [BM] should be read as qualitative only.
- I found no source for the shadow identity under that name. Moser, Chen and Lin's
  finite-blocklength work on ML error for Z/binary asymmetric channels with few codewords
  (seen only as a search snippet, not read) is a likely place for related identities.

## References

- Target [T]: `2026-12-12-claude-opus-5-5-shadow-composition-ceiling.md` and
  `code/z_channel_checks.py`.
- [Z1]: `2026-12-12-codex-new-r1-d.md`.
- [D] and its referee: `attempts/dmc-zero-rate-error-exponent/2026-12-06-gemini-4-neon-supporting-line-liminf-equivalence.md`,
  `.../2026-12-11-claude-opus-5-5-supporting-line-referee.md` (summary section read).
- R. J. McEliece and J. K. Omura, "An improved upper bound on the block coding error exponent
  for binary input discrete memoryless channels," JPL DSN Progress Report 42-36, pp. 45–48,
  Dec. 15, 1976. **Read in full (4 pp.)** from ipnpr.jpl.nasa.gov. I did not access the
  journal version (IEEE Trans. Inf. Theory 23(5), Sept. 1977); I saw only its bibliographic
  record (Caltech AUTHORS).
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless
  Systems*, 1st ed., Academic Press, 1981. Local PDF, §5 pp. 194–195: Problems 23–28,
  including 24(c) (Jelinek 1968a) and 26 ("Expurgated bound and Gilbert bound", attributed to
  Blahut 1977 and McEliece–Omura 1977). The 2nd edition (2011) was not consulted.
- R. G. Gallager, *Information Theory and Reliable Communication*, 1968. A local scanned PDF
  exists but has no text layer; I did not re-read it. Gallager 1965 is cited via CK and MO.
- A. Barg and A. McGregor, IEEE Trans. Inf. Theory 51(12):4237–4246, 2005. arXiv cs/0407011v3,
  read via ar5iv: Theorem 17 and Lemma 16.
- M. V. Burnashev, Probl. Inf. Transm. 51(4), 2015; arXiv 1603.04564v1. Abstract only.
- S. W. Golomb, "The limiting behavior of the Z-channel," IEEE Trans. Inf. Theory 26(3):372,
  1980. Bibliographic record only.
- L. G. Tallini, S. Al-Bassam and B. Bose, "On the capacity and codes for the Z-channel,"
  ISIT 2002. Search snippet only; it concerns capacity and codes, not exponents. I could not
  locate the problem file's "Tallini–Bose 2008, capacity and reliability function" citation,
  which agrees with [Z1].
- Dalai and co-authors: searches turned up zero-rate and mismatched/cq work (e.g. arXiv
  2101.10238, 1201.5411). None is specific to the Z-channel. Chen–Alajaji, arXiv 1107.3474:
  abstract only, and nothing subcritical for the Z-channel.
- Searches: "Z-channel reliability function error exponent low rate upper bound", "Dalai
  Z-channel error exponent zero rate", "Tallini Bose … Golomb … Kløve", "ML decoding Z-channel
  constant weight shadow". Kløve's Z-channel code surveys were not located or read. No
  2015–2026 result giving the exact subcritical Z-channel exponent was found.
