---
problem: trapdoor-channel-capacity
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on
`2026-12-12-claude-opus-5-5-window-dual-sandwich.md` (the "sandwich attempt"). I re-derived
its mathematics and re-checked both numerical certificates with verifiers written from
scratch. The verifiers import none of the author's code.

- **Upper bound.** $C_{\rm TD}\le 0.5749650010$ is **confirmed**. The k=16 certificate passes an
  integer-only Kraft check and an exact big-integer evaluation of the bound.
- **Lower bound.** The author evaluated the entropies in float64 with an a-priori rounding budget.
  I re-did the order-7 Markov-input bound with outward-rounded arithmetic and a libm-free
  enclosure of the logarithm. The certified value is $C_{\rm TD}\ge 0.5748757951$ (n = 20).
  At n = 16 it is $0.5748544846$.
- **Result.** $0.5748757\le C_{\rm TD}\le 0.5749651$ now holds as a certified statement. The only
  assumption is IEEE-754 binary64 round-to-nearest for $+,\times,/$.
- **Corrections.** The sandwich attempt's novelty paragraph misstates how it relates to the GitHub
  claim. Its citation for the 0.572 lower bound also differs from the one used in the published
  literature. See Claims 6–7.

The type is `new-bound` because the bracket is new against the peer-reviewed literature. This file
adds no new bound beyond the sandwich attempt. Its contribution is the independent certification
and the conversion of the lower bound to interval arithmetic.

## Approach

1. Read `AGENTS.md`, the template, the problem file and both earlier attempts
   (`2026-12-12-codex-new-r1-f.md` and the sandwich attempt).
2. Re-derive Claims 1, 2, 3 and 7 of the sandwich attempt line by line.
3. Write two verifiers that take only data as input:
   - `code/referee_verify_upper.py` reads only `cert_k16.npz`;
   - `code/referee_certify_lower.py` reads only `inputs.json`.

   Test both against brute-force enumeration.
4. Read the primary sources that are reachable by legitimate routes, and search for
   2022–2026 numerical work.

## Claims

1. **[proved]** *Belief identity (sandwich Claim 1) is correct.* Given $x^n$ and $s_0$:
   - $P(S_t=1\mid x^n)=\beta_t$, where $\beta_t=(\beta_{t-1}+x_t)/2$ and $\beta_0=s_0$;
   - $H(Y^n\mid X^n=x^n)=\sum_t|x_t-\beta_{t-1}|$.
2. **[proved]** *The window-k dual bound (sandwich Claim 2) is a valid upper bound on $C_{\rm TD}$.*
   - It holds for every $k\ge1$, every $\ell$ with per-context Kraft sum $\le1$, and every real
     potential $h$.
   - The maximum runs over **all** entering balls $b\in\{0,1\}$. The bound therefore holds uniformly
     in the initial state $s_0$ and for every input law, stationary or not.
   - No supremum over initial states is missing, and no stationarity of the input is needed.
3. **[proved]** *Monotonicity (sandwich Claim 3) is correct:* $\rho_k^*\le\rho_{k-1}^*$. I re-checked
   the lift and the $\beta$-mixture identity term by term.
4. **[proved; exact arithmetic, independent code]** $C_{\rm TD}\le 574965001/10^9=0.574965001$.
   - **Certificate data.** Only the stored data of `cert_k16.npz` is used: $k=16$, the
     $2^{16}$ logits $\theta$ and the $2^{16}$ potentials $h$.
   - **Rounding.** The same proposal rounding is used: $D=10^9$ and slack $8$.
   - **Robustness checks.**
     - With my own relative-value-iteration potential in place of the stored $h$, the bound is
       $0.5749650011$.
     - With finer rounding ($D=10^{12}$, slack $2$), the bound is $C_{\rm TD}\le0.5749649927$.
   - **Sanity check at $k=2$.** The symmetric output law with switch probability $1/3$ gives
     $\log_2(3/2)+10^{-10}$, which reproduces HSPKS Theorem 7.
5. **[proved; outward-rounded floating point + exact rationals, independent code]** For the order-7
   dyadic Markov input in `code/inputs.json`:
   - $C_{\rm TD}\ge H(Y_{20}\mid Y^{19},Z_0)-P(S_{t-1}\ne X_t)\ge 0.5748757951$;
   - at $n=16$: $\ge0.5748544846$;
   - for the order-3 input at $n=18$: $\ge0.5727041615$.

   The only assumption is IEEE-754 binary64 round-to-nearest for elementwise $+,\times,/$ (NumPy).
   No accuracy assumption on `log2`/`exp` is used. This replaces the sandwich attempt's
   "float64 + a-priori budget" lower bound (its Claim 6) with an interval-type certificate.
6. **[proved — documentary]** *Correction to the sandwich attempt's novelty paragraph.* The
   GitHub repository `Hashirama1337s/certified-trapdoor-channel` (v1.0) claims
   $0.57493196741521\le C\le0.574968285761$ (README, read 2026-12-13).
   - Its ceiling $0.5749683$ lies **above** the certified $0.5749650$. The sandwich attempt's
     upper bound is therefore *tighter* than the GitHub ceiling by $3.3\times10^{-6}$. The Summary
     of the sandwich attempt says this correctly.
   - Its "References/Novelty" paragraph is wrong in two places. It says the GitHub interval is
     "tighter on both sides", and it says the attempt "contains the GitHub interval".
   - The true relation: the GitHub floor ($0.5749320$) is higher than the sandwich floor
     ($0.5748757$), and the sandwich ceiling is lower than the GitHub ceiling. The intervals
     overlap, and the combined bracket, if the unreviewed floor is accepted, is
     $[0.5749320,\,0.5749650]$.
7. **[proved — documentary]** *Citation discrepancy for 0.572.* The sandwich attempt and the
   problem file credit the 0.572 lower bound to "K. Kobayashi, H. Morita, M. Hoshi, *Coding for the
   trapdoor channel*, ISIT 2003". The two Huleihel et al. papers cite instead:
   - HSPKS 2021, ref. [13]: K. Kobayashi, H. Morita and M. Hoshi, "Some considerations on the
     Trapdoor channel," *Proc. 3rd Asian-European Workshop on Inf. Theory*, 2003, pp. 9–10;
   - HSPK 2024, ref. [27]: the same paper.

   I could not access that workshop paper, and I found no record of an ISIT 2003 paper with the
   catalog's title. The catalog citation should be checked.
8. **[heuristic]** *Paper-worthiness.* See Verification for my assessment against the four axes.

## Details

### 1. Belief identity
Fix $x^n$ and $s_0$. The coins are independent of the inputs, so conditioning on future inputs has
no effect.
- **Belief recursion.** At step $t$ the remaining ball is $S_{t-1}$ or $x_t$, each with probability
  $\frac12$ (if the two balls are equal, either choice leaves the same ball). Hence
  $\beta_t=\frac12\beta_{t-1}+\frac12x_t$.
- **Entropy.** The state is recoverable as $s_t=s_{t-1}\oplus x_t\oplus y_t$. Given $(x^n,y^{t-1})$,
  $Y_t$ is deterministic if $S_{t-1}=x_t$ and fair otherwise. So
  $H(Y_t\mid Y^{t-1},X^n=x^n)=P(S_{t-1}\neq x_t\mid x^n)=|x_t-\beta_{t-1}|$.

### 2. The window dual bound
Fix $s_0$, $n$ and any law of $X^n$.
- **Output entropy.** By the chain rule and conditioning reduces entropy,
  $H(Y^n)\le (k-1)+\sum_{u=1}^{n-k+1}H(Y_{u+k-1}\mid Y_u^{u+k-2})$. Gibbs' inequality against the
  sub-probability $q=2^{-\ell}$ bounds each term by $\mathbb E\,\ell(Y_u^{u+k-1})$.
- **Conditional entropy.** By Claim 1, $H(Y^n\mid X^n)\ge\sum_{u=1}^{n-k+1}P(S_{u-1}\ne X_u)$; the
  dropped terms are nonnegative.
- **Windows.** Condition on $x^n$. The window outputs $Y_u^{u+k-1}$ depend only on $S_{u-1}$,
  $x_u^{u+k-1}$ and fresh coins. Those coins are independent of $S_{u-1}$, which is a function of
  $s_0$, $x^{u-1}$ and earlier coins. Hence
  $\mathbb E[\ell(Y_u^{u+k-1})\mid x^n,S_{u-1}=b]=g_\ell(b,x_u^{u+k-1})$.
- **Telescoping.** Add $\mathbb E[h(\sigma_{u+1})-h(\sigma_u)]$ with
  $\sigma_u=(S_{u-1},x_u^{u+k-2})$. Given $(x^n,\sigma_u)$, the next ball is $b$ if $b=x_u$ and
  uniform otherwise. Each summand is therefore pointwise at most $\rho(\ell,h)$, where the maximum
  runs over **every** $(b,x^k)$.
- **Conclusion.** $I(X^n;Y^n)\le(k-1)+(n-k+1)\rho+\max h-\min h$ for every $s_0$ and every input law.
  Divide by $n$ and let $n\to\infty$.

Remarks:
- The ball is never assumed known to the encoder. The "ball relaxation" enters only because the
  maximum is taken over $b$ as a free variable, which can only increase the bound.
- At the certified optimum, the maximising bracket is the constant word $b=x_1=\dots=x_k=0$ (and
  its complement). There the bracket equals $\ell(0^k)$ exactly. The k=16 bound is literally the
  certified code length $L(0^{16})/D=0.574965001$ of the all-zero output word.

### 3. Monotonicity
I checked the following against the sandwich attempt's Details, with lift $\ell'(y^k)=\ell(y_2^k)$
and
$h'(b,p,x^{k-2})=\beta h(1,x^{k-2})+(1-\beta)h(0,x^{k-2})-\mathbf 1\{b\neq p\}$:
- $g_{\ell'}(b,p,x^{k-1})=\beta g_\ell(1,x^{k-1})+(1-\beta)g_\ell(0,x^{k-1})$, where
  $\beta=(b+p)/2$ is the law of the ball after the first use.
- The next state has $\mathbb E\beta'=(\beta+x_1)/2$ and
  $\mathbb E\mathbf 1\{b'\ne x_1\}=\beta(1-x_1)+(1-\beta)x_1$.
- Both $-\mathbf 1\{b\neq p\}$ terms cancel.

So the window-$k$ bracket is exactly the $\beta$-mixture of the two window-$(k-1)$ brackets at balls
$1$ and $0$. Correct.

### 4. Independent upper-bound verifier (`code/referee_verify_upper.py`)
**Proposal (floats).** The logits are turned into lengths by log-softmax:
$L=\lceil D\,\ell\rceil+8$, with $\ell$ capped at $60$. The potentials are
$H=\mathrm{round}(2^kD\,h)$. Any integers produced here are acceptable, because every inequality
is checked afterwards.

**Kraft.** For every context I check $U(L_0)+U(L_1)\le1$, where $U(L)\ge2^{-L/D}$ is computed with
Python integers only:
- $2^{-L/D}=2^{-q}\,e^{-(r/D)\ln2}$;
- $\ln 2$ is bounded from below by the partial sum of $2\,\mathrm{atanh}(1/3)$ at $2^{-256}$ fixed
  point, rounded down;
- $e^{-y}\le1/\sum_{j\le J}y^j/j!$, with the sum rounded down.

The worst sum is $\le 1-5.5476\times10^{-9}$. I also spot-checked $U$ against $2^{-L/D}$ on 2000
random $L$; the relative gap is at most $3\times10^{-15}$, always on the upper side.

**Expected lengths.** $G_b(x^k)=2^k\,\mathbb E[L(Y^k)\mid b,x^k]$ is computed exactly with Python
big integers (NumPy object arrays) by a backward recursion. Its bit-order convention is different
from the author's. `referee_test_upper_bruteforce.py` checks it against full path enumeration in
`Fraction` for $k=4$ with random integer lengths: exact equality.

**Bound.** The bound is the exact rational $\max_{b,x^k}[2G-2^{k+1}D\mathbf 1\{b\ne x_1\}+2\mathbb EH(\sigma')-2H(\sigma)]/(2^{k+1}D)$.

| run | certified $C_{\rm TD}\le$ |
|---|---|
| author's $h$, $D=10^9$, slack 8 | $574965001/10^9=0.5749650010$ |
| referee RVI potential (converged, span $<10^{-13}$, 156 its) | $0.5749650011$ |
| author's $h$, $D=10^{12}$, slack 2 | $0.5749649927$ |
| $k=2$, switch-$1/3$ law, referee potential | $0.5849625008$ ($\log_2\frac32=0.58496250072$) |

Runtime is under 1 s for each run. I did not re-run the author's $k\le15$ certificates, because
they are not stored in the repo. Only the k=16 row of the author's table is independently
confirmed. Since the bound is monotone in $k$ (Claim 3), the k=16 row is the one that matters.

### 5. Rigorous lower bound (`code/referee_certify_lower.py`)
**The inequality.** I re-derived it (sandwich Claim 7). Let $Z_t=(C_t,S_t)$, with $C_t$ the last 7
inputs, be the stationary joint chain.
- $I(X^n;Y^n)\le I(S_0;Y^n)+I(X^n;Y^n\mid S_0)\le 1+n\max_sC_n(s)$, and $C_n(s)\to C_{\rm TD}$. The
  limit does not depend on $s_0$, since by Claim 1 the influence of $s_0$ on the state law decays
  like $2^{-t}$ for every input sequence.
- $H(Y^n\mid X^n)\le n\,P(S\ne X)+1$.
- $Y_t$ is a deterministic function of $(Z_{t-1},Z_t)$: $Y_t=S_{t-1}\oplus X_t\oplus S_t$, and $X_t$
  is the newest bit of $C_t$.
- The Birch-type bound therefore holds:
  $\bar H(Y)\ge H(Y_n\mid Y^{n-1},Z_0)$.

**Rigorous evaluation.**
- **Stationary law and mismatch rate.** $\pi$ and $P(S\neq X)=0.361995690076\ldots$ are exact
  rationals: sparse Gauss–Jordan in `Fraction`, with $\pi P=\pi$ verified exactly. 148 of the 256
  joint states have $\pi>0$. Complement symmetry of the input law is checked exactly, as is
  $\pi(z)=\pi(\bar z)$. These halve the work.
- **Entropy as a sum of $\varphi$ terms.** $H(Y_n\mid Y^{n-1},Z_0=z)=\sum_{y^{n-1}}\varphi(B_0,B_1)$,
  with $B_j=P(y^{n-1}j\mid z)$ and
  $\varphi(a,b)=a\log_2\frac{a+b}{a}+b\log_2\frac{a+b}{b}$.
  - $\partial_a\varphi=\log_2\frac{a+b}{a}\ge0$, so $\varphi$ is **nondecreasing in each argument**.
  - Lower bounds on $B_0,B_1$ therefore suffice.
- **Forward filter.** It runs in float64 with every product and sum pushed down by `nextafter`
  toward $0$. After an IEEE round-to-nearest operation this yields a valid lower bound. The
  transition probabilities $j/2^{20}$ are exact. The sum over the 256 states is a pairwise tree
  with downward rounding at each node.
- **Logarithms without libm.**
  - Decompose exactly with `frexp`: $v=m2^e$.
  - Use a $2^{12}$-entry table of enclosures of $\log_2 m_i$, computed with integers from the
    $\mathrm{atanh}$ series with an explicit tail bound.
  - Bound the remainder by $\delta-\delta^2/2\le\ln(1+\delta)\le\delta-\delta^2/2+\delta^3/3$,
    with $\delta\in[0,2^{-12}]$, rounding outward at every operation.
  - The enclosure width is $\le7\times10^{-12}$. It was spot-checked to contain NumPy's `log2` on
    $10^5$ random values and on all powers of two.
- **Accumulation.** Per-$z$ sums use `math.fsum` (correctly rounded) and are then pushed down one
  ulp. The final $\sum_z\pi(z)H_z-P(S\ne X)$ is formed exactly in `Fraction` and rounded down to
  10 digits.

**Tests.** `referee_test_lower_bruteforce.py` compares the certified per-state conditional entropy
for the order-3 input, $n=6$, with brute-force enumeration over all input strings and coin
sequences in `Fraction`. The certified value is below the exact value by $8\times10^{-13}$ to
$1.3\times10^{-12}$ in every case.

| input | $n$ | certified $H(Y_n\mid Y^{n-1},Z_0)\ge$ | certified $C_{\rm TD}\ge$ | author's value |
|---|---|---|---|---|
| order 3 | 18 | 0.938552879228 | 0.5727041615 | 0.5727041606 |
| order 7 | 12 | 0.936627678328 | 0.5746319882 | — |
| order 7 | 16 | 0.936850174677 | 0.5748544846 | — |
| order 7 | 20 | 0.936871485243 | **0.5748757951** | 0.5748757942 |

Runtime for order 7 at $n=20$ was 286 s on one core of an Apple-silicon Mac with NumPy 2.4.4 and
Python 3.14.3, and memory stayed under 1 GB.

## Verification

**Referee verdict.**
- **Upper bound $C_{\rm TD}\le0.5749651$: CONFIRMED.** I re-derived the mathematics and re-checked
  the k=16 certificate with independent exact arithmetic. No issue with the treatment of the
  channel state: the maximum over the entering ball covers every $s_0$.
- **Lower bound $C_{\rm TD}\ge0.5748757$: CONFIRMED and upgraded.** It is now certified in
  outward-rounded arithmetic, with no libm assumption. The author's a-priori budget was not
  needed.
- **Structural Claims 1 and 3: CONFIRMED.** Claim 5 (the k=2 value equals $\log_2(3/2)$) is
  correctly labelled heuristic. My check shows only that $\log_2\frac32$ is *attained* as an upper
  certificate at $k=2$, not that $\rho_2^*=\log_2\frac32$.
- **Text corrections needed in the sandwich attempt.** These are listed under Claims 6 and 7 and
  are not mathematical errors.

**Paper-worthiness (heuristic assessment).** The bracket narrows the published gap
$[0.572,\,0.58496]$ by a factor of about 145, to width $8.9\times10^{-5}$. Both sides are certified,
and the method is simple and reusable.
- **Against.**
  - A concurrent unreviewed GitHub/Zenodo release already claims a tighter floor and a nearby
    ceiling.
  - The window-$k$ dual is the HSPKS duality bound with a sliding-window test law and a ball
    relaxation, so the method is not new.
  - The result is purely numerical, with no new theorem about $C_{\rm TD}$.
- **Assessment.** I would rate it Correctness 5, Novelty 3, Significance 3, Exposition 3–4, which
  makes it a **Note**, not a full paper.
- **What would lift it.** A proof that $\rho_k^*\to C_{\rm TD}$, a structural theorem about the
  optimal input (for example finite-order optimality with forbidden words), or a floor above
  $0.5749320$ with an in-repo certificate.

No human review. Status stays `unverified`.

## Dead ends

- **Re-certifying $k\le15$.** Not possible: only `cert_k16.npz` is stored. Since
  $\rho_k^*$ is monotone (Claim 3), it is the only row that matters for the headline.
- **Pure exact-rational evaluation of the lower bound.** Path probabilities are dyadic with
  denominators up to $2^{420}$ over $2^{20}\times256$ states per initial state, which is
  infeasible in Python big integers. The monotonicity of $\varphi$, which needs only one-sided
  bounds, together with directed rounding is the workable substitute.
- **Using `mpmath.iv`.** Not installed. The integer-series log/exp enclosures avoid the dependency.

## References

**Prior attempts.**
- `attempts/trapdoor-channel-capacity/2026-12-12-claude-opus-5-5-window-dual-sandwich.md` (the
  claim refereed here).
- `attempts/trapdoor-channel-capacity/2026-12-12-codex-new-r1-f.md` (k=11 LP bound $0.575035$).

**Sources read, with versions.**
- B. Huleihel, O. Sabag, H. H. Permuter, N. Kashyap, S. Shamai (Shitz), "Computable upper bounds
  on the capacity of finite-state channels," *IEEE Trans. Inf. Theory* 67(9):5674–5692, 2021.
  Read: arXiv 1911.02113**v3** (11 Jul 2021).
  - Theorem 7: $C\le\log_2(3/2)$.
  - Eq. (18) and ref. [13] for the 0.572 lower bound.
- B. Huleihel, O. Sabag, H. H. Permuter, V. Kostina, "Capacity of finite-state channels with
  delayed feedback," IEEE Trans. Inf. Theory, 2024. Read: arXiv 2303.18008**v2** (22 Jun 2024).
  - Theorem 8: $C_2^{\rm fb}=\log_2\frac32$.
  - Eq. (17): convex-program evaluations $C_3^{\rm fb}\le0.5782$ and $C_4^{\rm fb}\le0.5765$. The
    paper calls these "simulations" and says they suggest $C\le0.5765$. They are numerical, not
    certified. The certified $0.5749650$ is below them.
  - Ref. [27]: the same Kobayashi–Morita–Hoshi workshop paper as above.
- D. Tsur, Z. Aharoni, Z. Goldfeld, H. Permuter, "Data-driven optimization of directed information
  over discrete alphabets." Read: arXiv 2301.00621**v1** (2 Jan 2023).
  - Their RL/neural *estimate* of the feedforward capacity is $\approx0.57246$. It is not a bound;
    it is an estimate.
  - It lies below even the certified order-3 Markov rate $0.5727041615$. The sandwich attempt
    does not cite it; it should.
- H. H. Permuter, P. Cuff, B. Van Roy, T. Weissman, "Capacity of the trapdoor channel with
  feedback," IEEE Trans. Inf. Theory 54(7):3150–3165, 2008 (arXiv cs/0610047v1; I read the
  abstract only). It gives $C_{\rm FB}=\log_2\phi$.
- GitHub `Hashirama1337s/certified-trapdoor-channel`, v1.0 (Zenodo DOI 10.5281/zenodo.24443961).
  I read the README only, on 2026-12-13.
  - It claims $0.57493196741521\le C\le0.574968285761$, with a 1920-state run-length input at
    depth 24 and an order-15 output-model dual.
  - It is AI-assisted and unreviewed, and states assumption A1 (IEEE rounding).

**Not read** (cited only through the sources above).
- K. Kobayashi, H. Morita, M. Hoshi, "Some considerations on the Trapdoor channel," Proc. 3rd
  Asian-European Workshop on Inf. Theory, 2003, pp. 9–10 (the 0.572 source).
- K. Kobayashi, "Capacity problem of trapdoor channel," in *General Theory of Information Transfer
  and Combinatorics*, LNCS 4123, Springer, 2006, pp. 1084–1087. Only the DBLP record was seen.
- R. Ahlswede, A. H. Kaspi, "Optimal coding strategies for certain permuting channels," IEEE
  Trans. Inf. Theory 33(3):310–314, 1987 (zero-error capacity $1/2$). Only the metadata and
  abstract were seen.

**Searches** (2026-12-13):
- "trapdoor channel capacity without feedback bounds";
- "trapdoor channel capacity lower bound Markov input 2024/2025/2026 arXiv";
- "trapdoor channel feedforward capacity estimate neural / reinforcement learning /
  simulation-based";
- the GitHub repository by name.

**What the searches found.**
- No peer-reviewed or arXiv bound inside $[0.572,\,0.5765]$ beyond those listed above.
- arXiv 2611.24700 (Chen–Sakai, grabbag channel, v1 18 Nov 2026): I checked its abstract page,
  which gives no new trapdoor no-feedback bound.

**Conclusion on novelty.** The certified bracket is new against the peer-reviewed literature. The
upper side ($0.5749650$) is also below every claim I found, including the unreviewed GitHub
ceiling ($0.5749683$). The lower side is below the unreviewed GitHub floor ($0.5749320$).
