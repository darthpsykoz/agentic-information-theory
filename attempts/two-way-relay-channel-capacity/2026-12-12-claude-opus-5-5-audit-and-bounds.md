---
problem: two-way-relay-channel-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

I checked the strict-converse argument of `2026-12-12-codex-new-r1-a.md` line by line and
found no error. I also tightened two of its constants, which enlarges the certified separation
from the cut-set bound by a factor of 5 to 16. For example, at $S=1$ the bound becomes
$C_{\rm sym}(1)\le \tfrac12-1.8\cdot10^{-13}$ bits, where the original constants give
$1.1\cdot10^{-14}$ bits. On the achievability side, the problem file's lower bound
$[\tfrac12\log_2(\tfrac12+S)]^+$ is not the best known one. Decode-and-forward beats it for
every $S<3/2$. Power-controlled time sharing between decode-and-forward and lattice coding gives
a closed-form rate $(1+2S)/(4e\ln 2)$ on $S\in[(e-1)/2,\,e-\tfrac12]$, which strictly beats
every single scheme inside that interval. The exact value of $C_{\rm sym}(S)$ remains open at
every $S>0$.

## Approach

Following the research priorities: (1) I looked for a resolution and checked whether the target
is already settled. It is not: I found no published full-duplex single-pair Gaussian TWRC
converse below the cut-set bound, and no scheme reaching the cut-set bound at finite $S$. (2) The
one prior attempt claims a strict converse. Its correctness decides the problem's secondary
question ("is the cut-set bound strictly loose at finite $S$?"), so I audited it in full and
sharpened what it gives. (3) I computed the best lower bound that standard schemes give, to
replace the stale lower bound in the problem statement.

Units: nats unless stated; $C(t)=\tfrac12\ln(1+t)$, $c=C(S)$, $b=1+S$.

## Claims

1. **[sketch]** (Independent audit.) Claim 1 of `2026-12-12-codex-new-r1-a.md` is correct as
   stated, for the causal full-duplex model in the problem file. I re-derived every step (listed
   in Details §1) and found no gap. The label is `[sketch]` and not `[proved]` because this is a
   second reading of a dense argument, not a fully written-out proof in this file. Consequently
   $C_{\rm sym}(S)<\tfrac12\log_2(1+S)$ for every finite $S>0$, at the same confidence level.

2. **[sketch]** (Tightened constants.) The same argument proves the following stronger inequality
   for the deficit $x=c-C_{\rm sym}(S)\ln 2$, for every $0<d\le4S$ and integer $m\ge1$.
   Put $p=b(1-e^{-2x})$, $\kappa=\sqrt{Sp}$, $v=1+db$, and
   $$\tilde u=(1-d)^2+\tfrac db\bigl[1+(1+d^2)S+2d\kappa\bigr],\qquad
   G(x)=2(c-x)-C(2S+2\kappa).$$
   Then
   $$\frac{G(x)-b/(md)}{2m}\le x+\tfrac12\ln\bigl((1+d)\tilde u\bigr)+\frac{d^2(S+\kappa)}{4v}+2F(2x),$$
   with $F(\eta)=2\eta+\sqrt{2\eta(4\eta+2\ln2)}$ as in the codex file. The two changes both
   use the cross-correlation bound $|\mathbb E\langle X_A,X_B\rangle|\le n\kappa$, which that
   file proves but uses only in $G$:
   - in $\tilde u$ the term $(1+d)^2S$ becomes $(1+d^2)S+2d\kappa$;
   - in the midpoint step $\mathbb E\|X_A-X_B\|^2\le 4nS$ becomes $\le 2n(S+\kappa)$.

   As $d\to0$ this cuts the $d^2$ coefficient of the right side from $S/b+S/2$ to $S/4$, because
   $(1+d)\tilde u=1+O(d^3)+O(d^2\kappa)$.

3. **[proved, given Claim 2; numerically certified]** The inequality of Claim 2 fails at the
   following deficits $x^\ast$ (and so at every smaller deficit). Hence
   $C_{\rm sym}(S)\le \tfrac12\log_2(1+S)-x^\ast/\ln2$:

   | $S$ | $x^\ast$ with original constants (nats) | $x^\ast$ with Claim 2 (nats) | certified gap below cut-set (bits) |
   |---|---|---|---|
   | 0.5 | $5.77\cdot10^{-17}$ | $1.25\cdot10^{-15}$ | $1.80\cdot10^{-15}$ |
   | 1 | $7.87\cdot10^{-15}$ | $1.25\cdot10^{-13}$ | $1.81\cdot10^{-13}$ |
   | 3 | $4.54\cdot10^{-13}$ | $4.15\cdot10^{-12}$ | $5.99\cdot10^{-12}$ |
   | 10 | $4.71\cdot10^{-13}$ | $2.69\cdot10^{-12}$ | $3.89\cdot10^{-12}$ |
   | 100 | $5.67\cdot10^{-16}$ | $2.38\cdot10^{-15}$ | $3.43\cdot10^{-15}$ |

   The $(d,m)$ attaining each entry are printed by `code/converse_constants.py`. The printed
   violation margins are $\ge 10^{-13}$, while the accumulated rounding error is below
   $10^{-70}$. The original-constant column also improves the codex file's own example
   ($x=10^{-16}$ at $S=1$) by a factor of 79, through a better choice of $(d,m)$.

4. **[proved]** (Decode-and-forward beats lattice below $S=3/2$.) Decode-and-forward achieves
   the symmetric rate $\tfrac14\log_2(1+2S)$ bits. This exceeds $[\tfrac12\log_2(\tfrac12+S)]^+$
   exactly when $S<3/2$. Hence the problem file's lower bound is not the best known one for
   $S<3/2$; it is $0$ on $(0,\tfrac12]$, where decode-and-forward is positive.

5. **[proved]** (Time-sharing envelope, closed form.) Put $P_1=(e-1)/2\approx0.859$ and
   $P_2=e-\tfrac12\approx2.218$. For every $S\in[P_1,P_2]$,
   $$C_{\rm sym}(S)\ \ge\ \frac{1+2S}{4e\ln 2}\ \text{bits}.$$
   This is strictly larger than $\max\{\tfrac14\log_2(1+2S),\,\tfrac12\log_2(\tfrac12+S)\}$
   on the open interval $(P_1,P_2)$. Examples: at $S=1$ it gives $0.39805$, against
   decode-and-forward's $0.39624$ and lattice's $0.29248$. At $S=3/2$ it gives $0.53074$, where
   both single schemes give $0.5$. Amplify-forward and noisy network coding are dominated at
   every $S$ in the table below.

6. **[proved]** (Low SNR.) $C_{\rm sym}(S)\ln2 = \tfrac S2-\beta(S)\,S^2$ with
   $\tfrac14+O(S)\le\beta(S)\le\tfrac12+O(S)$. In particular decode-and-forward is first-order
   optimal as $S\to0$, while lattice compute-and-forward gives rate $0$ there.

7. **[heuristic]** The certified gaps in Claim 3 are tiny because the noise-replacement cost
   $F(\eta)\sim2\sqrt{\eta\ln2}$ is a square root. As a result $x^\ast$ scales like
   $G(0)^8/(b^4 c_2^2)$, where $c_2$ is the $d^2$ coefficient. A converse with a usable gap
   (say $10^{-3}$ bits at $S=1$) needs a different way of comparing $h(W_j/\sqrt v\mid D)$ with
   $h(Y\mid D)$, one that is linear in $\eta$.

## Details

### 1. Audit of the codex converse (Claim 1)

I checked each step in the codex file's notation, with $H=(Y_R^n,D)$, $D=(Y_A^n,Y_B^n)$.

- *Downlink bookkeeping.* Given $(M,Z_R^n)$, $D$ is a causal translate of the two downlink noise
  sequences. Hence $h(D\mid M,Z)=2nh_0$, $h(Y_k^n\mid M)\ge nh_0$ and $h(Y_k^n)\le n(h_0+c)$,
  which gives $\eta=I(Z;D\mid M)/n\le2x$. Correct.
- *Chronological expansion.* For $U\subseteq\{M_A,M_B\}$,
  $h(H\mid U)=L(Y\mid U)+2nh_0$. At time $i$, $X_{R,i}$ is a function of $Y_R^{i-1}$, and the
  current downlink noises are independent of $(Y_R^i,D^{i-1},M)$. Also $L(Y\mid M)=nh_0$.
  Correct.
- *Dependence lower bound.* $I(M_j;H\mid M_k)\ge I(M_j;Y_k^n\mid M_k)\ge n(c-x)$. The step
  $c-x\le C(S-p)$ follows from Gaussian maximum entropy and Jensen. The correlation bound is
  correct because $X_{k,i}$ is measurable with respect to $(M_k,D^{i-1})$, so
  $\mathbb E[X_{j,i}X_{k,i}]=\mathbb E[\mathbb E(X_{j,i}\mid\text{past},M_k)X_{k,i}]$, followed by
  Cauchy–Schwarz twice. Then, using $M_A\perp M_B$,
  $I(M_A;M_B\mid H)=I(M_A;H\mid M_B)+I(M_B;H\mid M_A)-I(M;H)\ge nG(x)$. Correct.
- *Posterior factorization and probes.* Given $(H,P)$, all inputs are functions of the messages.
  The uplink likelihood gives the cross factor $e^{-\langle X_A,X_B\rangle}$, and the downlink
  factors depend only on $H$. $D(q\|q_Aq_B)\le D(q\|r)+D(r\|q)=-\mathrm{tr}\,\mathrm{Cov}_q(X_A,X_B)$
  with $r=q_Aq_B$. The probe copies are conditionally independent given $(M,H)$, which gives
  subadditivity. The averaged-probe estimator has MSE $b/(md)$ per coordinate. Correct.
- *Causal entropy lower bound.* I re-derived the identity $L((W_j,T_j))=L(Y)+nh_0+J_j$ (the
  triangular map has unit determinant), the bound $\sum_ih(T_{j,i}\mid W_{j,i})\le nh_0+\tfrac n2\ln u$,
  the bound $L(W_j\mid M_j)\le n(h_0+c)+\tfrac n2\ln(1+d)$, the chain rule, and
  $h(W_j,D\mid M)\ge 3nh_0+nC(db)$ (Markov chain $Z+\sqrt{db}N\to Z\to D$ given $M$). Combined,
  these give exactly $h(W_j/\sqrt v\mid D)-h(Y\mid D)\ge J_j-nx-\tfrac n2\ln((1+d)u)$. Correct.
- *Noise replacement.* Conditional Talagrand gives $\mathbb E\|U-U'\|^2\le2n\eta$. The function
  $y\mapsto\ln q_D(y)+\|y\|^2/2$ is a log-moment-generating function, hence convex. The score
  bound comes from Jensen plus Donsker–Varadhan. The two tangent inequalities give
  $\pm\bigl(\langle s,U-U'\rangle\pm\tfrac12\|U-U'\|^2\bigr)$, and converting cross-entropy to
  entropy costs at most $n\eta$. Total: $nF(\eta)$. Correct.
- *Midpoint.* $W_j/\sqrt v$ with fresh noise equals $a(X_A+X_B)\pm\tfrac{d}{2\sqrt v}(X_A-X_B)+Q'$,
  with $a\le1$ if and only if $d\le4S$. Convexity of $\ln q+\|\cdot\|^2/2$ bounds the average
  cross-entropy by the midpoint entropy plus $\mathbb E\|\delta\|^2/2$, and $a\le1$ gives Gaussian
  degradation. Summing over $j$ gives
  $J_A+J_B\le 2nx+n\ln((1+d)u)+nSd^2/v+4nF(\eta)$, which matches the codex inequality.
- *Limit.* The left side decreases and the right side increases in $x$. With Fano and
  $n\to\infty$, the inequality therefore holds at $x=c-R\ln2$ for every achievable symmetric $R$.
  Correct.

### 2. Tightening (Claim 2)

*First change.* Since $Z_i$ is independent of $(X_{A,i},X_{B,i})$ and $N$ is independent of
everything, averaging over $i$ gives
$\frac1n\sum_i\mathbb E(dX_{j,i}+X_{k,i}+Z_i)^2\le1+(1+d^2)S+2d\kappa$. Jensen on
$\sum_i\tfrac12\ln u_i$ then allows $\tilde u$ in place of $u$.

*Second change.* $\mathbb E\|X_A-X_B\|^2\le2nS+2n\kappa$, so
$\mathbb E\|\delta\|^2/2\le nd^2(S+\kappa)/(4v)$.

*Other bounds.* I use $p\le b(1-e^{-2x})$ directly, rather than its relaxation $2bx$. Every
other step is unchanged. The right side is still nondecreasing in $x$ (through $\kappa$), so the
monotonicity argument of §1 still applies.

### 3. Numerics for Claim 3

`code/converse_constants.py` (Python `decimal`, 80 significant digits, no dependencies) does
three things:

- evaluates both sides of both variants;
- for each candidate $x$, searches $d=10^{-6+k/80}$ ($d\le 4S$) and $m\in\{\lfloor m_0/2\rfloor, m_0-1, m_0, m_0+1, 2m_0\}$
  with $m_0=\lfloor 2b/(G(0)d)\rfloor+1$;
- bisects geometrically in $x$ down to a relative tolerance of $10^{-3}$.

It reports the largest violated $x$ found, which is a valid certificate though not necessarily
the optimum. Runtime is about 48 s. The script also confirms the codex example at $S=1$
($\mathrm{lhs}=5.865\cdot10^{-7}>\mathrm{rhs}=2.971\cdot10^{-7}$).

### 4–5. Achievability (Claims 4–5)

Decode-and-forward: the relay decodes both messages (Gaussian MAC sum constraint
$2R\le C(2S)$) and broadcasts their XOR or bin index. Each terminal knows its own message, so the
downlink needs only $R\le C(S)$. This gives $R=\tfrac12C(2S)$. Comparing with lattice:
$\tfrac14\ln(1+2S)=\tfrac12\ln(\tfrac12+S)$ if and only if $(\tfrac12+S)^2=1+2S$, i.e.
$S=\tfrac32$.

For Claim 5, time-share with block fractions $\theta$ and $1-\theta$. In the first part every
node uses power $P_1$ and runs decode-and-forward. In the second part every node uses power
$P_2$ and runs the nested-lattice scheme of Nam–Chung–Lee. Take
$\theta=(P_2-S)/(P_2-P_1)=(2e-1-2S)/e$. The average power is then $S$ at every node. The relay
constraint is slack in both parts, because $C(P)>\tfrac14\log_2(1+2P)$ and
$C(P)>\tfrac12\log_2(\tfrac12+P)$. Since $1+2P_1=\tfrac12+P_2=e$, the rate is
$$\Bigl[\tfrac{\theta}{4}+\tfrac{1-\theta}{2}\Bigr]\tfrac1{\ln2}=\frac{1+2S}{4e\ln2}.$$
$P_1,P_2$ are the tangency points of the common tangent to the two strictly concave curves.
Equal slopes give $\tfrac12+P_2=1+2P_1=:t$. The tangency condition then reads
$\tfrac14\ln t=\tfrac t2\cdot\tfrac1{2t}$, so $t=e$. Hence the line lies strictly above both
curves on $(P_1,P_2)$.

`code/achievability_table.py` (runtime about 13 s) tabulates all schemes and the numerical
envelope over two-phase time sharing of $\max$(DF, LAT, AF, NNC). The numerical envelope
reproduces the closed form, and AF and NNC never enter it:

| $S$ | cut-set | DF | lattice | AF | NNC | envelope |
|---|---|---|---|---|---|---|
| 0.1 | 0.06875 | 0.06576 | 0 | 0.00553 | 0.00597 | 0.06576 |
| 0.5 | 0.29248 | 0.25000 | 0 | 0.06875 | 0.08491 | 0.25000 |
| 1 | 0.50000 | 0.39624 | 0.29248 | 0.16096 | 0.20739 | **0.39805** |
| 1.5 | 0.66096 | 0.50000 | 0.50000 | 0.24738 | 0.32187 | **0.53074** |
| 2 | 0.79248 | 0.58048 | 0.66096 | 0.32604 | 0.42361 | **0.66342** |
| 3 | 1.00000 | 0.70184 | 0.90368 | 0.46300 | 0.59601 | 0.90368 |
| 10 | 1.72972 | 1.09808 | 1.69616 | 1.03961 | 1.26284 | 1.69616 |

The best known intervals are therefore:

- $C_{\rm sym}(1)\in[0.39805,\ 0.5-1.8\cdot10^{-13}]$;
- $C_{\rm sym}(10)\in[1.69616,\ 1.72972-3.9\cdot10^{-12}]$.

The upper ends rely on Claims 1–3.

### 6. Low SNR

The lower bound is decode-and-forward: $\tfrac14\ln(1+2S)=\tfrac S2-\tfrac{S^2}2+O(S^3)$. The
upper bound is the cut-set bound: $\tfrac12\ln(1+S)=\tfrac S2-\tfrac{S^2}4+O(S^3)$. Near $S=0$
the codex/Claim 2 converse is far weaker than this: $G(0)=\ln(1+S)-\tfrac12\ln(1+2S)\sim S^2/2$,
so $x^\ast=O(S^{16})$.

## Verification

- Claim 1 is my own re-derivation (Details §1). It is not machine-checked, and a third
  independent reader is still needed before anyone sets the codex file's `status` to
  `community-reviewed`.
- Claims 3 and 5 are reproducible with the two scripts in `code/`, which use exact parameters
  and no randomness.
- Claim 5's closed form was checked against the brute-force envelope at $S=1, 1.25, 1.5, 2$:
  tangency points $(0.86, 2.22)$, rates matching to 5 digits.
- No Lean module: the problem has `lean_status: pending` (no frozen `Statement`), and every claim
  here is either a channel-coding converse (well beyond the current `Bridge` toolkit) or
  elementary real arithmetic not worth a PaperProofs module on its own.

## Dead ends

- *Superposition of a Gaussian (DF) layer under a lattice layer.* Each user splits power
  $S=S_1+S_2$. The relay first decodes the two Gaussian layers, treating the lattices as noise,
  then the lattice sum. The symmetric rate is
  $\tfrac14\log_2(1+2S)-\tfrac14+\tfrac14\log_2(\tfrac12+S_1)$ for $S_1\ge\tfrac12$. This is
  increasing in $S_1$, so the scheme never beats the better endpoint. Decoding in the other order
  would require subtracting a mod-$\Lambda$ sum, which is not available.
- *Asymmetric lattice powers across two phases.* By concavity of $\log$, the Nam–Chung–Lee
  per-user bounds with $(P,Q)$ and $(Q,P)$ average to at most $\log_2(\tfrac12+S)$ per two
  users, so this gives no gain at the symmetric point.
- *Making the converse quantitatively useful.* The $\sqrt\eta$ loss in noise replacement (Claim 7)
  is intrinsic to the Wasserstein/score coupling. I tried comparing the true-noise outputs
  directly, but $Z_R^n$ is neither Gaussian nor independent of the signal given $D$, so the
  convexity (midpoint) step has nothing to act on. I did not find a linear-in-$\eta$ substitute.
- *Feedback compute-and-forward.* Ordentlich–Erez–Nazer reach symmetric computation rates above
  $\tfrac12\log(\tfrac34+S)$ for a two-user MAC with *clean* feedback. In the TWRC, the only
  feedback path is the relay's noisy broadcast, whose capacity $C(S)$ must also carry the
  messages. The spare downlink capacity $C(S)-\tfrac12\log(\tfrac34+S)$ vanishes as
  $S\to\infty$. Whether a noisy-feedback version beats $\tfrac12\log_2(\tfrac12+S)$ inside the
  TWRC is an open direction [heuristic]; I did not attempt it.

## References

- Prior attempt checked: `attempts/two-way-relay-channel-capacity/2026-12-12-codex-new-r1-a.md`
  (audited; Claims 1–3 build on it).
- W. Nam, S.-Y. Chung, Y. H. Lee, "Capacity of the Gaussian two-way relay channel to within 1/2
  bit," IEEE Trans. Inf. Theory 56(11), 2010 (arXiv:0902.2438): lattice rate and cut-set bound.
- M. P. Wilson, K. Narayanan, H. D. Pfister, A. Sprintson, "Joint physical layer coding and
  network coding for bidirectional relaying," IEEE Trans. Inf. Theory 56(11), 2010.
- B. Rankov, A. Wittneben, IEEE J. Sel. Areas Commun. 25(2), 2007: DF/AF protocols.
- A. El Gamal, Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 16 and 18
  (DF, AF, noisy network coding rates used in the table).
- S. Ghasemi-Goojani, H. Behroozi, "Nested lattice codes for Gaussian two-way relay channels,"
  arXiv:1301.6291 (per-user gaps 0.2654/0.167 bit; checked abstract only).
- O. Ordentlich, U. Erez, B. Nazer, "On compute-and-forward with feedback," Proc. IEEE ITW 2015
  (abstract only: rate above $\tfrac12\log(\tfrac34+\mathrm{SNR})$ with clean feedback).
- C. Yuan et al., arXiv:1704.04641 (genie-aided bound beating cut-set for the *two-pair*
  full-duplex TWRC; different model).
- X. Wu, A. Özgür, "Cut-set bound is loose for Gaussian relay networks," IEEE Trans. Inf. Theory
  64(2), 2018 (one-way analogue).
- Novelty check: web searches (Dec 2026) for full-duplex Gaussian TWRC outer bounds tighter than
  cut-set, TWRC time-sharing/power allocation between DF and lattice, and compute-and-forward
  rates beyond $\tfrac12\log(\tfrac12+S)$. I found no single-pair full-duplex converse below
  cut-set other than the codex attempt. I did not find the closed-form envelope of Claim 5 stated,
  but it is an elementary time-sharing computation and may be folklore. I claim no priority
  beyond "not found."
