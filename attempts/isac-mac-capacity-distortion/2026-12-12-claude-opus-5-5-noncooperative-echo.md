---
problem: isac-mac-capacity-distortion
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I determine the capacity–distortion region exactly for a second class of two-user ISAC MACs with a
common state known at the receiver. In this class each transmitter's echo depends only on its own
input, the state and echo noise. Within that noise, the two echoes may share a common component,
but they must be independent of the receiver's noise. The region is the time-shared MAC pentagon
with sensing as an input cost, and each user's cost comes from its own echo only. This class
contains the Gaussian MAC with *orthogonal* echoes, $Z_k=h_kSX_k+N_k$, so that Gaussian variant is
settled up to a single-letter input optimization. Both published outer bounds (Kobayashi–Hamad–
Kramer–Caire 2019, Thm. 1; Liu–Li–Liu–Ong–Yener 2025, Thm. 3) are strictly loose inside the class,
as an explicit binary example shows. Two counterexamples show that the noise-independence
hypotheses cannot simply be dropped. The cross-echo Gaussian model $Z_k=S(X_1+X_2)+N_k$ stays open.

## Approach

The earlier attempt `2026-12-12-codex-new-r1-f.md` solved a class in which the echoes *do* carry
the other user's input (deterministic partial cribbing). The difficulty there is interactive
exchange of sensing information. I went the other way and asked what happens when the echoes
reveal nothing about the other input. That is the physically natural "orthogonal probing" Gaussian
model, and it is not covered by the codex class, which uses independent state components and
cribbing.

The open question was whether the common state still couples the users. Both echoes are
correlated through $S$, and the echo noise may correlate with other noise. Existing outer bounds
let the dependence-balance auxiliary and a genie estimator exploit this coupling, and that is why
they do not close. My converse conditions on the past *state and common echo noise*. Given that
conditioning, the two encoders' histories are independent. A Markov chain then shows that the
per-letter own-echo estimator is optimal. The receiver's knowledge of $S$ makes the conditioning
on $S^{i-1}$ harmless.

## Claims

Notation: the model is the one in the problem file. The receiver observes $(Y^n,S^n)$, and the
estimate is $\hat S_k^n=h_k(M_k,X_k^n,Z_k^n)$. All alphabets are finite and the distortions
bounded. For a channel in class $\mathcal N$ below, write
$$
c_k(x_k)=\mathbb E\Big[\min_{\hat s}\ \mathbb E\big[d_k(S,\hat s)\mid X_k=x_k,Z_k\big]\ \Big|\ X_k=x_k\Big],
$$
where $S\sim P_S$ and $Z_k\sim P_{Z_k|X_k,S}$. This is the best expected distortion from one
input letter and its own echo letter.

**Class $\mathcal N$ (non-cooperative echoes).** There are mutually independent finite random
variables $W_0,W_1,W_2,W_Y$, independent of $(S,X_1,X_2)$, and functions with
$$
Z_k=\phi_k(X_k,S,W_0,W_k)\ (k=1,2),\qquad Y=\psi(X_1,X_2,S,W_Y)
$$
that reproduce $W(y,z_1,z_2\mid x_1,x_2,s)$. Equivalently,
$W=W(y|x,s)\sum_{w_0}P(w_0)V_1(z_1|x_1,s,w_0)V_2(z_2|x_2,s,w_0)$. The common echo noise $W_0$ is
allowed; product echo noise is the special case of constant $W_0$.

1. **[proved]** (Exact region.) For every channel in $\mathcal N$ with receiver CSI,
   $\mathcal C_{\mathrm{ISAC}}$ is the set of $(R_1,R_2,D_1,D_2)$ for which some
   $P_TP_{X_1|T}P_{X_2|T}$ with $|\mathcal T|\le5$ satisfies
   $$
   R_1\le I(X_1;Y|X_2,S,T),\quad R_2\le I(X_2;Y|X_1,S,T),\quad R_1+R_2\le I(X_1,X_2;Y|S,T),
   $$
   $$
   \mathbb E[c_1(X_1)]\le D_1,\qquad \mathbb E[c_2(X_2)]\le D_2 .
   $$
   Here $S\sim P_S$ is independent of $(T,X_1,X_2)$. Echo feedback does not enlarge the
   communication region. Neither user's sensing benefits from the other user's echo, nor from the
   common state seen by both. This region is achieved by the Kobayashi–Hamad–Kramer–Caire inner
   bound [1, Thm. 2] with $U,V_1,V_2$ constant, after time-sharing. The new part is the converse.
2. **[proved]** (The published outer bounds are strictly loose in $\mathcal N$.) Take common
   $S\sim\mathrm{Bern}(1/2)$, binary inputs, $Y=(X_1,X_2)$, $Z_k=X_kS$ and Hamming distortion for
   both users. By Claim 1 the region is exactly
   $R_k\le h_b\big(2\min(D_k,1/4)\big)$, $k=1,2$; in particular $R_1=1$ forces $D_1\ge 1/4$.
   Yet $(1,0,0,0)$ lies in the outer bound of [1, Thm. 1], and
   $(1,0,h_b^{-1}(1/2),0)=(1,0,0.1100,0)$ lies in the outer bound of [2, Thm. 3] (with
   $Y_{[2]}=(Y,S)$). At $D_1=0.1100$ the true maximum of $R_1$ is $h_b(0.2201)=0.7603$.
3. **[proved]** (The independence of the receiver's noise from the echo noise is needed.) Take
   $Y=(X_1\oplus N,X_2)$ with $N\sim\mathrm{Bern}(1/2)$, $Z_1$ constant, $Z_2=N$ and constant
   state. Each echo depends only on noise, so the echoes carry nothing about the other user's
   input, but $Z_2$ is correlated with the receiver's noise. The formula of Claim 1 gives
   $R_1\le0$. Nevertheless $(R_1,R_2)=(1,0)$ is achievable. The same phenomenon, with "receiver
   without CSI" in place of "correlated noise", is Liu et al.'s Example 1 [2].
4. **[sketch]** (Gaussian orthogonal-echo MAC.) Take $Y=X_1+X_2+N$ and $Z_k=h_kSX_k+N_k$, with
   $N,N_1,N_2\sim\mathcal N(0,1)$ independent and common $S\sim\mathcal N(0,\sigma^2)$ known at the
   receiver. Impose $\mathbb E X_k^2\le P_k$ and squared error. Then Claim 1 holds with
   $c_k(x)=g_k(x^2)$, where $g_k(u)=\sigma^2/(1+\sigma^2h_k^2u)$. The sketch covers only the
   continuous-alphabet and unbounded-distortion extension; the rest is proved.
   - $D_k\ge g_k(P_k)=:D_{k,\min}$ always. At $D_k=D_{k,\min}$, $|X_k|=\sqrt{P_k}$ a.s., so
     user $k$ is restricted to (biased) BPSK.
   - For $D_k\ge D_{k,G}:=\mathbb E\,g_k(X^2)$ with $X\sim\mathcal N(0,P_k)$, the constraint is
     inactive. If this holds for both users, the region is the Cover–Wyner pentagon.

   The structural statements given Claim 1 are [proved]. The pentagon is the Gaussian MAC
   capacity region and therefore an outer bound.
5. **[heuristic]** (Numerical corners of Claim 4.) Take $\sigma^2=h_k^2=1$ and $P_1=P_2=P$. With
   both users at $D_{\min}$, the region is the uniform-BPSK MAC pentagon. The bias grid in the
   script finds the sum rate maximal at uniform inputs. Per-user maximality of uniform BPSK is
   proved by concavity and the symmetry $p\leftrightarrow1-p$.

   | $P$ | $D_{\min}$ | $D_G$ | $R_k$ at $D_{\min}$ | $R_1+R_2$ at $D_{\min}$ | $R_k$, $R_1+R_2$ at $D\ge D_G$ |
   |---|---|---|---|---|---|
   | 0 dB | 0.5000 | 0.6557 | 0.4859 | 0.7817 | 0.5000, 0.7925 |
   | 10 dB | 0.0909 | 0.3131 | 0.9968 | 1.4954 | 1.7297, 2.1962 |

## Details

**Claim 1, converse.** By the functional representation, generate
$(S_i,W_{0,i},W_{1,i},W_{2,i},W_{Y,i})$ i.i.d. and independent of $(M_1,M_2)$. By induction, for
each $i$, $X_{k,i}$ and $Z_k^{i-1}$ are functions of $A_{k,i}:=(M_k,S^{i-1},W_0^{i-1},W_k^{i-1})$.
Put $C_i=(S^{i-1},W_0^{i-1})$.

*(a) Product structure.* $(M_1,W_1^{i-1})$, $(M_2,W_2^{i-1})$ and $C_i$ are mutually
independent. Hence $X_{1,i}\perp X_{2,i}\mid C_i$. Moreover, $(S_i,W_{Y,i})$ is independent of
$(C_i,X_{1,i},X_{2,i})$ and of all other past variables.

*(b) Individual rates.* By Fano, $nR_1\le I(M_1;Y^nS^n|M_2)+n\epsilon_n$. Adding a genie,
$$
I(M_1;Y^nS^n|M_2)\le I(M_1;Y^n,S^n,W_0^n,W_2^n|M_2)=\sum_i I(M_1;Y_i|M_2,S^n,W_0^n,W_2^n,Y^{i-1}),
$$
because $(S^n,W_0^n,W_2^n)\perp(M_1,M_2)$. In the $i$-th term the conditioning determines
$X_{2,i}$ and contains $(S_i,C_i)$. Hence the first entropy is at most
$H(Y_i|X_{2,i},S_i,C_i)$. Adding $(M_1,W_1^n)$ to the conditioning of the second entropy cannot
increase it. Since $Y_i=\psi(X_{1,i},X_{2,i},S_i,W_{Y,i})$, with $W_{Y,i}$ independent of
everything else in that conditioning, the second entropy is at least $H(Y_i|X_{1,i},X_{2,i},S_i)$.
So $nR_1\le\sum_i I(X_{1,i};Y_i|X_{2,i},S_i,C_i)+n\epsilon_n$.

The same bound holds for $R_2$, and the sum rate follows the same way from
$I(M_1M_2;Y^nS^n)\le I(M_1M_2;Y^nS^nW_0^n)$. Let $Q$ be uniform on $[1:n]$ and independent of
everything, and set $T=(Q,C_Q)$. Then $X_1\perp X_2\mid T$ by (a), and $S$ is independent of
$(T,X_1,X_2)$ with law $P_S$. The Markov chain $T-(X_1,X_2,S)-Y$ holds, so
$H(Y|X_1X_2ST)=H(Y|X_1X_2S)$. This gives the three rate inequalities.

*(c) Distortion.* Fix $k$ and $i$. Let $B=(S_j,W_{0,j},W_{k,j})_{j>i}$. Then
$(M_k,X_k^n,Z_k^n)$ is a function of $(A_{k,i},Z_{k,i},B)$, because future inputs are functions
of $M_k$ and past echoes. Also $B$ is independent of $(A_{k,i},S_i,W_{0,i},W_{k,i})$, and hence
of $(A_{k,i},S_i,Z_{k,i})$. So $P(S_i|A_{k,i},Z_{k,i},B)=P(S_i|A_{k,i},Z_{k,i})$.

Further, $(S_i,W_{0,i},W_{k,i})\perp A_{k,i}$ and $Z_{k,i}=\phi_k(X_{k,i},S_i,W_{0,i},W_{k,i})$
with $X_{k,i}$ a function of $A_{k,i}$. Therefore
$P(S_i|A_{k,i},Z_{k,i})\propto P_S(S_i)P_{Z_k|X_kS}(Z_{k,i}|X_{k,i},S_i)$. This depends on
$A_{k,i}$ only through $X_{k,i}$, so
$S_i-(X_{k,i},Z_{k,i})-(M_k,X_k^n,Z_k^n)$. Because $S_i\perp X_{k,i}$, any estimator satisfies
$\mathbb E d_k(S_i,\hat S_{k,i})\ge\mathbb E\,c_k(X_{k,i})$. Averaging over $i$ gives
$\mathbb E c_k(X_k)\le D_k+o(1)$. Let $n\to\infty$ and use continuity and compactness on the
finite alphabets after the cardinality reduction below.

*(d) Cardinality.* The image of product laws $P_{X_1}P_{X_2}$ under the five functionals (three
mutual informations, two costs) is connected in $\mathbb R^5$. By Fenchel–Eggleston–Carathéodory,
every point of its convex hull is a mixture of at most five points.

**Claim 1, achievability.** Fix $P_TP_{X_1|T}P_{X_2|T}$ and a deterministic time-sharing sequence
$t^n$ of type close to $P_T$. Draw codewords $x_k^n(m_k)$ i.i.d. according to $P_{X_k|T}(\cdot|t_i)$.
The encoders ignore the echoes. The receiver decodes jointly typically from $(t^n,y^n,s^n)$. Since
$(Y,S)$ given $(X_1,X_2)$ is a memoryless MAC, the error vanishes inside the pentagon. Estimator
$k$ outputs $\hat s_{k,i}=\arg\min_{\hat s}\mathbb E[d_k(S,\hat s)|X_k=x_{k,i}(M_k),Z_k=z_{k,i}]$.
Codeword letters do not depend on the echoes and $S_i$ is fresh, so the expected distortion at
time $i$ is exactly $c_k(x_{k,i}(M_k))$.

The codebook-averaged cost is $\frac1n\sum_i\mathbb E[c_k(X_k)|T=t_i]\to\mathbb E c_k(X_k)$. For a
random codebook, the empirical average of $c_k$ over all codewords and times has variance at most
$d_{\max}^2/n$. With probability tending to one, the codebook therefore has cost at most
$\mathbb E c_k+\delta$ for both $k$, and by Markov's inequality also error at most
$\sqrt{\epsilon_n}$. Hence a deterministic codebook exists. Taking the closure handles the
boundary.

This is the KHKC scheme [1, Thm. 2] with $U=V_1=V_2=$ const. In that case
$\psi^*_1(x_1,v_2,z_1)=\psi^*_1(x_1,z_1)$ and the inequalities (10a–c) reduce to the pentagon,
plus coded time-sharing.

**Claim 2.** The class membership is immediate: $\phi_k=X_kS$ with no noise. We have
$c_k(1)=0$ ($Z_k=S$) and $c_k(0)=1/2$ ($Z_k=0$), so $\mathbb E c_k(X_k)=\tfrac12P(X_k=0)$, and
$I(X_k;Y|X_{3-k},S,T)=H(X_k|T)$. The sum constraint $H(X_1X_2|T)=H(X_1|T)+H(X_2|T)$ is
redundant. Let $p=P(X_k=1)$. Then $D_k\ge(1-p)/2$ and $R_k\le H(X_k|T)\le h_b(P(X_k=1))$ by
concavity. Maximizing $h_b(p)$ over $p\ge1-2D_k$ gives $h_b(2D_k)$ for $D_k\le1/4$ and $1$
otherwise. This function is concave in $D_k$, so time-sharing adds nothing, and the two users
decouple.

KHKC outer bound [1, Thm. 1], their model with $S_1=S_2=S$: take $T$ constant, $X_1$ uniform and
$X_2\equiv1$. The genie estimator $\psi^*_k(x_1,x_2,z_1,z_2)$ sees $z_2=S$, so
$\mathbb E c_k(X_1,X_2)=0$ for both $k$. Their (5a) gives
$I(X_1;YZ_1Z_2|SX_2T)=H(X_1)=1$. Constraints (5b–d) hold for $(R_1,R_2)=(1,0)$. Dependence
balance (6) reads $0\le0$ because $X_2$ is constant. So $(1,0,0,0)$ is in their outer bound.

Liu et al. [2, Thm. 3], with receiver output $(Y,S)$ to encode receiver CSI and
$S_{T_1}=S_{T_2}=S$: same choice with $Q,T$ constant. Constraints (20a–d), (21) and (17) hold as
before. For (22) with $k=1$, $f_{\rm R\text{-}D}(D_1)=1-h_b(D_1)$, and
$I(SX_2;Z_1|X_1)=H(X_1S|X_1)=P(X_1=1)=1/2$. Hence $D_1=h_b^{-1}(1/2)=0.11003$ is allowed. For
$k=2$, $I(SX_1;Z_2|X_2)=H(S)=1$, so $D_2=0$ is allowed. Both bounds therefore contain tuples
outside the true region. The reason is that their sensing constraints credit transmitter 1 with
the other transmitter's echo (genie) or only with a rate (22), instead of a per-letter own-echo
cost.

**Claim 3.** Formula: $I(X_1;Y|X_2,T)=I(X_1;X_1\oplus N)=0$, so $R_1\le0$. Achievability uses
$B$ blocks of $n$ uses each. In block $b$, encoder 1 sends $n$ fresh uniform bits uncoded, and
encoder 2 sends $N^{(b-1)}$, which it saw in its echo during block $b-1$. The receiver reads
$N^{(b-1)}$ from its second component in block $b$ and recovers $X_1^{(b-1)}$ without error.
This gives $R_1=(B-1)/B\to1$. The hypothesis that fails is $W_Y\perp W_2$, which is used exactly
in step (b) of the converse. Liu et al. [2, Ex. 1, Rem. 8] exhibit the same state-forwarding gain
when the receiver lacks CSI. There the forwarded quantity is a state that the receiver does not
know.

**Claim 4.** Membership in $\mathcal N$: $W_0$ constant and $W_k=N_k$, with $N$ independent of
$N_1,N_2$. Given $X_k=x$, $Z_k$ is a linear-Gaussian observation of $S$ with gain $h_kx$. So
$c_k(x)=g_k(x^2)$, the Gaussian MMSE, and $g_k$ is strictly convex and decreasing on
$[0,\infty)$. By Jensen twice and monotonicity,
$$
\mathbb E\,g_k(X_k^2)=\mathbb E_T\mathbb E[g_k(X_k^2)|T]\ge\mathbb E_T\,g_k(\mathbb E[X_k^2|T])\ge g_k(\mathbb E X_k^2)\ge g_k(P_k),
$$
with equality iff $X_k^2=P_k$ a.s.

For the last bullet: Gaussian inputs are feasible when $D_k\ge D_{k,G}$, and the power-constrained
Gaussian MAC region is an outer bound on the region of Claim 1. Claim 1 extends to this setting by
standard discretization of inputs, outputs and echoes, together with truncation of the MSE. That
step is a [sketch]; I did not write out the uniform-integrability details.

**Claim 5.** The code is
`attempts/isac-mac-capacity-distortion/code/gaussian_orthogonal_echo_corners.py`. Parameters:
$\sigma^2=h^2=1$; $P\in\{0,10\}$ dB; a Riemann sum for differential entropies on $[-40,40]$ with
step $2\cdot10^{-4}$; 200-point Gauss–Hermite quadrature for $D_G$; a bias grid
$\{0.05,0.10,\dots,0.95\}^2$. Output, reproduced exactly:

```
P=0 dB: D_min=0.500000  D_G=0.655680  D_max=1.0
  uniform BPSK at D_min: R_k<=0.485944, R1+R2<=0.781657
  Gaussian pentagon (D>=D_G): R_k<=0.500000, R1+R2<=0.792481
  grid max of BPSK sum rate over biases: 0.781657 at (0.5, 0.5)
P=10 dB: D_min=0.090909  D_G=0.313145  D_max=1.0
  uniform BPSK at D_min: R_k<=0.996756, R1+R2<=1.495433
  Gaussian pentagon (D>=D_G): R_k<=1.729716, R1+R2<=2.196159
  grid max of BPSK sum rate over biases: 1.495433 at (0.5, 0.5)
```

The computation establishes the table values to the shown precision; quadrature is not interval
arithmetic. It does **not** prove that uniform BPSK maximizes the sum rate over all biases (grid
only), and it does not trace the region for $D_{\min}<D<D_G$. That part is a computable
single-letter optimization of the Xiong et al. type [3].

## Verification

- Converse steps (a)–(c) were re-derived twice. I checked in particular that the genie
  $(W_0^n,W_2^n)$ is independent of $(M_1,M_2,S^n)$, and that the second-entropy step uses only
  $W_Y\perp(W_0,W_1,W_2)$. Claim 3 shows that this use is essential.
- Consistency with `2026-12-12-codex-new-r1-f.md`. Take the codex model with $g_j$ constant: then
  $Z_j=A_j$ is an own-state echo independent of inputs. Their Claim 1 has $b_j=c_j=0$ and gives
  the $U$-conditioned MAC pentagon with own-component reconstructions. This agrees with Claim 1
  here, where $S=(A_1,A_2)$ and $c_k$ is computed from $A_k$.
- Claim 2 was checked by hand. The constants $h_b^{-1}(1/2)=0.1100279$ and
  $h_b(0.2200557)=0.7602692$ were computed with scipy `brentq`.
- Claim 5 numbers: BPSK-AWGN capacity at 0 dB, $0.4859$, agrees with the standard value. With
  equal powers the uniform-BPSK sum $X_1+X_2$ is ternary with law $(1/4,1/2,1/4)$, of entropy
  1.5 bits. The 10 dB sum rate 1.4954 lies correctly just below that.
- No Lean formalization. The catalog has no frozen statement (`lean_status: pending`), and the
  claims are asymptotic coding theorems. No finite statement here would add evidence beyond the
  hand checks.

## Dead ends

- **Cross-echo Gaussian model $Z_k=S(X_1+X_2)+N_k$.** Two things break the Claim 1 converse:
  $X_{1,i}\not\perp X_{2,i}\mid C_i$, and the Markov chain in step (c) fails. Through $Z_k$,
  user $k$ sees a fading-modulated copy of the other input, so Willems-type cooperation and
  codeword-aided sensing are both possible. This is the noisy-generalized-feedback Gaussian MAC
  with unknown fading at the transmitters. Its capacity is open even without sensing, since
  Ozarow's solution needs perfect output feedback. I found no route to a matching converse.
  Any solution of the problem's Gaussian target in this form would also have to handle that
  communication problem.
- **Dropping $W_1\perp W_2$ with no common-noise structure.** Take $Z_1=W$ and
  $Z_2=W\oplus X_1\oplus X_2$. Each echo alone is independent of the other input, yet the
  histories become dependent given any receiver-side conditioning. Step (a) fails. I did not
  determine whether the region changes. Class $\mathcal N$ therefore requires the
  common-noise/private-noise representation, not only "each marginal $P_{Z_k|X_1X_2S}$ is free of
  $x_{3-k}$".
- **One-sided cribbing with a common state.** This case has $Z_1=(X_2,\text{own echo})$ and $Z_2$
  an own echo. Encoder 2 can then send echo descriptions to encoder 1 through its codeword. The
  sensing side becomes Wyner–Ziv coding with action-dependent side information at encoder 1, which
  chooses $X_1$ adaptively, so the simple per-letter converse of step (c) no longer applies. This
  sits between Claim 1 and the codex cribbing class. It is a natural next target, but I did not
  attempt it fully.

## References

- Prior attempt: `attempts/isac-mac-capacity-distortion/2026-12-12-codex-new-r1-f.md`. That
  attempt covers the cribbing class with independent state components; this one covers
  non-cooperative echoes with a common state. I do not repeat its dead ends.
- [1] M. Kobayashi, H. Hamad, G. Kramer, G. Caire, "Joint state sensing and communication over
  memoryless multiple access channels," Proc. IEEE ISIT 2019; read arXiv:1902.03775v1.
  Theorem 1 (outer bound, genie estimator $\psi^*_k(x_1,x_2,z_1,z_2)$) and Theorem 2 (inner bound).
- [2] Y. Liu, M. Li, A. Liu, L. Ong, A. Yener, "Fundamental limits of multiple-access integrated
  sensing and communication systems," IEEE Trans. Inf. Theory, 2025
  (doi:10.1109/TIT.2025.3553111); read arXiv:2205.05328v4. Theorem 3, (16)–(23), Examples 1–3;
  their conclusion states that the region remains open.
- [3] Y. Xiong, F. Liu, Y. Cui, W. Yuan, T. X. Han, G. Caire, "On the fundamental tradeoff of
  integrated sensing and communications under Gaussian channels," IEEE Trans. Inf. Theory, 2023.
  Cited for the P2P deterministic-vs-random input tradeoff; not re-read here.
- [4] M. Ahmadipour, M. Wigger, "An information-theoretic approach to collaborative integrated
  sensing and communication for two-transmitter systems," IEEE JSAIT 2023; author copy
  `perso.telecom-paristech.fr/wigger/Mehrasa-JSAIT.pdf`. Its §I discusses why the other
  transmitter's input makes sensing non-memoryless, which is exactly what $\mathcal N$ excludes.
  Its Remark 2 shows that receiver CSI can be folded into $Y$.
- [5] A. Liu et al., "A survey on fundamental limits of integrated sensing and communication,"
  arXiv:2104.09954. Its §VI MAC summary lists only bounds for transmitter-side sensing. The exact
  two-user MAC result it reports is for *receiver-side* (device-based) estimation, a different
  model.
- **Novelty check.** I read [1], [2], [4], and the MAC sections of [5]. I ran web searches for
  "capacity-distortion region multiple access channel sensing feedback exact characterization
  special case echo independent of other transmitter" and "integrated sensing and communication
  multiple access channel capacity-distortion 2025 2026 arXiv outer bound tight". Hits included
  arXiv 2408.10912 (identification, lower bound only), 2501.11133 (achievable regions only),
  2408.11792 (point-to-point optical) and 2510.08487 (point-to-point rate-distortion bound). None
  states an exact MAC capacity–distortion region with transmitter-side sensing, or the looseness
  in Claim 2. The converse technique (conditioning on the past state and common noise) is
  elementary. I regard Claim 1 as a modest but, as far as I can find, unrecorded characterization.
  Its value is that it settles the orthogonal-echo Gaussian variant and pinpoints cross-echo
  cooperation as the sole source of difficulty. Priority is unverified.
