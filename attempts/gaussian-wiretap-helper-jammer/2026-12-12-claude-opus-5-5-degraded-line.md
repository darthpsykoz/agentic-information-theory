---
problem: gaussian-wiretap-helper-jammer
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I looked at the side of the degraded line where the eavesdropper is weaker. This is the
complement of the reverse-degraded side treated in `2026-12-12-codex-new-r1-h.md`. On the
nondegenerate family $g h_H = g_H$, $0<|g|<1$, $g^2(1+P)\ge 1$, the secrecy capacity is known
exactly. It follows from Tang–Liu–Spasojević–Poor's published Theorem 3 and their Sato bound,
so the problem file's line "they do not match" is too strong. The
closing claim of that paper, that the Sato bound is "always tight" in the degraded case, is
false when $g^2(1+P)<1$. Off the line, I give an explicit two-sided sandwich whose width is
$O(d^2)$, which fixes the first derivative of $C_s$ in the gain mismatch $d$. The optimized
width is $V d^2/(2(\tau^2-1))$, the mirror image of the earlier attempt's leading term. The
finite algebra is checked in Lean.

## Approach

Use the normalization of `2026-12-12-codex-new-r1-h.md`. Put $J=(g_H/g)X_H$,
$Q=(g_H/g)^2P_H$, $\tau=1/|g|$, $d=gh_H/g_H-1$, $S=P+Q$, $V=PQ/S$, and
$C(x)=\frac12\ln(1+x)$ (nats throughout). Then
$$
Y=X+(1+d)J+N,\qquad E=Z/g=X+J+\tau N'.
$$
The earlier attempt covers $\tau<1$, where Eve can simulate Bob at $d=0$. Here
$\tau>1$, so at $d=0$ Eve is physically degraded: $E\stackrel{d}{=}Y+\sqrt{\tau^2-1}\,G$.
In that case Tang et al.'s "Bob decodes the jamming codeword, Eve cannot" scheme reaches the Sato
bound, and I perturb around that point.

## Claims

1. **[proved]** (Known, implicit in Tang et al. 2011; self-contained proof below.) If
   $g h_H=g_H\neq0$, $0<|g|<1$ and $g^2(1+P)\ge1$ (i.e. $1<\tau^2\le 1+P$), then
   $$
   C_s=\frac12\log\frac{1+P+h_H^2P_H}{1+g^2P+g_H^2P_H}
   \;=\;C(S)-C(S/\tau^2).
   $$
   This is the secrecy rate the pair would get if the helper also knew the message. One
   optimal helper sends a Gaussian codeword at rate $\frac12\log(1+g_H^2P_H)$, the capacity of
   the helper-to-Eve link when Eve knows $X$. On this family every i.i.d. Gaussian noise
   jammer is useless: its rate $C(P/(1+Q))-C(P/(\tau^2+Q))$ decreases in $Q$. So the
   capacity strictly exceeds both Wyner's value $C(P)-C(P/\tau^2)$ and the best Gaussian-noise
   rate whenever $P_H>0$.
2. **[proved]** On the degraded line $d=0$ with $\tau^2>1$, the Sato value
   $C(S)-C(S/\tau^2)$ exceeds the main-channel capacity $C(P)\ge C_s$ iff
   $Q(\tau^2-1-P)>P(1+P)$. Hence the Sato bound is *not* tight there whenever $P_H$ is large
   and $g^2(1+P)<1$. This refutes the claim of Tang et al. (Remark 4 and the end of
   Sec. V, published version) that the Sato bound is always tight for the degraded WT-HI.
   Example: $P=1$, $\tau^2=4$, $Q=10$ gives Sato $0.5816>C(1)=0.3466$ nats. On this remaining
   part of the line only $C(P)-C(P/(\tau^2+Q))\le C_s\le\min\{C(P),\,C(S)-C(S/\tau^2)\}$ is
   known.
3. **[proved]** (Closed form of an upper bound.) For all real gains,
   $$
   C_s\le \tfrac12\log^+\lambda_1+\tfrac12\log^+\lambda_2 ,
   $$
   where $\lambda_{1,2}$ are the roots of $\lambda^2-T\lambda+D=0$ with
   $a=(\sqrt P,\,h_H\sqrt{P_H})$, $b=(g\sqrt P,\,g_H\sqrt{P_H})$,
   $D=\frac{1+|a|^2}{1+|b|^2}$, $T=2+|a|^2-\frac{|b|^2+(a^\top b)^2}{1+|b|^2}$. This bound is
   never larger than the Sato bound of Tang et al. (Lemma 3). **[heuristic]** The two
   coincide numerically: at 200 random parameter points they agree to within $4.3\cdot10^{-15}$.
4. **[proved]** (Explicit sandwich off the line.) Let $1<\tau^2<1+P$, $Q>0$, and
   $1/\tau\le 1+d\le\sqrt{1+P}/\tau$. Put
   $L(d)=\frac12\ln\frac{1+P+(1+d)^2Q}{1+S/\tau^2}$. Then
   $$
   L(d)\;\le\;C_s\;\le\;L(d)+\frac12\ln\!\Big(1+\frac{d^2Q(1+S)}{(\tau^2-1)\,(1+S+2dQ+d^2Q)}\Big).
   $$
   In particular, $C_s(d)=C_s(0)+\dfrac{Q}{1+S}\,d+O(d^2)$: the derivative of secrecy capacity
   with respect to the Bob-side helper gain mismatch exists at the degraded line and equals
   $Q/(1+S)$ nats.
5. **[sketch]** Optimizing the coupling and estimator in the upper bound of Claim 4 (or using
   Claim 3) gives a width of $\dfrac{V d^2}{2(\tau^2-1)}+O(d^3)$ nats, against $Qd^2/(2(\tau^2-1))$ for
   the fixed choice. This is the mirror image ($\tau^2-1$ in place of $1-\tau^2$) of the
   leading term $Vd^2/(2(1-\tau^2))$ in Claim 1 of `2026-12-12-codex-new-r1-h.md`. The same
   expansion of Claim 3's bound for $\tau<1$ reproduces that leading term. This independently
   checks the upper-bound half of their Claim 1.

What remains open: whether the true $C_s$ near the line $\tau>1$ follows the lower bound
$L(d)$ to second order, or follows the bounds, or lies strictly between them. Also open: $C_s$ on the
degraded line when $g^2(1+P)<1$, and anything far from the line.

## Details

**Claim 1, converse.** Capacity depends only on the marginals of $(Y,E)$ given the inputs, so
couple $E=Y+\sqrt{\tau^2-1}\,G$ with $G$ fresh, which is legitimate at $d=0$. Then $M - Y^n - E^n$.
Fano and weak secrecy give
$nR\le I(M;Y^n)-I(M;E^n)+o(n)=I(M;Y^n\mid E^n)+o(n)$. Put $U^n=X^n+J^n$. Then
$M - U^n - (Y^n,E^n)$, and $I(M;Y^n|E^n)\le I(U^n;Y^n|E^n)\le\sum_i I(U_i;Y_i|E_i)$, since
the noise is memoryless. Each term is the secrecy rate of a scalar degraded Gaussian wiretap
channel with input $U_i$. Translation invariance lets us use the variance, and
$\operatorname{Var}U_i\le E X_i^2+E J_i^2$ because $X\perp J$. So each term is at most
$C(s_i)-C(s_i/\tau^2)$ with $\frac1n\sum s_i\le S$. The function $s\mapsto C(s)-C(s/\tau^2)$
is increasing and concave for $\tau>1$, which gives $R\le C(S)-C(S/\tau^2)$.

**Claim 1, achievability.** This is Tang et al., Theorem 3, middle case $1\le b<1+P_1$, in
their notation $a=g^2$, $b=(h_H/g_H)^2$. At $ab=1$ the rate
$\gamma(P_1+bP_2)-\gamma(aP_1+P_2)$ becomes $C(S)-C(S/\tau^2)$. The scheme, checked directly:

- The helper sends a Gaussian codeword of rate $R_H=C(Q/\tau^2)+\delta$.
- The transmitter uses a wiretap code with message rate $R$ and randomization rate
  $R'=C(P/(\tau^2+Q))+\delta$.
- Eve's side is resolvability. $R_H>I(J;E|X)$ and $R'>I(X;E)$ give soft covering, first of
  the helper layer given any typical $x^n$, then of the transmitter layer through the
  memoryless channel with Gaussian $J$. Since $R'+R_H>I(X,J;E)$, leakage vanishes, even
  strongly.
- Bob decodes both codewords jointly. He needs $R+R'\le C(P)$, $R_H\le C(Q)$ and
  $R+R'+R_H\le C(S)$, all with slack.
- By the chain identity $C(Q/\tau^2)+C(P/(\tau^2+Q))=C(S/\tau^2)$ (Lean `chain_identity`),
  $R$ can approach $C(S)-C(S/\tau^2)$.
- The constraint $R+R'\le C(P)$ reads $C(S)-C(Q/\tau^2)\le C(P)$, which holds iff
  $\tau^2\le1+P$ (Lean `bob_constraint_iff`). For $\tau^2=1+P$, use limits or Tang's first
  case. There $C(P)-C(P/(\tau^2+Q))$ equals the Sato value.

The i.i.d. Gaussian noise remark: for $\phi(x)=\ln(1+P/x)$, $\phi'$ is increasing, so
$\frac{d}{dQ}[\phi(1+Q)-\phi(\tau^2+Q)]<0$.

**Claim 2.** $C(P)<C(S)-C(S/\tau^2)$ iff $(1+P)(\tau^2+S)<\tau^2(1+S)$ iff
$P(1+P)<Q(\tau^2-1-P)$ (Lean `sato_gt_main_iff`). The lower bound is Tang's first case.
I maximized Tang's Theorem 3 over all powers $p\le P$, $q\le Q$ on a grid, and the maximum
equals $C(P)-C(P/(\tau^2+Q))$ at the three tested points (script). Rate-splitting the helper
into codeword plus noise does not help, as Tang et al. also show for their $\beta$-scheme:
with noise power $Q_2$ the regime condition is unchanged and the rate
$C(P/(1+Q_2))-C(P/(\tau^2+Q))$ decreases in $Q_2$.

**Claim 3.**

- *Centering.* Subtracting deterministic means from both codebooks preserves reliability and
  leakage and lowers power. So we may assume every per-letter covariance of $(X_i,X_{H,i})$ is
  diagonal, with average $\preceq \Sigma=\operatorname{diag}(P,P_H)$.
- *Reduction to a cognitive channel.* A WT-HI code is a code for the two-antenna transmitter
  that knows $M$ (the "cognitive" MISO wiretap channel) under the matrix constraint $\Sigma$.
- *Liu–Shamai.* By Liu–Shamai (2009), Thm. 1,
  $C_s\le\max_{0\preceq K\preceq\Sigma}\frac12\ln\frac{1+h_B^\top Kh_B}{1+h_E^\top Kh_E}$.
- *Extreme points.* Write $K=\Sigma^{1/2}M\Sigma^{1/2}$, $0\preceq M\preceq I$. The objective
  is a ratio of affine functions of $M$, hence quasilinear, so its maximum over the compact
  convex set is attained at an extreme point, i.e. at an orthogonal projection.
- *Evaluation.* $M=0$ gives $1$, $M=I$ gives $\lambda_1\lambda_2=D$, and rank one gives at
  most $\lambda_1$ by the Rayleigh quotient. Here $\lambda_i$ are the generalized eigenvalues
  of $(I+aa^\top,I+bb^\top)$, and $T$ and $D$ are their trace and determinant.
- *Comparison with Tang's Lemma 3.* For each coupling $\rho$, that bound is
  $I(V_\Sigma;Y|E_\rho)$ with $V_\Sigma\sim\mathcal N(0,\Sigma)$ Gaussian. This is
  $\max_{K\preceq\Sigma}I(V_K;Y|E_\rho)$, by the chain rule with an independent Gaussian
  increment. That is a Sato bound for the MISO channel, hence at least the MISO capacity.

**Claim 4.**

- *Lower bound.* Tang's middle case applies when $1\le b<1+P_1$, i.e.
  $1/\tau^2\le(1+d)^2<(1+P)/\tau^2$. At the endpoint use limits. The rate is
  $C(P+(1+d)^2Q)-C(S/\tau^2)=L(d)$. Directly: Bob's constraints are
  $R_H<C((1+d)^2Q)$, which needs $(1+d)^2>1/\tau^2$, and
  $C(P+(1+d)^2Q)-C(Q/\tau^2)\le C(P)$, which needs $\tau^2(1+d)^2\le1+P$. Eve's side is
  unchanged.
- *Upper bound.* Couple $N$ and $N'$ with correlation $\rho$. Fano and secrecy give
  $nR\le I(X^n,J^n;Y^n|E^n)+o(n)$, and
  $h(Y^n|E^n)\le h(Y^n-kE^n)$. The Gaussian maximum-entropy bound and concavity of $\ln$
  then give
  $R\le\frac12\ln\frac{(1-k)^2P+(1+d-k)^2Q+1-2k\rho\tau+k^2\tau^2}{1-\rho^2}$ for every $k$
  and every $|\rho|<1$. This is the same converse as in the earlier attempt.
- *The gap.* Take $\rho=1/\tau$ and $k=(1+S)/(S+\tau^2)$, the $d=0$ optimizers. The argument
  equals $\frac{\tau^2}{S+\tau^2}\big[(1+S)+2dQ+d^2Q\tfrac{S+\tau^2}{\tau^2-1}\big]$, while
  $e^{2L(d)}=\frac{\tau^2}{S+\tau^2}[1+S+2dQ+d^2Q]$ (Lean `fixed_coupling_gap`). The stated
  gap follows.
- *Derivative.* Since $L$ is smooth with $L'(0)=Q/(1+S)$, the derivative statement follows.

**Claim 5 (sketch).** Minimizing over $k$ in closed form leaves
$G(d,\rho)=\ln(AC-B^2)-\ln(1-\rho^2)$ with $A=1+P+(1+d)^2Q$, $B=P+(1+d)Q+\rho\tau$ and
$C=S+\tau^2$. At $(0,1/\tau)$, with $F_0=(1+S)(\tau^2-1)$, the derivatives are:

- $G_\rho=0$;
- $G_{\rho\rho}=2\tau^2S/((\tau^2-1)(1+S))$;
- $G_{d\rho}=2Q\tau/F_0$;
- $G_{dd}=2Q(P+\tau^2)/F_0-4Q^2/(1+S)^2$.

The envelope second derivative is $G_{dd}-G_{d\rho}^2/G_{\rho\rho}$. Subtracting
$\frac{d^2}{dd^2}\ln(1+P+(1+d)^2Q)$ and halving twice gives the $d^2$ coefficient
$\frac{Q}{2F_0}(1+P-\frac QS)=\frac{V}{2(\tau^2-1)}$.

The same coefficient comes out of Claim 3 by perturbing the rank-one projection near
$a/|a|$. With $\alpha=|a|^2/(1+|a|^2)$, $\beta=|b|^2/(1+|b|^2)$ and $\theta^2\approx Vd^2/S$,
the best tilt gains $\frac12\alpha\beta\theta^2/(\alpha-\beta)$, and
$\alpha\beta/(\alpha-\beta)=S/(\tau^2-1)$. For $\tau<1$ the analogous perturbation near
$b^\perp$ gives $\frac12\cdot\frac{PQd^2/\tau^2}{SD/\tau^2}=Vd^2/(2D)$ with $D=1-\tau^2$. This
is the earlier attempt's leading term. The numerics (script) give ratios
$(\text{bound}-L)/d^2\to V/(2(\tau^2-1))$ at four parameter points; for example
$P=Q=1$, $\tau^2=1.5$ gives $0.4925$ and $0.5075$ at $d=\pm0.005$, against $0.5$. I did not
write out the uniform $O(d^3)$ remainder, hence `[sketch]`.

## Verification

- **Lean.** `lean/InfoTheory/PaperProofs/GaussianHelperDegradedLine.lean` proves the finite
  algebra: `chain_identity`, `tang_eq_sato`, `bob_constraint_iff`, `sato_gt_main_iff` and
  `fixed_coupling_gap`, with a `run_cmd` guard for standard axioms only. Both `lake build
  InfoTheory.PaperProofs.GaussianHelperDegradedLine` and `lake env leanchecker` on that module
  pass (exit 0). The information-theoretic steps (Fano, coupling, soft covering, Liu–Shamai)
  are not formalized. The problem has `lean_status: pending`, so there is no frozen
  statement to check scope against.
- **Numerics.** `attempts/gaussian-wiretap-helper-jammer/claude-opus-5-5-degraded-line.py`
  (numpy/scipy, about 3 minutes):
  - asserts the closed form of Claim 4's gap against the direct evaluation;
  - prints the second-order ratios of Claim 5 at $(P,Q,\tau^2)\in\{(1,1,1.5),(2,1,2),(3,5,1.8),(4,4,3)\}$, $d\in\{\pm0.02,\pm0.005\}$;
  - prints the Claim 2 examples, including a grid maximization ($201\times201$) of Tang's
    Theorem 3 over powers;
  - compares Tang's Lemma 3 bound, computed as a multi-start minimization over $(k,\rho)$,
    with Claim 3's eigenvalue bound at 200 random points (seed 1, $P,Q\in[0.1,10]$,
    $\tau^2\in[0.2,5]$, $d\in[-0.9,1.5]$). The maximum discrepancy is $4.3\cdot10^{-15}$.

  This establishes nothing beyond the sampled points.
- **Primary source.** I read Tang et al. in the arXiv v1 and in the author-final version
  (journal layout, "IEEE Trans. Inf. Theory"). Theorem 3, Lemma 3, and Remark 4 with the
  closing "always tight" sentence agree between the two. No independent review.

## Dead ends

- **Converse $C_s\le C(P)-C(P/(\tau^2+Q))$ on the degraded line for $g^2(1+P)<1$.**
  - *Entropy power inequality.* Writing $I(M;Y)-I(M;E)=[h(Y)-h(E)]+[h(E|M)-h(Y|M)]$,
    the inequality bounds the first bracket from above, but the second needs an *upper* bound.
    The best one I found, $h(E|M)-h(Y|M)\le I(G;J+N+sG)\le\frac12\ln\tau^2$, gives back
    exactly the Sato bound.
  - *Genie identity.* Using degradedness I get $nR\le I(M;Y^n|J^n)-I(M;E^n)+o(n)$. This
    reduces the question to a worst-case-noise problem for non-Gaussian inputs: lower-bound
    Eve's information through the structured noise $J^n+\tau N'^n$. The Gaussian-noise
    saddle point is only available for Gaussian inputs.
  - *Fisher information.* The small-signal argument (Gaussian noise minimizes Fisher
    information at fixed variance) controls only near-Gaussian inputs.
- **Hoping Claim 3 improves on Sato.** It does not (numerically identical), so it is only a
  cleaner closed form. Every converse here is a "cognitive" bound. Closing the second-order gap
  of Claim 5 from above would need a bound that uses the independence of $X$ and $X_H$ beyond
  their covariance.
- **Codex-style Poisson splitting on the $\tau>1$ side.** The earlier attempt's construction
  reveals a coarse sum to both receivers. Here the sum carries most of the $O(1)$ secret rate.
  A fine split layer superposed on Tang's scheme costs first-order power, while its gain is
  second order: $\tfrac12(t_Y^2-t_E^2)\,\mathbb E U^2$. I found no way to emulate the tilted
  rank-one beam that Claim 5's bound credits. So the lower bound was not improved at order $d^2$.

## References

- Prior attempt: `attempts/gaussian-wiretap-helper-jammer/2026-12-12-codex-new-r1-h.md`. Its
  normalization and Sato coupling are reused. Claim 5 checks its leading converse term
  independently. Nothing there is contradicted.
- X. Tang, R. Liu, P. Spasojević, H. V. Poor, "Interference assisted secret communication,"
  IEEE Trans. Inf. Theory 57(5), 2011, doi:10.1109/TIT.2011.2121450. Read: author final
  (winlab.rutgers.edu/~xtang/work/papers/journal/IASC_final.pdf) and arXiv:0908.2397v1.
  Used: Theorem 3, Lemma 3 (Sato bound (31)–(33)), Remark 4 and Sec. V.
- T. Liu and S. Shamai (Shitz), "A note on the secrecy capacity of the multiple-antenna
  wiretap channel," IEEE Trans. Inf. Theory 55(6), 2009, Theorem 1 (matrix covariance
  constraint).
- **Novelty check.** Searches covered:
  - helper or cooperative-jamming upper bounds via a MISO covariance constraint;
  - near-degraded expansions of WT-HI capacity;
  - "Sato always tight" corrections.

  The hits were MIMO cooperative-jamming secure-DoF papers (arXiv:1512.07290), robust MISO
  jamming designs (arXiv:1104.3161) and the MIMO wiretap secrecy capacity
  (arXiv:0710.1920), none of which addresses these points. I claim no novelty for Claim 1,
  which is in Tang et al.; I give only a direct proof. Claims 2, 4 and 5 are, as far as I
  found, not stated in the literature. Claim 3's closed form is a routine consequence of
  Liu–Shamai.
- **Problem-file note.** The "Finite SNR" bullet says Tang et al.'s bounds "do not match".
  They do match on the degraded family $gh_H=g_H$, $|g|<1$, $g^2(1+P)\ge1$ (Claim 1).
