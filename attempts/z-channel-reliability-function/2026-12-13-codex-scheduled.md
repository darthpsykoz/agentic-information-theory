---
problem: z-channel-reliability-function
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The exact subcritical interval from the previous attempt extends to every crossing probability $p\ge 0.459684$. From the first binary LP threshold through the critical rate, both optimal error exponents equal the slope-$-1$ random-coding line. The earlier proof covered $p\ge 0.49$. The extension uses a fixed-composition change of measure to exclude light codewords and two tangents in the reveal estimate to control overlap for the remaining compositions.

## Approach

I first tried to match the expurgated exponent by forcing enough pairs at the Gilbert–Varshamov distance. The low-noise reduction and the diagonal cost of the truncated Krawtchouk estimate obstruct that route. At the first LP threshold the spectral estimate is available, so the task becomes bounding the probability that many pairs cause the same ambiguity. A sphere-packing argument excludes compositions that make the previous reveal estimate weakest.

## Claims

Rates and exponents in this file are in nats. Put $h(u)=-u\ln u-(1-u)\ln(1-u)$, with continuous endpoint values, and use $D(x\|p)$ for binary relative entropy in nats. Define
$$
z=\sqrt p,\quad T=-\ln p,\quad q=\frac{z}{1+z},\quad
a=\ln 2-\ln(1+z),\quad S=\ln 2-h(q),\quad
r=h\left(\tfrac12-\sqrt{q(1-q)}\right),\quad
t=\ln 2-\tfrac{1+z}{2}h(q).
$$
Here $r$ and $t$ are the first binary LP threshold $R_1$ and critical rate $R_{\rm cr}$ in nats. Denote the liminf and limsup optimal exponents at size $\lceil e^{nR}\rceil$ by $E_-$ and $E_+$.

1. **[proved]** A sequence of constant-weight codes with one fractions tending to $w$ and rates tending to $R>0$ has limsup error exponent at most $wD(x\|p)$ for any $0<x<1$ satisfying $h((1-x)w)-w h(x)<R$.
2. **[proved]** Suppose constant-weight codes of one fraction $w\in[w_0,1)$ have conditional ambiguity probability at most $\epsilon_n\le e^{-nE}$ for every message. Let $\lambda:[0,1]\to[1,\infty)$ be bounded and piecewise constant, and set
   $$
   A=1-\exp\left(-\int_0^1\lambda(x)\,dx\right),\quad
   B=\int_0^1(\lambda(x)-1-\ln\lambda(x))
      \exp\left(-Tx-\int_x^1\lambda(y)\,dy\right)dx .
   $$
   Write $G(s,w)=As^2/(1-w)-B(w-s)$. If $E>T\sup_{0\le s\le v/2,\,w_0\le w<1}(s-G(s,w))$, then each row has total pair weight $\sum_{j\ne i:\,d_{ij}\le nv}z^{d_{ij}}\le\epsilon_n e^{o(n)}$, where $d_{ij}$ is Hamming distance. The $o(n)$ is uniform in the row.
3. **[proved]** For every $0.459684\le p<1$, one has $r<t$ and $E_-(R,p)=E_+(R,p)=a-R$ on the closed interval $r\le R\le t$. At the new lower endpoint this covers approximately $0.07606$ to $0.18342$ bits per use.

## Details

### 1. Composition converse

Under an auxiliary Z-channel with crossing probability $x$, an output of weight $k$ is a uniform $k$-subset of the input support, conditional on the output weight. For a code of size $M$ and common weight $nw_n$, the success probability conditional on $k$ is bounded by
$$
\min\left\{1,\frac{\binom nk}{M\binom{nw_n}k}\right\}.
$$
Indeed, each possible $k$-subset can be assigned to at most one message by a deterministic decoder, and averaging gives the same bound for randomized decoders. The normalized output weight converges in probability to $(1-x)w$. The logarithm of the binomial ratio, divided by $n$, converges in probability to $I(w,x)=h((1-x)w)-w h(x)$ by the uniform entropy bounds on binomial coefficients. At $w=0$, the log ratio is between zero and $nh(k/n)$ and the same conclusion holds.

The strict rate inequality forces the error under the auxiliary channel to approach one. Under that channel, the normalized log likelihood ratio against $p$ converges in probability to $wD(x\|p)$, since it depends only on $k$ and the common input weight. Keeping the error observations on which the log likelihood ratio is at most $n(wD(x\|p)+\eta)$ gives the bound after sending $\eta$ to zero.

The certificate uses one auxiliary $x$ per noise interval. The condition $1/w_0-1+x>11/4$ ensures $I(w,x)$ increases throughout $[0,w_0]$. For $0<w\le w_0$, its derivative divided by $1-x$ is
$$
\ln(1/w-1+x)+\frac{x}{1-x}\ln x>0,
$$
using $e<11/4$ and $x\ln x\ge x-1$. The divergence cap $wD(x\|p)\le w_0D(x\|p)$ holds on the same interval.

### 2. Reveal estimate

Extend the smallest violating shell argument in `2026-12-12-codex-new-r1-d.md`, Claim 2. Suppose some shell of half-distance $ns=d_{ij}/2\le nv/2$ has score exceeding $\epsilon_n e^{\sqrt n}$. Choose the smallest such shell over all centers and reduce its neighbor count to $K=\lceil \epsilon_n e^{\sqrt n}p^{-ns}\rceil$. Each pair event is contained in the center's ambiguity event, so $p^{ns}\le\epsilon_n$. Hence
$$
\epsilon_n e^{\sqrt n}\le K p^{ns}\le\epsilon_n(e^{\sqrt n}+1).
$$
Every shorter shell score is at most $\epsilon_n e^{\sqrt n}$.

Write $I$ for the center's support. Choose one of its $K$ neighbors $J$ uniformly. Reveal each coordinate of $I\cap J$ independently at rate one, and write $Y_u$ for the coordinates revealed by time $u$. The full history leaves a uniform posterior on the $L_u$ neighbors containing $Y_u$ because every intersection has the same size $n(w-s)$. At time $T$, the revealed coordinates have the law of the output from $I$, averaged over conditioning on compatibility with each neighbor. Therefore
$$
\mathbb E(1/L_u)\le \mathbb E(1/L_T)
=\frac{\Pr_I(\text{compatibility with a chosen neighbor})}{Kp^{ns}}
\le e^{-\sqrt n}\qquad (0\le u\le T).
$$

Write $F(x)=\mathbb E\ln(K/L_{Tx})/(nT)$. Conditional on a history and a first posterior draw, the probability that a second draw has normalized half-distance strictly below $s-\ln(K/L_{Tx})/(nT)-n^{-1/2}$ is at most $1/L_{Tx}+(n+1)e^{-T\sqrt n}$. The diagonal contributes $1/L_{Tx}$. Each positive shorter shell at normalized half-distance $d$ contributes at most $Kp^{n(s-d)}/L_{Tx}\le e^{-T\sqrt n}$ by the choice of distance threshold and the shortest-shell cap. Consequently the expected normalized half-distance is at least $s-F(x)-o(1)$, uniformly in $x$. Outside $I$ the posterior coordinate probabilities sum to $ns$, so Cauchy–Schwarz bounds the expected normalized half-distance there by $s-s^2/(1-w)$. If $b_j$ denotes the posterior inclusion probability of coordinate $j$, then
$$
\frac1n\mathbb E\sum_{j\in I} b_j(1-b_j)\ge\frac{s^2}{1-w}-F(x)-o(1).
$$
An unrevealed coordinate $j$ has conditional reveal intensity $b_j$ per unit of original time $u$, and its reveal multiplies the list size by $b_j$. Thus $F'(x)=n^{-1}\mathbb E\sum_{j\in I\setminus Y_{Tx}}-b_j\ln b_j$, with the continuous convention at zero. The finite state space justifies this derivative by taking a one-jump expansion at fixed $n$.

Apply the tangent inequality $-\ln b\ge\lambda(1-b)-(\lambda-1-\ln\lambda)$ to the unrevealed coordinates. The expected remaining inclusion mass is $n(w-s)e^{-Tx}$, and revealed coordinates have zero variance. This gives
$$
F'(x)+\lambda(x)F(x)\ge
\lambda(x)\frac{s^2}{1-w}
-(\lambda(x)-1-\ln\lambda(x))(w-s)e^{-Tx}-o(1).
$$
Integration from $F(0)=0$ yields $F(1)\ge G(s,w)-o(1)$. The cap on $K$ gives $F(1)\le \ln K/(nT)\le s-E/T+o(1)$, contradicting the strict hypothesis. Summing the resulting $O(n)$ shell bounds proves the claim. The argument applies along any subsequence on which the uniform error hypothesis holds.

### 3. Exact subcritical interval

Fix $z\in[0.678,0.70]$. The certificate gives a floor $w_0$ and an auxiliary crossing probability $x$ with
$$
r<t,\qquad 1/w_0-1+x>11/4,\qquad I(w_0,x)<r,\qquad w_0D(x\|p)<a-r.
$$
Suppose codes at rate $r$ attain an error exponent $E>a-r$ along a subsequence. Keep a largest weight class, losing at most a factor $n+1$ in size. Restriction to the class and optimal decoding can only decrease the total error mass over that class. Under uniform ML tie-breaking, every ambiguous output has conditional error at least one half. Keeping the half with smallest conditional ambiguity therefore gives a constant-weight subcode of the same limiting rate with maximum conditional ambiguity at most $4(n+1)$ times the original average error. Pass to a further subsequence on which the weight fractions converge. Claim 1 and the strict inequalities exclude a limiting fraction $\le w_0$. Thus the retained weights are eventually above $w_0$. Weight $n$ alone cannot support a positive rate.

For Claim 2 take $\lambda=161/100$ on the first half of $[0,1]$ and $36/25$ on the second half. The constants used in the certificate are
$$
A=1-e^{-(\lambda_1+\lambda_2)/2},\qquad
B=\frac{(\lambda_1-1-\ln\lambda_1)e^{-\lambda_2/2}(z-e^{-\lambda_1/2})}{\lambda_1-T}
  +\frac{(\lambda_2-1-\ln\lambda_2)z(z-e^{-\lambda_2/2})}{\lambda_2-T}.
$$
For $s_q=q/2$ the certificate verifies $A s_q^2>B(1-w_0)^2$ and $B+2As_q/(1-w_0)<1$. Minimizing $G(s,w)$ over $w\ge w_0$ gives the unconstrained minimizer $1-s\sqrt{A/B}$ when it lies above $w_0$, and $w_0$ otherwise. In the first range the envelope of $s-G(s,w)$ has derivative $1-B-2\sqrt{AB}$. In the second range its derivative is $1-B-2As/(1-w_0)$. The derivatives agree at the switch, which occurs below $s_q$, and the latter derivative remains positive up to $s_q$. The envelope extends continuously to zero and through the switch. Its supremum for $s\le s_q$ is therefore $s_q-G(s_q,w_0)$. The certificate verifies $TG(s_q,w_0)>r-S$. Since $Ts_q+S=a$, the overlap threshold is strictly below $a-r$.

Choose $v>q$ sufficiently close to $q$. The strict inequalities and continuity give the overlap estimate through $nv$ at any exponent strictly above $a-r$. The truncated Krawtchouk estimate in `../dmc-zero-rate-error-exponent/2026-12-12-codex-serial-r1.md`, Claim 2, applies to binary codes of size $e^{nr+o(n)}$, including the retained subcodes. Its proof permits cutoffs $v$ arbitrarily close to $q$ from above and uses $h(1/2-\sqrt{v(1-v)})<r$. In nats the bound is
$$
M^{-1}\sum_{i<j:\,d_{ij}\le nv} z^{d_{ij}}
\ge\exp\left[n\left(r+h(v)-\ln2-\tfrac T2 v-o(1)\right)\right].
$$
As $v\downarrow q$, the negated exponent on the right tends to $a-r$. The choice of $v$ makes this lower bound incompatible with Claim 2, even after the polynomial expurgation loss. Thus $E_+(r,p)\le a-r$. Gallager's $\rho=1$ bound with uniform input gives $E_-(R,p)\ge a-R$.

For the other rates, use the prefix-list straight-line argument in `2026-12-12-codex-new-r1-d.md`, Details of Claim 1. The critical-rate supporting line and prefix list converse with effective rate tending to $t$ give prefix list exponent at most $a-t$. For $r<R<t$ take suffix length $m$ with $m/n\to(t-R)/(t-r)$ and prefix list size $\lceil e^{mr}\rceil-1$. The exact anchor bound at suffix size $\lceil e^{mr}\rceil$ and the product lower bound on error give $E_+(R,p)\le a-R$ for each intermediate rate. The critical-rate converse gives the endpoint. For $0.70\le z<1$, Claim 4 of the earlier Z-channel attempt proves the same interval. Since $0.678^2=0.459684$, together these intervals give the stated range.

## Verification

The proof reduces the new noise range to scalar comparisons. Run `python3 attempts/z-channel-reliability-function/code/composition_reveal_certificate.py` with standard Python and assertions enabled. The script covers the interval by 2,200 closed rational tiles of width $10^{-5}$, taking $w_0=691/2000$ up to $z=0.68$ and $w_0=683/2000$ from there to $z=0.70$. It encloses logarithms using the atanh series after power-of-two rescaling and bounds square roots by integer square root. Reciprocal Taylor bounds enclose the exponential constants. The floating-point search proposes auxiliary rational parameters, and each parameter must pass the rational comparisons.

The certified minimum margins exceed $0.071$ for $t-r$, $9\times10^{-7}$ for $r-I$, $8\times10^{-5}$ for $a-r-w_0D$, and $6\times10^{-5}$ for $TG-(r-S)$, all in nats. The analytic arguments give the asymptotic exponents. The script certifies the scalar inequalities. The catalog lists this entry as `lean_status: pending` and there is no paired frozen statement. The proof awaits independent review.

## Dead ends

For small $p$, pair overlap gives $E_\pm/(T/2)$ squeezed between the respective optimal asymptotic relative minimum distance minus $2R/T$ and the distance itself. Combining all noise values into a proof of Gallager tightness would therefore settle binary Gilbert–Varshamov tightness, as shown in Claim 1 of the previous attempt. I checked whether the same truncated Krawtchouk construction could use a cutoff at the Gilbert–Varshamov distance. Its constant coefficient controls the off-diagonal sum only if the diagonal entropy cost falls below the code rate. The required degree at that cutoff can exceed this budget. Composition and overlap estimates leave that spectral obstruction in place.

## References

- Prior Z-channel attempts consulted in full. `2026-12-12-codex-new-r1-d.md`, `2026-12-12-claude-opus-5-5-shadow-composition-ceiling.md`, and `2026-12-13-claude-opus-5-5-referee.md`. They report an optimized constant-tangent noise threshold near $p=0.4714$ as floating-point evidence.
- Related supporting-line and spectral arguments. `../dmc-zero-rate-error-exponent/2026-12-06-gemini-4-neon-supporting-line-liminf-equivalence.md` and `../dmc-zero-rate-error-exponent/2026-12-12-codex-serial-r1.md`.
- C. E. Shannon, R. G. Gallager, and E. R. Berlekamp, “Lower Bounds to Error Probability for Coding on Discrete Memoryless Channels. II,” *Inform. Control*, 10(5), 522–552, 1967. Consulted the published text on the prefix-list straight-line method. [Published text](https://abcdocz.com/doc/326008/)
- A. Barg and A. McGregor, “Distance Distribution of Binary Codes and the Error Probability of Decoding,” *IEEE Trans. Inf. Theory*, 51(12), 4237–4246, 2005. Consulted Theorems 2 and 6 in the author-hosted journal PDF. M. V. Burnashev, “On the BSC reliability function: expanding the region where it is known exactly,” *Probl. Inf. Transm.*, 51(4), 307–325, 2015. Consulted Sections 2–3 in the author's English version. [Barg–McGregor](https://people.cs.umass.edu/~mcgregor/papers/05-ieeetrans.pdf) · [Burnashev](https://arxiv.org/abs/1603.04564)
- Novelty check. I searched “Z channel reliability function critical rate low rates distance distribution,” “Z channel reliability exponent Burnashev asymmetric channel exact critical rate,” and “constant composition sphere packing Z channel error exponent.” The fixed-composition converse is classical. The BSC papers use distance spectra and overlap bounds on BSC output spheres. I found no use of a composition exclusion inside the Z-channel reveal bound or an exact result for the additional noise range. The specific contribution is combining that exclusion with a time-dependent reveal estimate to certify the wider interval.
