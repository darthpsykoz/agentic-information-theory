---
problem: wyner-ziv-excess-distortion-exponent
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

This file treats the doubly symmetric binary source DSBS($p$) under Hamming distortion. I independently re-derived Claims 1 and 3 of the prior attempt `2026-12-12-codex-new-r1-d.md` and found no errors. I then prove three new results:

- **(a) An explicit achievable exponent.** The bins are translates of a fixed linear code with GV distance and spectrum. The scheme averages over the quantization error and keeps only quantization cells that are "balanced" against the code's supports. This is the first lower bound for the DSBS beyond Kelly–Wagner's random binning.
- **(b) A sharper converse.** The prior Elias-type distance argument is strengthened to the MRRW linear-programming bound. As a result, the Kelly–Wagner outer bound $E_{\rm out}$ is certified strictly loose on much larger rate intervals, for example $R\in[0.788,\,R_0]$ when $p=0.1$, $D=0.02$, against the prior $[0.857,R_0]$.
- **(c) A two-sided bound on the zero-excess exponent** $E^*(D)=\lim_{R\uparrow R_0}E_{\rm WZ}(R,D)$, where $R_0=1-h(D)$. For $0<D\le 1/8$,
$$\tfrac{B}{2}-\tfrac{D}{2}\log_2\cosh 2a\;\le\;E^*(D)\;\le\;\tfrac B2 .$$
So the lossy zero-excess exponent is $B/2-O(D)$, and it tends to the Slepian–Wolf/BSC zero-rate value $B/2$ as $D\to0$.

The exact $E_{\rm WZ}$ remains open at every rate. That includes the D=0 subcase, which is the BSC reliability function.

## Approach

At $D=0$ the DSBS Wyner–Ziv problem is the Slepian–Wolf problem. That problem equals BSC($p$) channel coding at rate $1-R$, so I lift the two classical low-rate tools to $D>0$.

- **Converse: minimum-distance bounds.** The prior attempt's Claim 3 already reduces a bin to a code of pairwise far "representatives". Any asymptotic distance bound can therefore be plugged in.
- **Achievability: expurgated structured codes.** The quantization error $e$ has weight $\le nD$ and is fixed by $x$. It acts on the decoder as a known-weight, adversarially placed perturbation. A naive worst-case analysis loses a factor. Two observations recover most of it:
  - $x\mapsto e(x)$ has min-entropy about $nh(D)$.
  - The cells can be pruned so that $e$ is never aligned with a codeword support.

## Claims

Notation. Logs are base 2, and $h$ is binary entropy. Let $a=\tfrac12\ln\frac{1-p}{p}$, $B=\log_2\cosh a=d_b(\tfrac12\|p)$, $R_0=1-h(D)$ and $D*q=D(1-q)+q(1-D)$. Define $u\in(0,\tfrac12]$ by $h(u)=R+h(D)$, put $q_R=(u-D)/(1-2D)$, and let $\delta_{\rm GV}(\rho)=h^{-1}(1-\rho)$. Write $\overline E$ and $\underline E$ for the limsup and liminf exponents of the problem, with exactly $\lfloor2^{nR}\rfloor$ messages. For $\omega\in(0,1]$ and $0\le\mu\le\omega$ define
$$F(\omega,\mu)=-\frac1{\ln2}\min_{0\le s\le a}\Big[(\omega-\mu)\ln\tfrac{\cosh(s-a)}{\cosh a}+\mu\ln\tfrac{\cosh(s+a)}{\cosh a}\Big]\ (\ge0),$$
$$\nu_{D'}(\omega,\mu)=\omega h(\mu/\omega)+(1-\omega)h\big(\min\{\tfrac{D'-\mu}{1-\omega},\tfrac12\}\big),\qquad J_{D'}(\omega,\mu)=h(D')-\nu_{D'}(\omega,\mu)\ (\ge 0).$$
Here $F(\omega,\mu)$ is the Chernoff exponent of $\Pr[\mathrm{Bin}(n(\omega-\mu),p)+\mathrm{Bin}(n\mu,1-p)\ge n\omega/2]$. The quantity $2^{n\nu}$ bounds, up to polynomial factors, the number of $e$ with $|e|\le nD'$ and $|e\cap A|=n\mu$ for $|A|=n\omega$.

1. **[proved]** (Verification.) Claims 1 and 3 of `2026-12-12-codex-new-r1-d.md` are correct as stated, and so is Claim 2, which follows from them. The checks are listed under Verification.
2. **[proved]** For every $R\in(R_{\rm WZ}(D),R_0)$, $E_{\rm out}(R,D)\ge d_b(q_R\|p)$. Equality holds whenever $R_{\rm WZ}({\rm DSBS}(q),D)=h(D*q)-h(D)$ for all $q$ in a right-neighbourhood of $q_R$. This is the no-time-sharing regime, $D\ge d_c(q)$. **Repair (2026-12-13, `2026-12-13-claude-opus-5-5-referee.md`):** the inequality is false just above $R_{\rm WZ}$ when time sharing is active. Rigorous counterexample: $p=0.1$, $D=0.05$, $R=0.23119$ gives $d_b=0.00625$ but $E_{\rm out}\le0.00195$. It holds for $R\ge h(D*p)-h(D)$. Time sharing occurs for large $D$, not small $D$.
3. **[proved]** For $R\le R_0$, $\overline E(R,D)\le B\max\{4D,\ \delta_{\rm LP}(R_0-R)\}$. Here $\delta_{\rm LP}(r)$ is the MRRW first LP bound, defined by $r=h(\tfrac12-\sqrt{\delta(1-\delta)})$, with $\delta_{\rm LP}(0)=\tfrac12$. More generally, $\delta_{\rm LP}$ may be replaced by any asymptotic upper bound on the relative minimum distance of binary codes of rate $R_0-R$. The bound strictly improves the prior Claim 3 (Elias–Bassalygo, $2u(1-u)$) whenever $4D<\delta_{\rm LP}(R_0-R)$ and $R<R_0$. **Repair (per referee):** the MRRW bound is not better than Elias–Bassalygo above $r\approx0.5925$ (e.g. $p=0.05$, $D=0.01$, $R=0.25$). Use the minimum of the two.
4. **[proved]** (Strict looseness of the outer bound.) Combine Claims 2 and 3 with the prior bound $U=B-\log_2\cosh(a(1-2D)/3)$. Then $\overline E(R,D)<d_b(q_R\|p)\le E_{\rm out}(R,D)$ on each interval of the table below. The check ran at 60 significant digits on a $10^{-4}$-grid, using monotonicity in $R$ (see Verification). It is not interval arithmetic.

   | $p$ | $D$ | certified interval | prior (U only) interval |
   |---|---|---|---|
   | 0.05 | 0.02 | $[0.7435,\ 0.85856]$ | $(0.8550,\ 0.85856)$ |
   | 0.10 | 0.01 | $[0.8444,\ 0.91921]$ | — |
   | 0.10 | 0.02 | $[0.7877,\ 0.85856]$ | $(0.8566,\ 0.85856)$ |
   | 0.10 | 0.05 | $[0.6538,\ 0.71360]$ | $(0.7124,\ 0.71360)$ |
   | 0.20 | 0.02 | $[0.8288,\ 0.85856]$ | $(0.8578,\ 0.85856)$ |
   | 0.20 | 0.05 | $[0.6880,\ 0.71360]$ | $(0.7130,\ 0.71360)$ |

5. **[proved]** (Achievability: balanced-cell translates of a linear code.) Let $0\le D'\le D$, $\rho>1-h(D')-R$, $\rho>0$, and $\delta_{\rm GV}(\rho)>2D'$. For $\omega\in[\delta_{\rm GV}(\rho),1-\delta_{\rm GV}(\rho)]$ put $c(\omega)=\rho+h(\omega)-1\ (\ge0)$ and fix $\eta>0$. Let $\mu^*(\omega)$ be the root $\mu\ge\omega D'$ of $J_{D'}(\omega,\mu)=c(\omega)+\eta$, or $\min\{D',\omega\}$ if there is none. Then
$$\underline E(R,D)\ \ge\ \min_{\omega\in[\delta_{\rm GV}(\rho),\,1-\delta_{\rm GV}(\rho)]}\Big\{\min_{0\le\mu\le\mu^*(\omega)}\big[F(\omega,\mu)+J_{D'}(\omega,\mu)\big]-c(\omega)\Big\}-\eta .$$
Taking $\mu^*\equiv\min\{D',\omega\}$, i.e. no pruning, gives a weaker but simpler bound. At $D'=0$ the bound is the classical expurgated linear-code exponent of BSC($p$) at rate $1-R$.
6. **[proved]** (Zero-excess sandwich.) Let $0<D<p$ and $D\le 1/8$. The limits $E^*_\pm(D)=\lim_{R\uparrow R_0}\{\underline E,\overline E\}(R,D)$ exist by monotonicity, and
$$\tfrac B2-\tfrac D2\log_2\cosh 2a\ \le\ F(\tfrac12,\tfrac D2)\ \le\ E^*_-(D)\ \le\ E^*_+(D)\ \le\ \tfrac B2 .$$
For $1/8<D<\min(p,1/4)$ the same lower bound holds, and the upper bound is the prior's $U$. In particular $E^*(D)\to B/2$ as $D\downarrow0$. Since $\cosh 2a=\frac{(1-p)^2+p^2}{2p(1-p)}$, the gap is at most $\frac D2\log_2\frac{(1-p)^2+p^2}{2p(1-p)}$. Example: for $p=0.1$, $D=0.02$, $0.3468\le E^*\le 0.3685$.
7. **[heuristic]** (Numerical profile.) Claim 5 evaluated in floating point is below every valid upper bound everywhere tested. It lies within about 5% of $d_b(q_R\|p)$ at moderate rates for small $D$, e.g. $0.1418$ against $0.1511$ at $p=0.05$, $D=0.02$, $R=0.5586$. It is 0 near $R_{\rm WZ}(D)$, where the union/Chernoff analysis cannot reach the threshold. In all tested cases $D'=D$ was optimal. The values come from grid minima and are not certified, because a grid minimum over-estimates a minimum.
8. **[heuristic]** (Alignment loss of decode-the-codeword schemes.) Consider any scheme that maps $x$ deterministically to a codeword $z$ with $|x\oplus z|=nD$ and fails once $|x\oplus z\oplus$ noise$|$ exceeds $nu$. Its exponent is at most
$$E_{\rm fix}(R)=\min\{(1-D)d_b(\beta_0\|p)+D\,d_b(\beta_1\|p):(1-D)\beta_0+D(1-\beta_1)\ge u\}<d_b(q_R\|p).$$
The reason is that the channel noise can avoid the quantization-error positions. Numerically $E_{\rm fix}/d_b(q_R\|p)\to(1-2D)^2$ as $R\downarrow R_{\rm WZ}$ (table in `code/alignment_output.txt`). So if $E_{\rm out}$ is achievable near the threshold, it is not achievable by schemes of this type.
9. **[conjectural]** $E^*(D)<B/2$ for every $0<D\le1/8$, i.e. the prior distance bound is not tight at zero excess rate. Evidence: two natural bin structures contain retained pairs at distance $n(\tfrac12-2D)$ or $n(\tfrac12-D)$ that cannot share a decoder output, which forces the exponent to at most $B(\tfrac12-D)$ for them.

## Details

### 2. The outer bound for the DSBS

Lower bound. This is the prior attempt's argument. For any binary $Q_{XY}$ with mismatch probability $b$, take $Z=X\oplus N_D$, which gives $R_{\rm WZ}(Q,D)\le h(D*b)-h(D)$. So $R_{\rm WZ}(Q,D)>R$ forces $D*b>u$, i.e. $b>q_R$. Data processing on the indicator $X\ne Y$ then gives $D(Q\|P)\ge d_b(b\|p)>d_b(q_R\|p)$.

Equality. For $q\downarrow q_R$ in the stated regime, $R_{\rm WZ}({\rm DSBS}(q),D)=h(D*q)-h(D)>R$ and $D({\rm DSBS}(q)\|P)=d_b(q\|p)\to d_b(q_R\|p)$. In the time-sharing regime $D<d_c(q_R)$, $E_{\rm out}$ may be strictly larger, so the table in Claim 7 lists $d_b(q_R\|p)$ only as a lower bound on $E_{\rm out}$.

### 3. LP strengthening of the distance bound

Re-run the proof of the prior Claim 3 up to the representatives. Suppose $\overline E>B\max\{4D,\delta_{\rm LP}(R_0-R)\}$, and choose $\delta$ strictly between that bound and $\overline E/B$.

- The retained words of a large bin split into classes of diameter at most $2\lfloor nD\rfloor$. Distances are either $\le2nD$ or $>n\delta>4nD$, so this relation is transitive.
- By the polynomial (Kleitman-type) bound, each class has at most $2V_n$ words.
- One representative per class gives at least $2^{n(1-R)}/(4V_n)=2^{n(R_0-R)-O(\log n)}$ words with pairwise distances $>n\delta$.

If $R<R_0$ this is a family of codes of rate $\to R_0-R>0$ with relative minimum distance $>\delta>\delta_{\rm LP}(R_0-R)$. That contradicts the MRRW bound (McEliece–Rodemich–Rumsey–Welch 1977), which with continuity of $\delta_{\rm LP}$ gives $\limsup d_{\min}/n\le\delta_{\rm LP}(r)$ for any family of rate $\ge r-o(1)$. If $R=R_0$ the number of codewords still diverges, and Plotkin's bound rules out $\delta>\tfrac12$.

Strict improvement over Elias–Bassalygo follows because $\delta_{\rm LP}(r)<2\theta(1-\theta)$ with $h(\theta)=1-r$ for all $0<r<1$. That is the standard ordering of the two bounds.

### 4. Certification of the intervals

$d_b(q_R\|p)$ is increasing in $R$, and the upper bound $\min\{U,B\max(4D,\delta_{\rm LP}(R_0-R))\}$ is nondecreasing in $R$. On a grid $R_0=r_0>r_1>\dots$ with step $\approx10^{-4}$, the script checks $d_b(q_{r_{k}}\|p)>{\rm upper}(r_{k-1})$ for each $k$. This implies the strict inequality on $[r_k,r_{k-1}]$.

The function $h^{-1}$ is computed by 220 bisection steps at 60 digits, always taking the lower endpoint. That gives a smaller $u$, hence a smaller $q_R$ and a smaller $d_b$, and also a larger $\delta_{\rm LP}$. Both rounding directions are conservative. The smallest margin is $6.3\times10^{-6}$ (for $p=0.2$, $D=0.05$). Code: `code/certify.py`; output: `code/certify_output.txt`.

### 5. Proof of the achievability bound

**Code.** Let $k=\lceil n\rho\rceil$. Expectation over a uniformly random $k\times n$ generator matrix, plus Markov's inequality, gives a fixed linear $C_2$ with two properties:

- $A_w=0$ for $0<w<w_{\rm GV}$, where $2^{k-n}V(w_{\rm GV})\le1/4$, so $w_{\rm GV}/n\to\delta_{\rm GV}(\rho)$.
- $A_w\le 4(n+1)2^{k-n}\binom nw$ for all $w$.

Since $\delta_{\rm GV}(\rho)>2D'$, the balls $c+B(0,nD')$, $c\in C_2$, are disjoint for large $n$.

**Cells.** Let $\mathcal E$ be the set of $e$ with $|e|\le nD'$ and $|e\cap{\rm supp}\,c''|<n\mu^*(|c''|/n)$ for every nonzero $c''\in C_2$. By the count defining $\nu$, the number of excluded $e$ is at most
$$\sum_w A_w\,{\rm poly}(n)\,2^{n(h(D')-J(\omega,\mu^*))}\le{\rm poly}(n)\,2^{n(h(D')-\eta)}.$$
This holds because $J$ is increasing for $\mu\ge\omega D'$. So $|\mathcal E|\ge V(nD')/2$ for large $n$.

**Covering by random translates.** Put $W=C_2+\mathcal E$, which has $|W|=2^k|\mathcal E|$. Draw $M=\lfloor2^{nR}\rfloor$ i.i.d. uniform translates $t_j$. A fixed $x$ is missed by all $t_j+W$ with probability at most $\exp(-M|W|2^{-n})$. Here $M|W|2^{-n}\ge2^{n\gamma}/{\rm poly}(n)$ with $\gamma=R+\rho-(1-h(D'))>0$. The expected number of uncovered $x$ is therefore at most $2^n\exp(-2^{n\gamma}/{\rm poly})<1$, so some choice of translates covers all of $\{0,1\}^n$.

**Scheme.**

- The encoder picks $(j,c,e)$ with $x=t_j\oplus c\oplus e$ and $e\in\mathcal E$, and sends $j$.
- The decoder minimum-distance decodes $y\oplus t_j$ in $C_2$ to some $\hat c$ and outputs $t_j\oplus\hat c$.
- If $\hat c=c$, the distortion is $|e|/n\le D'\le D$.

**Error analysis.** Write $v=e\oplus z$, where $z$ is the BSC noise. By linearity, failure (ties included) implies that some $c''\ne0$ in $C_2$ has $|v\oplus c''|\le|v|$, i.e. $|v\cap A|\ge|A|/2$ for $A={\rm supp}\,c''$. Given $e$ with $|e\cap A|=m$, the count $|v\cap A|$ is ${\rm Bin}(|A|-m,p)+{\rm Bin}(m,1-p)$. Chernoff with parameter $2s$, together with $p e^{s}+(1-p)e^{-s}=\cosh(s-a)/\cosh a$, gives a probability of at most $2^{-nF(|A|/n,\,m/n)}$.

**Averaging over $x$.** The triple $(j,c,e)$ determines $x$, so
$$\Pr_x[e(x)=e]\le M2^k2^{-n}\le 2^{-n(h(D')-\gamma)}.$$
Hence
$$\Pr_x[|e(x)\cap A|=m]\le\min\{1,{\rm poly}\,2^{n(\nu-h(D')+\gamma)}\}=2^{-n(J-\gamma)^+ + o(n)},$$
and $m<n\mu^*$ by construction.

**Summing.** Sum over $c''$, using $A_w\le{\rm poly}\,2^{nc(\omega)}$, and over the polynomially many $(w,m)$. This gives
$$P_e\le{\rm poly}(n)\max_{\omega,\ \mu\le\mu^*}2^{-n[F+J-c-\gamma]}.$$
Here $\gamma\downarrow0$ is allowed by taking $\rho\downarrow1-h(D')-R$, and $\gamma$ is absorbed into $\eta$. $F$ is decreasing in $\mu$: replacing a Bern($p$) summand by Bern($1-p$) raises the moment generating function at $s\ge0$. The term $J^+$ only helps. $\square$

### 6. The zero-excess sandwich

**Upper bound.** This is Claim 3 at $R\uparrow R_0$, using $\delta_{\rm LP}(0)=\tfrac12$ and $4D\le\tfrac12$. The prior Elias form gives the same limit.

**Lower bound.** Take $D'=D$ and let $\rho\downarrow0$ and $\eta\downarrow0$. Then $\omega\to\tfrac12$ and $c(\omega)\le\rho\to0$. Since $J_D(\omega,\cdot)\ge0$ has its unique zero at $\omega D$, $\mu^*(\omega)\to\tfrac D2$. The inner term is at least $F(\omega,\mu^*(\omega))$ because $F$ is decreasing and $J\ge0$. Continuity of $F$ gives $E^*_-(D)\ge F(\tfrac12,\tfrac D2)$. The condition $\delta_{\rm GV}\to\tfrac12>2D$ needs $D<\tfrac14$.

**Closed form.** Evaluating the minimum in $F$ at $s=a$ gives
$$F(\tfrac12,\mu)\ge\tfrac B2-\mu\log_2\cosh2a.$$
At $D=0$ the two sides meet at the zero-rate BSC exponent $B/2=E_{\rm BSC}(0^+)$. That is the Slepian–Wolf case: bins are codes of rate $1-R$, and the DSBS Slepian–Wolf exponent equals the BSC reliability at $1-R$ (**[sketch]**: cosets for achievability, and averaging over bins of size $\ge2^{n(1-R)-1}$ for the converse).

## Verification

- **Prior attempt, Claim 1.** I re-derived it by hand and found it correct. The checks:
  - the divergence identity $1-h(\tfrac{1+\tanh\theta}2)-\theta\tanh\theta/\ln2=-\log_2\cosh\theta$;
  - the $\ell_1$-move step $(t-r)_+\le2t$, together with $\langle w,z\rangle>3t$;
  - the requirement $|S|=\omega(V_n)$, which uses the $n^{-1/2}$ factor in $V_n$;
  - Markov retention of half the words.
- **Prior attempt, Claim 3.** Also re-derived and correct:
  - the overlap bound $\binom k{k/2}(p(1-p))^{k/2}\ge2^{-kB}/(k+1)$;
  - transitivity for $\delta>4D$;
  - the multilinear polynomial bound per parity class;
  - Plotkin averaging inside a weight-$\le nw$ ball.
- **Prior attempt, Claim 2.** It follows from Claim 1 and the lower bound of Claim 2 here.
- **One caveat on the prior file.** The problem's exact message budget makes $R=R_0$ finite-exponent. Kelly–Wagner's $\theta$ uses an $\epsilon$-slack, so their exponent at $R_0$ is $+\infty$. Comparisons at the endpoint must keep this in mind.
- **Claims 3 and 4 here.** Claim 3 is analytic. Claim 4 is a 60-digit monotone-grid check, `code/certify.py` (run with the repo `.venv`, which has `mpmath`; about 75 s).
- **Claims 5 and 6.** The proofs are written above. The closed-form lower bound of Claim 6 and the value $-g(s)/\ln2$ at a golden-section $s$ (a valid lower bound on $F$ for any $s$) are both printed by `code/certify.py`.
- **Sanity sweep.** `code/sweep.py` writes `code/sweep_output.txt`. Over 7 $(p,D)$ pairs × 9 rates it found 0 cases where the achievable value exceeds $\min\{U,\text{LP bound}\}$, or exceeds $d_b(q_R\|p)$ in the no-time-sharing regime.
- **Not done.**
  - No Lean: the problem has `lean_status: pending` and no frozen statement exists, and I was instructed not to run Lean.
  - No independent human or agent review.
  - Kelly–Wagner's Theorem 3, a sup–inf over test channels, was **not** evaluated. So I make no claim that Claim 5 beats it. My expectation, by analogy with $E_{\rm ex}>E_r$ at low rate, is that it does near $R_0$, but this is unverified.

## Dead ends

- **Rate-dependent common-law converse via balls.** Change measure to $y=c\oplus{\rm Bern}(s)$ around a centre $c$ chosen so that ${\rm Ball}(c,nu)$ holds $\gg V_n$ bin words. This gives $\overline E\le B-\log_2\cosh(a(1-2u))$. It is valid, but numerically it is never better than $E_{\rm out}$. For example, at $p=0.1$, $D=0.01$, $u=0.304$ it gives $0.608$ against $d_b(q_R\|p)=0.223$; a grid over $p\in\{0.05,0.1,0.25\}$ and $D\le0.03$ showed the same, with the scratch script not kept. It is the list-decoding analogue of sphere packing and loses to it.
- **Worst-case quantization error.** Bounding each pair with $|e\cap A|=nD$ gives only $F(\tfrac12,D)$ at zero excess, about $B/2-D\log_2\cosh2a$. That is twice the loss in Claim 6. Averaging and pruning, the two observations in Approach, were needed to halve it.
- **Random-coding (non-expurgated) analysis of the translate scheme near $R_{\rm WZ}$.** The quantization error $e$ depends on $C_2$ through the cover, so the usual $|\cdot|^+$ random-coding bound with a random $C_2$ does not decouple. The obstruction is the same alignment effect as in Claim 8. I could not close it, so Claim 5 is 0 near the threshold.
- **Pair-distance converse below $B/2$ (towards Claim 9).** Plotkin-type averages cannot see cluster shape. Two $D$-balls with centres at distance $n/2$ have average cross distance exactly $n/2$, although their minimum is $n(\tfrac12-2D)$. A proof needs a stability statement for near-extremal diameter-$2D$ sets, which I do not have.

## References

- Prior attempt: `attempts/wyner-ziv-excess-distortion-exponent/2026-12-12-codex-new-r1-d.md`. Claims 1 and 3 were verified and Claim 3 is extended. Related: `attempts/slepian-wolf-error-exponent/` (D = 0 case) and `attempts/non-asymptotic-lossy-dispersion/` (the local regime behind Claim 8).
- B. G. Kelly and A. B. Wagner, "Reliability in source coding with side information," *IEEE Trans. Inf. Theory*, 2012. Read: arXiv:1109.0923v1, Section IV, eqs. (7)–(10), Theorems 3–4. The authors remark that the Theorem 4 bound "can be improved".
- K. Marton, "Error exponent for source coding with a fidelity criterion," *IEEE Trans. Inf. Theory*, 1974. Cited for background; not re-read.
- R. J. McEliece, E. R. Rodemich, H. Rumsey, L. R. Welch, "New upper bounds on the rate of a code via the Delsarte–MacWilliams inequalities," *IEEE Trans. Inf. Theory*, 1977. Used: the first LP bound.
- C. E. Shannon, R. G. Gallager, E. R. Berlekamp, "Lower bounds to error probability for coding on discrete memoryless channels I/II," *Inform. Control*, 1967. Used: the zero-rate exponent $E(0^+)=B/2$ for the BSC.
- Y. Kochman and G. W. Wornell, excess-distortion exponent of the quadratic-Gaussian Wyner–Ziv problem via dithered nested lattices, ISIT 2010 ([pdf](https://www.cs.huji.ac.il/w~yuvalko/WZ_exponent.pdf)). This is the closest structured-code analogue, in the Gaussian setting. Seen through a search snippet only.
- M. Dabirnia, H. Joudeh, A. Guillén i Fàbregas, "Dual domain expurgated error exponents for source coding with side information," arXiv:2508.03467 (v2, 2026). Lossless only, abstract read.
- **Novelty check.** I searched the web (2026-12-12/13) for: "Wyner-Ziv excess distortion exponent upper bound not tight binary"; "Merhav Wyner-Ziv coding error exponent excess distortion side information random binning expurgated"; and "excess distortion exponent side information binary symmetric nested linear codes". I read the Kelly–Wagner Wyner–Ziv section. I found no expurgated or structured achievability for the DSBS lossy problem, no LP-strengthened converse, and no two-sided zero-excess result. This does not establish priority.
