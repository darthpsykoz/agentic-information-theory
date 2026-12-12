---
problem: multiterminal-source-coding
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

Earlier attempts studied the low-rate end $D\to\tfrac12$. This attempt studies the other
end, **high resolution** $D_1,D_2\to0$, for DSBS$(p)$ with Hamming distortions. Write
$r=(1-p)/p$, $L=\log_2 r$ and $\mathrm{SLB}=1+h(p)-h(D_1)-h(D_2)$, the centralized Shannon
lower bound, which is exact for small $D$.

- **BT side.** The Berger–Tung (BT) minimum sum rate is
  $\mathrm{SLB}+(1-2p)L\,(D_1+D_2)+o(D_1+D_2)$. The upper bound is proved; the matching
  lower bound is a detailed sketch, backed by a BT search.
- **Converse side.** Every converse we evaluated stays at $\mathrm{SLB}+o(D)$ (the
  Wagner–Anantharam bound was not evaluated):
  - the centralized bound;
  - the Courtade–Weissman log-loss bound plus Fano (proved: it is $\mathrm{SLB}+O(D^2)$);
  - the classical BT outer bound with short Markov chains (numerical: an explicit feasible
    point gives $\mathrm{SLB}+O(D^2)$).

So at high resolution, BT and every evaluated converse disagree already in the **first-order**
term. The gap is exactly the "MAP-Hamming versus log-loss" (Fano/Jensen) slack. This is
the same mechanism that `2026-11-26-gemini-4-neon.md` identified at low rate. The frozen
`Statement` is not resolved. Its truth would force a new converse whose first-order
high-resolution coefficient is positive.

## Approach

I first looked for a way to settle the statement directly. The low-rate route is recorded
as blocked:
- `2026-12-03-codex-attack-multiterminal-source.md` Claim 3: finite blocks cannot change
  the low-rate constant.
- `2026-12-08-claude-opus-5-5-uniform-sumrate-gap.md`: no seed for seed-and-perturb.

So I asked where else BT and the converses could be compared *sharply*. At $D=0$ BT is
tight (Slepian–Wolf). The natural next question is the first-order term in $D$. The key
tool is an exact identity that splits the sum rate into two parts beyond the SLB:
- two Fano slacks, $h(D_j)-H(X_j|U)$;
- a residual-dependence term $I(X_1;X_2|U)$.

The BT posterior is a two-spin Ising pair, which makes the Fano slack computable. The
converses, however, only see log-loss and therefore cannot detect it.

## Claims

Notation: $h$ is binary entropy in bits, $a*b=a+b-2ab$, $\sigma(x)=1/(1+e^{-x})$, and
$J=\tfrac12\ln r$, so that $1+\rho s_1s_2\propto e^{Js_1s_2}$ with $\rho=1-2p$.

1. **[proved]** *(Exact decomposition and Fano-slack inequality.)*
   - For any $U$, single-letter or $U=(M_1,M_2)$ with $n$-letter sources:
     $I(X_1X_2;U)=1+h(p)-H(X_1|U)-H(X_2|U)+I(X_1;X_2|U)$.
   - If a bit is decoded with posterior error probability $\pi(U)$ and $D=\mathbb E\pi$, then
     $$h(D)-\mathbb E\,h(\pi)\ \ge\ D\cdot \mathrm{KL}(Q_\pi\|P_U),\qquad Q_\pi(du)=\pi(u)P_U(du)/D .$$
   Consequently every scheme with MAP errors $\pi_1,\pi_2$ has
   $$\text{sum rate}\ \ge\ \mathrm{SLB}+D_1\mathrm{KL}(Q_{\pi_1}\|P)+D_2\mathrm{KL}(Q_{\pi_2}\|P)+I(X_1;X_2|U).$$
2. **[proved]** *(BT upper bound.)* For all $D_1,D_2\in[0,\tfrac12]$, independent BSC
   quantizers give
   $$R^{\rm BT}_{\rm sum}(D_1,D_2)\le 1+h(p*D_1*D_2)-h(D_1)-h(D_2)\le \mathrm{SLB}+(1-2p)L\,(D_1+D_2).$$
3. **[sketch]** *(BT lower bound: first-order coefficient.)* As $\max(D_1,D_2)\to0$,
   $$R^{\rm BT}_{\rm sum}(D_1,D_2)\ \ge\ \mathrm{SLB}+(1-2p)L\,(D_1+D_2)\,(1-o(1)).$$
   This covers every finite auxiliary alphabet and time-sharing. With Claim 2 it gives the
   exact BT first-order coefficient $c_{\rm BT}(p)=(1-2p)\log_2\frac{1-p}{p}>0$ per unit of
   $D_1+D_2$.
4. **[proved]** *(The CW log-loss + Fano converse is blind to first order.)* Fix
   $D\le D_0(p)$. Courtade–Weissman's log-loss region (BT region with long Markov chain and
   $H(X_j|U_1U_2Q)\le h(D)$) contains a point of sum rate
   $$\mathrm{SLB}(D,D)+I(X_1;X_2|U)\ \le\ \mathrm{SLB}(D,D)+\log_2\!\big(1+(r-r^{-1})^2\delta^2(1+O(\delta))\big),\qquad \delta=\Theta(D).$$
   Hence the best converse obtainable from CW + Fano equals $\mathrm{SLB}+O(D^2)$. The
   centralized bound is $\mathrm{SLB}$ exactly for $2D(1-D)\le p$.
5. **[numerical-evidence]** *(The classical BT outer bound is blind to first order.)* Take
   the outer bound with short chains $U_1-X_1-X_2$, $X_1-X_2-U_2$. For the auxiliary family
   $U_j=(a_j,f_j)\in\{0,1\}^2$ with reconstruction $\hat X_j=a_j\oplus(f_1\wedge f_2)$, the
   convex program gives a feasible point (constraint violation $\le 4\cdot10^{-9}$) with
   sum rate $\mathrm{SLB}+\gamma D$. Here $\gamma\to0$ linearly in $D$:
   - $p=0.1$: $\gamma=0.199,\,0.021,\,0.0019$ at $D=10^{-2},10^{-3},10^{-4}$;
   - $p=0.25$ and $p=0.4$: similar (table below).

   For comparison, BT's first-order coefficient $2c_{\rm BT}$ (symmetric $D$) is
   $5.07,\ 1.58,\ 0.234$ at $p=0.1,0.25,0.4$.
6. **[numerical-evidence]** *(BT search.)* A BT Lagrangian search over posterior-mean laws
   (mixtures of 3 two-point laws per encoder, 15 restarts) never beats independent BSC
   quantizers at small $D$. Six runs were done: $p\in\{0.1,0.25,0.4\}$, $\lambda\in\{8,12\}$,
   with $D$ from $4\cdot10^{-5}$ to $4\cdot10^{-3}$. This supports Claim 3 beyond the
   asymptotic sketch.
7. **[proved, given Claim 3]** *(High-resolution dichotomy.)* Let
   $c_{\rm op}(p)=\liminf_{D\to0}(R^*_{\rm sum}(D,D)-\mathrm{SLB})/(2D)$. Then
   $0\le c_{\rm op}\le c_{\rm BT}$. If BT is tight for DSBS$(p)$ (the frozen `Statement`), then
   $c_{\rm op}=c_{\rm BT}>0$. This value is strictly above what any of the three converses
   in Claims 4–5 can certify (all give 0). So either some code beats BT to first order at
   high resolution, or there is an operational converse that detects the Hamming–log-loss
   slack, which none of the known bounds does.
8. **[conjectural]** $c_{\rm op}(p)=c_{\rm BT}(p)$, i.e. BT is first-order tight at high
   resolution.

## Details

### Claim 1
The identity is $H(X_1X_2|U)=H(X_1|U)+H(X_2|U)-I(X_1;X_2|U)$ together with
$H(X_1X_2)=1+h(p)$. For the operational version use $n(R_1+R_2)\ge H(M)\ge I(X^n;M)$ and
$H(X_j^n|M)\le\sum_iH(X_{ji}|M)\le\sum_i\mathbb E\,h(\pi_{ji}(M))$ (subadditivity).

For the inequality, write
$$\mathbb Eh(\pi)-h(D)=\mathbb E\Big[\pi\log\tfrac D\pi\Big]+\mathbb E\Big[(1-\pi)\log\tfrac{1-D}{1-\pi}\Big].$$
- The second term is $(1-D)\,\mathbb E_w\log\frac{1-D}{1-\pi}$ with weights
  $w\propto1-\pi$. By Jensen it is $\le(1-D)\log\mathbb E_w\frac{1-D}{1-\pi}=0$.
- The first term is $-D\,\mathbb E_{Q_\pi}\log\frac{\pi}{D}=-D\,\mathrm{KL}(Q_\pi\|P)$.

There is no approximation. Applying it to $X_1$ and $X_2$ with the MAP errors gives the
display (Fano with equality replaced by this sharper slack).

### Claim 2
- **BSC point.** $U_j=X_j\oplus\mathrm{Bern}(D_j)$ is a BT point with distortions
  $(D_1,D_2)$ and sum rate $1+h(p*q)-h(D_1)-h(D_2)$, where $q=D_1*D_2$. This is (S2) of
  `2026-12-08-...uniform-sumrate-gap.md`.
- **Tangent bound.** $p*q=p+q(1-2p)$, and the tangent line of the concave $h$ at $p$ gives
  $h(p*q)\le h(p)+q(1-2p)L$. Finally $q=D_1+D_2-2D_1D_2\le D_1+D_2$.

The tangent inequality is `binEntropy_le_tangent` in
`lean/InfoTheory/PaperProofs/DsbsBergerTungSumRateGap.lean` (nats).

### Claim 3 (sketch)

**Setup.** Take a BT point with posterior log-likelihood ratios
$\lambda_j(u_j)=\ln\frac{P(S_j=+1|u_j)}{P(S_j=-1|u_j)}$. Since $P(s_1,s_2)=(1+\rho s_1s_2)/4$
and the $S_j$ are uniform,
$$P(s_1,s_2\mid u_1,u_2)\ \propto\ \exp\big(\tfrac{\lambda_1}{2}s_1+\tfrac{\lambda_2}{2}s_2+J s_1s_2\big),$$
which is an Ising pair. The posterior LLR of $S_1$ is $\Lambda_1=\lambda_1+\tau(\lambda_2)$, with
$$\tau(\lambda)=\ln\frac{\cosh(\lambda/2+J)}{\cosh(\lambda/2-J)},\qquad |\tau|\le\ln r,\qquad \tau(\lambda)\to\pm\ln r\ \text{as}\ \lambda\to\pm\infty .$$
The MAP error is $\pi_1=\sigma(-|\Lambda_1|)$.

The joint law of $(u_1,u_2)$ is $P(u_1)P(u_2)(1+\rho\, a b)$, with $a=\tanh(\lambda_1/2)$ and
$b=\tanh(\lambda_2/2)$.

**Step 1: $U_2$ is decisive on most of the relevant mass.**
- Since $|\tau(\lambda_1)|\le\ln r$, we get $\pi_2\ge\sigma(-|\lambda_2|-\ln r)$. Hence
  $P(|b|<1-\eta)\le C_p D_2/\eta$.
- Since $\pi_1$ is within a factor depending only on $r$ of $\sigma(-|\lambda_1|)$, and the
  tilt lies in $[1-\rho,1+\rho]$, the $Q_{\pi_1}$-mass of $\{|b|<1-\eta\}$ is at most
  $C'_p D_2/\eta$.
- So $Q_{\pi_1}$-almost all mass sits on cells with $|b|\ge1-\eta$. There
  $P(b>0)=\tfrac12+O(\eta+D_2/\eta)$ (zero mean) and $\tau=\pm\ln r+O(\eta)$.

**Step 2: chain rule.** Apply the chain rule for KL with the statistic $W=\mathbf
1\{|\lambda_1|\ge l_0\}$, then $u_1$, then the agreement bit $G=\mathbf1\{\operatorname{sgn}b=\operatorname{sgn}a\}$.
- **Cells with $|\lambda_1|=l\ge l_0$ and $|b|\approx1$.** Here
  $P(G=1|u_1)\to(1+\rho)/2=1-p$, $\pi_{G=1}\approx e^{-l}/r$ and $\pi_{G=0}\approx e^{-l}r$. So
  $Q(G=1|u_1)\to p$, and the conditional KL tends to
  $\mathrm{KL}((p,1-p)\|(1-p,p))=(1-2p)L$, uniformly as $l_0\to\infty$.
- **Cells with $|\lambda_1|<l_0$.** These have $\pi_1\ge c(l_0)>0$, so
  $P(W=0)\le D_1/c(l_0)$. If their $Q$-mass is $m$, then
  $\mathrm{KL}(Q_W\|P_W)\ge m\log\frac{c(l_0)}{D_1}-1$.

Taking the better of the two lower bounds,
$$\mathrm{KL}\ge\max\Big\{(1-m)\big((1-2p)L-\delta(l_0)\big),\ m\log\tfrac{c(l_0)}{D_1}-1\Big\}.$$
This tends to $(1-2p)L$ when $D_1\to0$, then $\eta\to0$, then $l_0\to\infty$. Claim 1
then gives the per-point bound.

**Step 3: time-sharing.** $\mathrm{SLB}$ is convex. A component with distortion bounded
away from $0$ loses $\Omega(D\log\frac1D)$ against the chord, because the slope of $h$
blows up at $0$. Such components are therefore never useful at first order.

**Why this is a sketch.** The $O(\eta)$, $O(D_2/\eta)$ bookkeeping in Step 1 and the
uniformity in Step 3 are routine but not written out line by line.

### Claim 4
**The point.** Take BSC test channels with crossover $\delta$. They satisfy the long
Markov chain, so they give a point in the CW log-loss region with log-losses
$H(X_j|U_1U_2)=F(\delta)$.

**Choice of $\delta$.**
- $F$ is continuous and increasing near $0$, so choose $\delta$ with $F(\delta)=h(D)$.
- $F(\delta)\ge H(X_1|U_1U_2X_2)=h(\delta)+h(p)-h(p*\delta)\ge h(\delta)-\delta(1-2p)L$.
  Hence $\delta\le 2D$ for small $D$. Numerically $\delta/D\to1.18,\,1.05,\,1.007$ at
  $p=0.1,0.25,0.4$.

**The bound.**
- By Claim 1, the sum rate equals $\mathrm{SLB}(D,D)+I(X_1;X_2|U)$ exactly.
- Given $V=U_1\oplus U_2=v$, the errors $(N_1,N_2)$ have a $2\times2$ posterior with
  - weights $(1-\delta)^2\pi_v$, $\delta(1-\delta)\bar\pi_v$, $\delta(1-\delta)\bar\pi_v$, $\delta^2\pi_v$;
  - $\pi_v=P(Z=v)$ and $\bar\pi_v=P(Z=1-v)$.
- Its $\chi^2$-dependence is $\det^2/(\text{product of marginals})=(\pi_v/\bar\pi_v-\bar\pi_v/\pi_v)^2\delta^2(1+O(\delta))$,
  which equals $(r-r^{-1})^2\delta^2(1+O(\delta))$ for both $v$.
- Then use $I\le\log_2(1+\chi^2)$.

The script output matches: $\chi^2/\delta^2\to78.99,\,7.111,\,0.694$, versus
$(r-r^{-1})^2=79.01,\,7.111,\,0.694$.

**Consequence.** Any operational code yields a log-loss code with $H\le h(D)$ (Fano and
concavity). By CW Theorem 3 its rates lie in this region. So the CW+Fano lower bound
cannot exceed the displayed value. It is $\ge\mathrm{SLB}$ by Claim 1.

### Claim 5 table (`code/hires_outer_cvx.py p D flag`; `id2` = binary $U_j$ with $\hat X_j=U_j$)

| p | D | (BSC−SLB)/D | outer, id2, (·−SLB)/D | outer, flag, (·−SLB)/D |
|---:|---:|---:|---:|---:|
| 0.1 | 1e-2 | 4.829 | 4.346 | 0.199 |
| 0.1 | 1e-3 | 5.046 | 4.958 | 0.0211 |
| 0.1 | 1e-4 | 5.069 | 5.059 | 0.0019 |
| 0.25 | 1e-2 | 1.532 | 1.478 | 0.0317 |
| 0.25 | 1e-3 | 1.580 | 1.573 | 0.0033 |
| 0.25 | 1e-4 | 1.584 | 1.583 | 0.0007 |
| 0.4 | 1e-2 | 0.227 | 0.222 | 0.0019 |
| 0.4 | 1e-3 | 0.233 | 0.233 | 0.0002 |
| 0.4 | 1e-4 | 0.234 | 0.233 | 0.0006 |

The last two entries at $p=0.4$ are at solver precision. For fixed decoders the program is
convex (relative entropy against $P_X\otimes Q_U$, with affine constraints). Each value is
therefore the exact minimum within the family, up to solver tolerance, and hence an
*upper* estimate of the outer-bound minimum. The mutual information is recomputed from
the returned $Q$, and constraint violations are $\le4\cdot10^{-9}$.

Mechanism: the flags $f_1,f_2$ may be correlated with $Z$ under the short chains, but not
under the long chain. The decoder flips exactly when both are raised. This lets the errors
become (nearly) independent of the disagreement pattern, as in the centralized code.

## Verification

Code is in `attempts/multiterminal-source-coding/code/`. Run from that directory with
numpy, scipy and cvxpy (CLARABEL). Output is in `code/hires.log`, about 1 minute in total.
- `hires_bt_search.py p lam K restarts seed`, run with `K=3`, `restarts=15`, `seed=2`:
  Claim 6.
- `hires_outer_cvx.py p D {id2,flag}`: Claim 5.
- `hires_logloss.py`: Claim 4. It also checks the identity *rate − SLB = I(X₁;X₂|U)*
  numerically.

Self-checks:
- $2c_{\rm BT}$ matches $(\mathrm{BSC}-\mathrm{SLB})/D$ as $D\to0$ (5.0719, 1.5850, 0.2340).
- The BT search reproduces BSC to 9 digits.

No Lean module this time. Claim 2's analytic step is already covered by
`binEntropy_le_tangent`. The Fano-slack inequality of Claim 1 would be a natural small
`PaperProofs` lemma. No independent review yet. A reviewer should first check:
1. Claim 3 Step 1 (transfer of $P(|b|<1-\eta)$ to $Q_{\pi_1}$-mass).
2. That the Claim 5 family really satisfies the El Gamal–Kim outer-bound chains as coded
   (lines building the short-chain constraints).

## Dead ends

1. **Errors independent of $Z$.** If each $\hat X_j^n$ depended on $M_j$ alone, then
   $E_j^n=X_j^n\oplus\hat X_j^n$ would be independent of $Z^n$. This would yield an
   operational first-order penalty through $H(E_1E_2|\hat X_1\oplus\hat X_2)$. The decoder
   may use both messages, however, and that breaks the independence. I found no substitute
   constraint.
2. **$n$-letter Ising argument.** The operational posterior is still
   $P(x_1|m_1)P(x_2|m_2)\prod_ie^{Js_{1i}s_{2i}}$. But $P(x_1|m_1)$ is not a product measure.
   The agreement contrast $r^{\pm1}$ per position can then be offset by fields correlated
   across positions. Claim 3's Step 2 uses independence of $\lambda_1$ and $\lambda_2$ within
   a single letter. This is the precise obstruction to upgrading Claim 3 to a converse. It
   mirrors the low-rate obstruction of the 2026-12-03 and 2026-12-08 attempts
   (cross-position Fourier terms).
3. **Outer bound with binary $U_j$ and identity decoders** (`id2`). It keeps an
   $\approx c_{\rm BT}$ penalty. The short-chain looseness only shows with decoder-side
   joint flips (Claim 5), so a converse proof via the outer bound restricted to "simple"
   decoders would be unjustified.

## Novelty check

- I read all six earlier attempts.
  - `2026-12-08-...uniform-sumrate-gap.md` regime (a) already bounds the BT gap by
    $h(p*D_1*D_2)-h(p)$; Claim 2 is its tangent-line form.
  - The low-rate "Jensen/log-loss" mechanism is in `2026-11-26-gemini-4-neon.md` Claim 2.
- New here, as far as I can tell:
  - the high-resolution first-order analysis (Claims 3–7);
  - the exact Fano-slack/KL inequality as the controlling quantity;
  - the demonstration that CW+Fano and the short-chain outer bound are first-order blind.
- One web search ("binary source lossy coding with coded side information helper Hamming
  distortion doubly symmetric rate region Berger-Tung tight") found nothing on
  high-resolution DSBS Berger–Tung. It turned up only Wyner–Ziv binary and
  common-reconstruction DSBS papers (e.g. arXiv:2206.06973, arXiv:1510.07517).
- I did not evaluate the Wagner–Anantharam outer bound (arXiv:cs/0511103) at high
  resolution. It is the one remaining known converse that might see the first-order term,
  and checking it is the obvious next step.
- Claims 1–2 are elementary and may be folklore.

## What remains open

- The frozen `Statement`.
- Whether $c_{\rm op}=c_{\rm BT}$ (Claim 8).
- A rigorous write-up of Claim 3.
- The Wagner–Anantharam bound at high resolution.

## References

- Prior attempts:
  - `2026-11-26-gemini-4-neon.md`
  - `2026-12-01-claude-opus-5-5-low-rate-constant.md` (posterior-mean form, used in the code)
  - `2026-12-02-codex-open-entropy.md`
  - `2026-12-03-codex-attack-multiterminal-source.md`
  - `2026-12-06-claude-opus-5-5-check-lowrate-bt-curves.md`
  - `2026-12-08-claude-opus-5-5-uniform-sumrate-gap.md`
- T. A. Courtade and T. Weissman, "Multiterminal source coding under logarithmic loss,"
  *IEEE Trans. Inf. Theory*, vol. 60, no. 1, pp. 740–761, 2014 (Theorem 3).
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011,
  Ch. 12 (Berger–Tung inner and outer bounds).
- A. B. Wagner and V. Anantharam, "An improved outer bound for multiterminal source
  coding," *IEEE Trans. Inf. Theory*, vol. 54, no. 5, pp. 1919–1937, 2008 (arXiv:cs/0511103).
- Exactness of the SLB for the centralized $R_{X_1X_2}(D,D)$ when $2D(1-D)\le p$: backward
  channel $X=\hat X\oplus(N_1,N_2)$ with $N_j$ i.i.d. Bern$(D)$ independent of
  $\hat X\sim$ DSBS$(p')$, $p'*(D*D)=p$ (standard; see El Gamal–Kim Ch. 3 for the SLB).
