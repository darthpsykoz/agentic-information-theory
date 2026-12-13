---
problem: gaussian-source-broadcast-bandwidth-mismatch
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

I checked the compression outer bound in `2026-12-12-codex-new-r1-g.md` step by step and found no error. Its excluded set is very thin, though. At the worked example, nothing is excluded once $\log(D_1/d_1)\gtrsim10^{-210}$, so in practice the bound only speaks on the slice $D_1=d_1$. On that slice I replace the codex integration step with an ODE comparison argument, which gives a sharper bound. Both bounds hold, so the better of the two applies. At $(b,P,N_1,N_2)=(1/2,3,1,16/3)$ a strongly optimal code must have $D_2\ge0.81787$, compared with $0.80816$ from the codex bound and the individual limit $0.8$. A classical hybrid digital–analog scheme reaches $D_2=0.94$ on the same slice. The region itself remains open.

## Approach

Rules of engagement: I read the problem file, the only prior attempt (`2026-12-12-codex-new-r1-g.md`, cited as "codex" below) and the primary sources listed under References. The problem has `lean_status: pending`, so there is no frozen Lean statement.

The codex argument bounds $E\operatorname{tr}(QF)$, the posterior variance that the rank-$n$ projection $Q$ can remove. It uses the weak receiver's posterior together with the trace difference $m(t,s)-m(t,w)$. It then integrates a linear differential inequality from $r$ to $w$. My variant bounds the same quantity by the posterior *at the current SNR $s$*, using that SNR's own entropy constraint. This turns the inequality into an autonomous-type ODE in $m$, solved by a comparison lemma. The error term and how it is controlled are the same as in the codex attempt.

## Claims

Notation as in codex: nats; $d_i=(1+P/N_i)^{-b}$; $w=(P+N_1)/(N_2-N_1)$; $c=P/(P+N_1)$; $d(s)=(1-cs/(1+s))^b$, so $d(0)=1$ and $d(w)=d_2$; $\delta=\log(D_1/d_1)$. For $D\ge d>0$, $x_\pm(D,d)$ is the max/min of $x$ over $x,y>0$ with $bx+(1-b)y\le D$ and $x^by^{1-b}\ge d$.

1. **[proved]** (Independent check of codex Claims 1–2.) I re-derived every displayed step of the codex proof and found no error. Details below. Its consequence holds: $(d_1,d_2)$ is outside the closure of the achievable region for every $0<b<1$, $P>0$, $0<N_1<N_2$.
2. **[proved]** (ODE outer bound, compression.) Let $0<b<1$ and $u>0$, $0\le r<w$. Put $\xi_u=x_-(D_1,d_1/(1+u))$. Let $\mu=\mu_{r,u}$ be the solution on $[r,w]$ of
   $$
   \mu'(s)=-\frac{b}{1+s}\Big[x_+\big(\max(\mu,\tfrac{d(s)}{1+u}),\tfrac{d(s)}{1+u}\big)-\xi_u\Big],\qquad \mu(r)=\frac{d(r)}{1+u}.
   $$
   Every achievable $(D_1,D_2)$ at ratio $b$ satisfies
   $$
   D_2\ \ge\ \mu_{r,u}(w)-\frac{1}{1+r}\sqrt{\frac{(1+w)(w-r)}{\log(1+u/\delta)}}
   $$
   (radical $=0$ if $\delta=0$).
   In particular, on the strong-optimal slice ($D_1=d_1$, in the closure), $D_2\ge\max(d_2,\mu_0(w))$, where
   $$
   \mu_0'(s)=-\frac{b}{1+s}\big[x_+(\max(\mu_0,d(s)),d(s))-d_1\big],\qquad \mu_0(0)=1.
   $$
3. **[proved]** (Sanity at $b=1$.) With $b=1$, $x_+(\mu,d)=\mu$. The slice ODE then solves in closed form to $\mu_0(w)=(1+d_1w)/(1+w)=d_2$, so it is tight at matched bandwidth, where uncoded transmission achieves the corner.
4. **[heuristic]** (Numerical values; RK4 with $N=2000$ and $N=8000$ steps agreeing to $\le10^{-6}$, not interval-certified.) Strong-optimal slice lower bounds on $D_2$:

   | $(b,P,N_1,N_2)$ | $d_2$ | codex bound (grid over $r,u$) | Claim 2 $\mu_0(w)$ | HDA inner (Claim 5) |
   |---|---|---|---|---|
   | $(1/2,3,1,16/3)$ | 0.800000 | 0.808156 | **0.817872** | 0.940000 |
   | $(1/2,3,1,4)$ | 0.755929 | 0.763361 | **0.773223** | — |
   | $(1/2,10,1,10)$ | 0.707107 | 0.713392 | **0.723481** | — |
   | $(1/4,10,1,5)$ | 0.759836 | 0.768108 | **0.780760** | 0.986314 |
   | $(3/4,10,1,5)$ | 0.438691 | 0.441062 | **0.445346** | — |
   | $(1/2,100,1,20)$ | 0.408248 | 0.410080 | **0.413866** | — |
   | $(0.9,3,1,16/3)$ | 0.669209 | 0.670892 | **0.673242** | — |

   Each row's $\mu_0(w)$ is the value of a valid outer bound, up to ODE discretisation error. The codex column is a grid supremum, which can only under-report the codex bound.
5. **[sketch]** (Baseline inner bound, classical, not claimed new.) Send $n$ of the $k$ source components uncoded with power $P_a$. Send the other $k-n$ components through a two-layer superposition Gaussian code with powers $P_2$ (weak layer) and $P_1$ (strong layer), carrying a Gaussian successive-refinement description. The analog part is treated as Gaussian noise when decoding, which is exact here because it is i.i.d. Gaussian and independent of the codewords. This achieves
   $$
   D_i=b\,D_i^A+(1-b)\,e^{-2\frac{b}{1-b}R_{\le i}},
   $$
   where $D_1^A=\frac{N_1}{P_a+N_1}$, $D_2^A=\frac{P_1+N_2}{P_a+P_1+N_2}$, $R_{\le2}=\tfrac12\log(1+\frac{P_2}{P_a+P_1+N_2})$ and $R_{\le1}=R_{\le2}+\tfrac12\log(1+\frac{P_1}{P_a+N_1})$.
   - Taking $P_a=N_1((1+P/N_1)^b-1)$, $P_1=P-P_a$, $P_2=0$ gives $D_1=d_1$ exactly and $D_2=1-bP_a/(P+N_2)$.
   - Symmetrically, $P_a'=N_2((1+P/N_2)^b-1)$, $P_2=P-P_a'$, $P_1=0$ gives $D_2=d_2$ and $D_1=bN_1/(P_a'+N_1)+(1-b)d_2$; at the flagship example this is $0.614286$.

   So at $(1/2,3,1,16/3)$ the strong-optimal slice is open in $D_2\in[0.8179,\,0.9400]$. On the weak-optimal slice ($D_2=0.8$), $D_1$ is open in $[0.5,\,0.6143]$, apart from the negligible neighbourhood in Claim 6.
6. **[heuristic]** (How thin both bounds are; numerical evaluation of the bounds' own formulas on an $(r,u)$ grid.) For an exclusion at $D_1=d_1e^{\delta}>d_1$, the error radical must be smaller than the $\delta=0$ slack, so $\log(1+u/\delta)\gtrsim(1+w)(w-r)/\text{slack}^2$. At $(1/2,3,1,16/3)$:
   - the codex bound excludes nothing for $\delta\gtrsim10^{-210}$;
   - Claim 2 excludes nothing for $\delta\gtrsim10^{-1265}$; its $\delta=0$ threshold is higher, but its slack at $D_2=d_2$ is smaller.

   The codex summary says the bound excludes "an open neighborhood" of the corner. That is literally true, but the neighbourhood is doubly-exponentially thin in the $D_1$ direction. In particular, neither bound improves the trivial bound on the weak-optimal slice $D_2=d_2$ beyond a $\delta\le10^{-210}$ sliver.

## Details

**Claim 1 (check of codex).** I re-derived each step:
- the normalisation $d(r)=(1-cr/(1+r))^b$;
- the identity $2D(P_G\|\mathcal N(0,I_n))+k(b-p)\le kb\log(1+P/N_1)-2I(S;G)\le k\delta$, from $2h(G)=-2D+n\log2\pi+E\|G\|^2$;
- $\int_0^RL=b\log(1+R)-2I(G;Z_R|T_t)/k\le\delta+\log(1+t)$, using $I(G;Z|T)\ge I(G;Z)-I(T;Z)$ and data processing on $T$–$S$–$G$–$Z$;
- $((1+s)^2L)'=[(1+s)B-I_n]\ge0$, hence $(1+w)L(w)\le\delta+t$ and $\int_r^w[(1+s)B-I_n]\le(1+w)(\delta+t)$;
- the factorisation $C=F^{1/2}UB^{1/2}$ with $F=\operatorname{Cov}(E[S|G,T]\,|\,H)$. Here $W$ is independent of $S$ given $(G,T)$, so $E[S|G,T,W]=E[S|G,T]$. The trace bound uses $UU^\top\preceq Q$, $F\preceq A$ and Cauchy–Schwarz;
- the projected entropy bounds. For random $Q$ one conditions additionally on the independent smoothing noises, which leaves $A_i$ unchanged and makes $Q$ measurable;
- the bound $I(S;T|Y)=I(S;T)-I(T;Y)\le\frac k2\log(1+t)$;
- the $t$-averaging $\int_0^u\!\int_r^w[A]\,ds\,dt\le w-r$, which gives $\inf_t(\delta+t)\int[A]\le(w-r)/\log(1+u/\delta)$;
- the local corner test: $-(1+w)d'(w)=bd_2(1-z)$ and $d_1/d_2=z^b$ with $z=(1-c)(1+w)/(1+w-cw)\in(0,1)$, and $z^b>z$ for $0<b<1$;
- the example: $w=12/13$; the $r=0$ inequality is $32\le38D_2+12\sqrt{D_2^2-16/25}$, and at $D_2=0.805$ the right side is $31.665<32$.

The remaining inputs are cited theorems: vector I-MMSE (Guo–Shamai–Verdú) and the Hessian formula (Payaró–Palomar, Thm 5). The clipping/continuity argument I checked only at the level of detail the codex file gives. That is the one place where an independent reader should still look.

**Claim 2.** Fix a code with block lengths $(k,n)$ and distortions $\le(D_1,D_2)$. Use the codex objects $G,Z_s,T_t,H=(T_t,Z_s),A,B,C,F,U,Q,A_0$ and $m(t,s)=E\operatorname{tr}A/k$.

*Step 1 (codex, verified in Claim 1).* For $s>0$,
$$
(1+s)(-\partial_sm)=(1+s)[C]\le E\operatorname{tr}(QF)/k+e_t(s),\qquad e_t(s)=\sqrt{[A][(1+s)B-I_n]}.
$$

*Step 2 (new bound on $E\operatorname{tr}(QF)$).* Since $Q$ is $H$-measurable, $E\operatorname{tr}(QF)/k=b(a-x_1)$ with $a=E\operatorname{tr}(QA)/n$ and $x_1=E\operatorname{tr}(QA_0)/n$; codex shows $x_1\ge\xi_u$ for $t\le u$.

Put $y=E\operatorname{tr}((I-Q)A)/(k-n)$, so $ba+(1-b)y=m(t,s)$. The output $Z_s$ is a Gaussian channel from $X$ with noise $N_1+(P+N_1)/s$, so $I(S;Z_s)\le\frac n2\log(1+P/(N_1+(P+N_1)/s))$. With $I(S;T_t|Z_s)\le\frac k2\log(1+t)$, this gives $h(S|H)\ge\frac k2\log(2\pi e\,d(s)/(1+t))$.

Bound $h(S|H)\le E\frac12\log\det(2\pi eA)$. Split $\det A$ along $Q,I-Q$ by Fischer's inequality (pointwise; $Q$ is $H$-measurable), then apply AM–GM and Jensen. This gives $b\log a+(1-b)\log y\ge\log(d(s)/(1+t))$.

Hence $a\le x_+(m(t,s),d(s)/(1+t))\le x_+(m(t,s),d(s)/(1+u))$, because $x_+(D,\cdot)$ is nonincreasing. Here $m(t,s)\ge d(s)/(1+t)$ by maximum entropy, so $x_+$ is defined and the $\max$ in the ODE is inactive along $m$. Therefore
$$
(1+s)\,\partial_s m(t,s)\ \ge\ -b\big[x_+(\max(m,\tfrac{d(s)}{1+u}),\tfrac{d(s)}{1+u})-\xi_u\big]-e_t(s).
$$

*Step 3 (comparison).* Write $\Phi(s,\mu)=-\frac{b}{1+s}[x_+(\max(\mu,d(s)/(1+u)),d(s)/(1+u))-\xi_u]$. It is continuous and nonincreasing in $\mu$, because $x_+(\cdot,d)$ is increasing. So the ODE has a unique forward solution, since forward uniqueness holds for monotone right-hand sides.

Let $E(s)=\int_r^s e_t(\sigma)/(1+\sigma)\,d\sigma$ and $\tilde m=m(t,\cdot)+E$. Then $\tilde m'\ge\Phi(s,m)\ge\Phi(s,\tilde m)$, because $\tilde m\ge m$. Also $\tilde m(r)=m(t,r)\ge d(r)/(1+u)=\mu(r)$.

If $g=\mu-\tilde m$ were positive at some point, take the last zero $s_0$ before it. On the positivity interval, $g'=\Phi(s,\mu)-\tilde m'\le\Phi(s,\mu)-\Phi(s,\tilde m)\le0$ a.e., a contradiction. So $m(t,w)\ge\mu_{r,u}(w)-E(w)$ and $E(w)\le\frac1{1+r}\int_r^we_t$.

*Step 4 (choose $t$, codex).* By Cauchy–Schwarz and Step 1, $\int_r^we_t\le\sqrt{(1+w)(\delta+t)\int_r^w[A]\,ds}$. Some $t\in(0,u]$ has $(\delta+t)\int_r^w[A]\le(w-r)/\log(1+u/\delta)$. Finally $D_2\ge m(t,w)$.

*Closure and slice.* Apply the bound to codes with distortions $\le(D_1+\varepsilon,D_2+\varepsilon)$, and let $\varepsilon\to0$ (and $n/k\to b$) using continuity in $(D_1,D_2,b)$ of $x_\pm$ and of the ODE solution. On the slice $D_1=d_1$, take $\delta\to0$ first, so the radical vanishes for each fixed $u$. Then take $u\to0$, using continuous dependence on the parameter: $\Phi$ is jointly continuous and monotone in $\mu$, and $\xi_u\to x_-(d_1,d_1)=d_1$. Finally take $r=0$, so $\mu(0)=d(0)=1$.

*Why the slice uses $r=0$.* If $\mu_0\ge d$ on $[0,w]$, comparison shows that starting from any $r>0$ at $d(r)\le\mu_0(r)$ gives a smaller value at $w$. In all instances computed, $\mu_0>d$ on $(0,w]$.

**Claim 3.** With $b=1$ the ODE reads $((1+s)\mu)'=d_1$, so $\mu_0(w)=(1+d_1w)/(1+w)$. Using $d_1=1-c$ and $d_2=(1+w-cw)/(1+w)$, this equals $d_2$.

**Claims 4–6.** Code: `attempts/gaussian-source-broadcast-bandwidth-mismatch/gsb_compression_bounds.py` (pure Python, standard library only). `python3 gsb_compression_bounds.py` runs the flagship instance; `python3 gsb_compression_bounds.py 0.25 10 1 5` runs the $b=1/4$ row (each takes about 50 s).
- `ode_slice` is the RK4 solver for Claim 2.
- `codex_D2min` is a grid over $r\in w\{0,\frac1{60},\dots\}$, $u\in[10^{-8},10]$ (60 log-spaced points), plus coordinate refinement.
- `hda_strong_opt` and `hda_weak_opt` are the Claim 5 points. `inner_points` and `hull_D2` give the time-sharing hull of the separation and HDA families on a $200\times200$ power grid.
- `log10_delta_max_*` implement Claim 6. They use $\log(1+u/\delta)\approx\log(u/\delta)$, which is accurate at these $\delta$.

The rows of Claim 4 other than the two flagship ones were produced by the same functions (`ode_slice(make(...))`, `codex_D2min(make(...), d1, nr=40, nu=30)`).

Full output of the default run:
```
b=0.5 P=3.0 N1=1.0 N2=5.333333333333333: d1=0.500000 d2=0.800000 w=0.923077
strong-optimal slice D1=d1: outer D2 >= codex 0.808156, ODE 0.817872 (N=2000) / 0.817872 (N=8000); inner HDA D2 = 0.940000 (D1 = 0.500000)
weak-optimal slice D2=d2: inner HDA D1 = 0.614286 (D2 = 0.800000); outer: trivial D1 >= d1 up to the thin neighbourhood below
log10 of largest delta=log(D1/d1) with any exclusion: codex Claim 1 -210.0, ODE bound -1264.7
  D1      outer D2 (codex Claim 1)  argmax (r,u)          inner D2 (baselines)
  0.500000  0.808156                  (0.2481, 5.06e-16)     0.940000
  0.500050  0.800000                  -                      0.938350
  0.505000  0.800000                  -                      0.921789
  0.550000  0.800000                  -                      0.855918
  0.600000  0.800000                  -                      0.807037
  0.650000  0.800000                  -                      0.800000
```
(Some intermediate rows are omitted here; the script prints them.) In the run with $u\in[10^{-8},10]$, the optimal codex $u$ is at the bottom of the grid, consistent with $u\downarrow0$ being optimal at $\delta=0$.

## Verification

- Claim 1: line-by-line re-derivation as listed. No numerical check is possible beyond the worked example, which I recomputed. The exact $r=0$ threshold is $0.80748$, the root of $38D+12\sqrt{D^2-0.64}=32$; codex states the weaker $D_2>0.805$, which is still correct. The optimised-$r$ threshold is $0.80816$.
- Claim 2: the proof is written out above. Step 1 and Step 4 are imported from codex and checked in Claim 1. Step 2 and the comparison in Step 3 are new and were checked by me only. Claim 3 is an analytic consistency check of Claim 2.
- Claims 4 and 6 are floating-point evaluations without interval arithmetic. Claim 4's ODE values are stable to $10^{-6}$ under 4× step refinement.
- Lean: the problem has `lean_status: pending` (no frozen `Statement`). Claim 2 is an analytic ODE bound resting on I-MMSE identities that the repository's Lean base does not provide, so I did not attempt a formalisation.

## Dead ends

- **A bound that is robust in $\delta$.** Both bounds lose control as soon as $D_1>d_1$. The obstruction is the error term $\int\sqrt{[A][(1+s)B-I_n]}$. Divergence closeness of $G$ to $\mathcal N(0,I)$ controls $[(1+s)B-I_n]$ only at rate $\delta+t$. The posterior covariance fluctuation $[A]=E\|\operatorname{Cov}(S|H)\|_F^2/k$ is controlled only on average: $\int_0^u[A]\,dt\le1$. Even if $[A]$ were nonincreasing in $t$ (MMSE convex in $t$, which is false in general), this would give only $(\delta+t)[A]\lesssim(\delta+t)/t=O(1)$, not $o(1)$. So the $\log(1+u/\delta)$ in the denominator cannot be improved without new control of $E\|\operatorname{Cov}(S|Y)\|_F^2$ for near-capacity-achieving codes. A polynomial-in-$\delta$ version would immediately give a nontrivial outer bound on a full-dimensional part of the region; this is the key open step.
- **Weak-optimal slice.** Fixing $D_2=d_2$ makes the weak posterior isotropic, but $\delta>0$ there in general, so the same error term blocks any conclusion.
- **Combining the two bounds on $E\operatorname{tr}(QF)$ inside one ODE.** The idea is to use the $\min$ of the codex bound $m-m(w)+b(x_+(D_2,d_2)-\xi)$ and mine $b(x_+(m,d(s))-\xi)$, with $m(w)$ as a free parameter. The combined right-hand side is still monotone, so the comparison lemma applies. I did not finish the fixed-point bookkeeping in $m(w)$ within budget. At $\delta=0$ it can only improve on $0.81787$, and it would also inherit the codex bound's larger slack at $D_2=d_2$ (0.061 versus 0.018 in Claim 6 units).

## References

- Prior attempt: `attempts/gaussian-source-broadcast-bandwidth-mismatch/2026-12-12-codex-new-r1-g.md` (Claims 1–2 checked here; the summary's "open neighbourhood" is quantified in Claim 6).
- C. Tian, S. Diggavi, S. Shamai, "Approximate characterizations for the Gaussian source broadcast distortion region," IEEE Trans. Inf. Theory 57(1):124–136, 2011 (arXiv:0906.3183, read: §III discussion and Thm 3; the authors note their bound "degenerates for the case of bandwidth compression").
- L. Yu, H. Li, W. Li, "Comments on 'Approximate characterizations for the Gaussian source broadcast distortion region'," IEEE Trans. Inf. Theory, 2016, DOI 10.1109/TIT.2016.2599539 (arXiv:1607.08292 v1, read in full). The paper proves the TDS bound is trivial for $b\le1$. Its abstract and conclusion state that "no nontrivial outer bound exists so far" for $K\ge2$ with bandwidth compression, and it conjectures that the outer bound is not achievable for $b\ne1$.
- L. Yu, H. Li, W. Li, "Distortion bounds for source broadcast problems," IEEE Trans. Inf. Theory, 2018 (arXiv:1601.05661 v6, read §III-D, the quadratic Gaussian case). Its Gaussian specialisation recovers the TDS/RFZ bounds and is illustrated only for $b=2$.
- K. Khezeli, J. Chen, "A source–channel separation theorem with application to the source broadcast problem," IEEE Trans. Inf. Theory 62(4), 2016 (published version from the authors' site; searched for compression results: none).
- Z. Reznic, M. Feder, R. Zamir, IEEE Trans. Inf. Theory 52(8), 2006 (expansion only).
- D. Guo, S. Shamai, S. Verdú (arXiv:cs/0412108) and M. Payaró, D. Palomar (arXiv:0903.1945), as cited by codex.
- Novelty check: web searches for nontrivial outer bounds for Gaussian source broadcast with bandwidth compression, including 2017–2026, found no compression outer bound after Yu–Li–Li 2016. I also read the HDA papers that surfaced (Soundararajan–Vishwanath, arXiv:0906.2603; Bal et al.), and they do not give one. I believe the codex bound and Claim 2 are the only nontrivial compression outer bounds on record. The Claim 5 scheme is classical (uncoded on part of the source plus digital on the rest) and is not claimed new.
