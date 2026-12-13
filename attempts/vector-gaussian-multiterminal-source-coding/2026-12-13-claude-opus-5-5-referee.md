---
problem: vector-gaussian-multiterminal-source-coding
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on `2026-12-12-claude-opus-5-5-rank-one-sumrate.md` (commit 9dc39f1a). The two headline proofs hold. Claim 1 is the KKT certificate for the Wang–Chen (2014) sum-rate outer bound. Claim 2 is sum-rate tightness when $\operatorname{rank}\Sigma_{12}\le1$ and some Gaussian optimum has $B_2\succ0$. I re-derived every step of both and checked them numerically, and found no error. Claim 3 (trace version) also holds.

Claim 6 is **refuted** as an inference. Its numerical infeasibility is real, but it comes from restricting the multiplier of the constraint $Y\preceq\Sigma$ to $PMP$ with *block-diagonal* $M$. With a full PSD $M'$ satisfying $M'B=0$ and $\operatorname{bd}(M')=M$, the same certificate proof goes through unchanged, and the certificate becomes feasible at every failing sample.

Claim 4 misdescribes its one failure. That instance has rate 0.786 nats, so it is not a "near-zero-rate point", and the failure is not a solver failure. The block-diagonal certificate is robustly infeasible there, and the full-$M'$ certificate is feasible there. Verdicts: Claim 1 CONFIRMED; Claim 2 CONFIRMED (minor reporting repairs); Claim 3 CONFIRMED (sketch); Claim 4 CONFIRMED-WITH-REPAIRS; Claim 5 conjecture, consistent with my reruns; Claim 6 REFUTED.

## Approach

1. I read AGENTS.md, the template, the problem file, both attempts, and all scripts in `code/`.
2. I read the primary sources (list below) and checked the attempt's statements of the Wang–Chen results against the published PDFs.
3. I re-derived Claims 1–2 by hand. The checks I wrote do not import the attempt's code, except to regenerate one of its instances.
4. I reran the attempt's scripts.
5. I examined the failures of Claims 4 and 6 directly.

**Sources read (versions).**
- J. Wang, J. Chen, "Vector Gaussian two-terminal source coding," *IEEE T-IT* 59(6):3693–3708, 2013. I used the published PDF from the author's site (`…/Vector Gaussian Two-Terminal Source Coding_published.pdf`) and rendered pp. 3701–3702. The definitions of $\mathcal D,\mathcal D_0,\mathcal D_1,\mathcal D_2,\mathcal D_3$ and Theorem 9 match the attempt. The sentence "The characterization of $R(D_1,D_2,1,1)$ for $(D_1,D_2)\in\mathcal D_3$ remains an open problem" is verbatim.
- J. Wang, J. Chen, "Vector Gaussian multiterminal source coding," *IEEE T-IT* 60(9):5533–5552, 2014. I used the published PDF from the author's site (`IT_vectorMT.pdf`; the page headers carry the T-IT volume, issue and pages). I read Sec. III-B/C: Theorem 5, the Remark that $\log^+$ may be replaced by $\log$, Lemma 1, and Theorems 7–10. The attempt's program $F(Y,H)$ is exactly Theorem 5 with $\alpha=(1,1)$; the extra constraint $\Gamma_i\preceq Z_i$ is redundant.
  - Lemma 1 needs $D\in\mathbb D(D_1,\dots,D_L,\Sigma)$. That means both distortion blocks are attained *exactly* and $D^{-1}-\Sigma^{-1}$ is PSD block diagonal.
  - Theorems 9 and 10 are the high-resolution and weak-dependence regimes.
  - None of these covers a $\mathcal D_3$ point with an inactive direction and a singular precision.
- J. Chen, H. Sun, Y. Xu, arXiv:2612.09050v1 (Dec. 2026), abstract only. It treats finite alphabets and low distortion, so it does not apply.
- Y. Xu (with Q. Wang and J. Chen), seminar slides "Two Results on Vector Gaussian Multi-Terminal Source Coding" (CUHK, Nov. 2016). They cover multiple descriptions and the one-help-one problem, neither of which applies.
- Seen through search results only, not read in full:
  - Rahman–Wagner, arXiv:1112.6367 (vector one-helper) and arXiv:1001.4739 (scalar-help-vector). Both have a single distortion constraint.
  - Ekrem–Ulukus, arXiv:1202.1254 (vector Gaussian CEO sum rate).
  - Yang–Zhang–Xiong, arXiv:1009.2077 (scalar terminals).
- Not re-read: Wagner–Tavildar–Viswanath 2008 (arXiv cs/0510095), Wang–Chen–Wu 2010, Oohama, Courtade. I did not find a statement in them that settles any of the attempt's claims, but that is not a full read.

## Claims

1. **[proved]** *(Claim 1 verdict: CONFIRMED.)* The KKT certificate is correct.
   - Woodbury gives $(E+Z)^{-1}=P-PGP$, and $h'(E)[U]=GPUPG$.
   - Stationarity in $Y$ holds identically. Stationarity in $H$ uses $\operatorname{bd}(N)=0$, which is exactly the Berger–Tung KKT system.
   - Complementarity uses $P(\Sigma-E)=B\Sigma$.
   - The Lagrangian is convex because $h$ is matrix-concave. Hence $\min F=F(E,G)=f(B)$.
   - $F(E,G)=f(B)$ holds for *every* $Z\in\mathcal Z(\Sigma)$ with $G=h(E)$.
   - The Wang–Chen bound with $\alpha=(1,1)$ is elementary: it is the chain rule through $Y=X+N$ with $X_1\perp X_2\mid Y$, plus max-entropy. So the converse covers all codes.
2. **[proved]** *(Generalized certificate; this strengthens Claim 1.)* Claim 1 remains true if the block-diagonal $M$ in $N=ELE+M-E$ is replaced by any PSD $M'\in\mathbb R^{n\times n}$ with $M'B=0$ and $\operatorname{bd}(M')=M$. The proof is the same:
   - set $W=PM'P\succeq0$;
   - complementarity holds since $\operatorname{tr}(W(\Sigma-E))=\operatorname{tr}(M'B\Sigma P)=0$;
   - $Y$-stationarity is the same identity;
   - $H$-stationarity uses only $\operatorname{bd}(N')=\operatorname{bd}(ELE)+M-\operatorname{bd}(E)=0$.

   Conversely, any multiplier $W'\succeq0$ of $Y\preceq\Sigma$ in the Wang–Chen program at $(E,h(E))$ has $W'EB=0$, so $M'=EW'E$ has exactly this form. The block-diagonal restriction is therefore a genuine loss whenever both $B_k$ are singular.

   This changes nothing when some $B_k\succ0$: then $M'B=0$ forces the off-diagonal block of $M'$ to vanish. Claims 2 and 5 are unaffected. The weighted-rate obstruction in `2026-12-12-codex-new-r1-a.md` Claim 2 also stands, since there $B\succ0$ forces $M'=0$.
3. **[proved]** *(Claim 2 verdict: CONFIRMED.)* I re-derived every displayed step:
   - $\operatorname{rank}E_{12}=\operatorname{rank}\Sigma_{12}$;
   - the forms of $L_2$, $V=vf^\top$ and $\Delta$;
   - the bound $L_1\Delta^{-1}L_1\preceq L_1$, which gives $\tau^2\le\ell_1(\delta_1-\ell_1)/\delta_1$ and $y\in[0,1]$, using $\delta_1-\ell_1=(1-s)(1-y)$;
   - both Schur complements for the explicit $G$;
   - the reduction to $(|v_1|+\sigma)^2+s\tau^2<1$;
   - $\Phi(y)<1$, using the cube identity, which I checked exactly coefficient by coefficient.

   The sufficient condition $D_2\prec\operatorname{Cov}(X_2|X_1)\Rightarrow B_2\succ0$ is correct, via $E_{22}\succeq(A_{22}+B_2)^{-1}$. The theorem holds in arbitrary $d_1,d_2$, so it includes the vector–scalar case $d_2=1$.

   Minor reporting repairs:
   - (a) The end-to-end script `rank1_check.py` picks the best-conditioned $g$ on a grid that contains the proof's $g$. It does not test the proof's $g$ alone. My Part B/C tests use the proof's $g$ exactly.
   - (b) Rerunning seeds 7 and 11 gives **29**, not 26, of 65 instances in $\mathcal D_3$, with $\max\rho=0.988$ and $\max|{\rm BT}-{\rm WC}|=1.8\times10^{-5}$.
   - (c) The explicit $G$ has margin $O(\ell_1)$ as $\ell_1\downarrow0$, because $1-c=u/(1-g)$ with $u=s(1-s)\ell_1$. This is harmless in exact arithmetic. In floating point, use the proof's separate $\ell_1=0$ branch for tiny $\ell_1$.
4. **[sketch]** *(Claim 3 verdict: CONFIRMED.)* $\operatorname{tr}\tilde D_2\le\delta_2+o(1)$ implies $\tilde D_2\preceq(\delta_2+o(1))I\prec\operatorname{Cov}(X_2|X_1)$, after which Claim 2 applies. The only gap is the continuity step. It is routine: the operational sum-rate function is convex in the distortion targets, hence continuous on the open domain. The label `[sketch]` is appropriate.
5. **[heuristic]** *(Claim 4 verdict: CONFIRMED-WITH-REPAIRS.)* `d3_scan.py 9 60` reproduces exactly: 49 instances in $\mathcal D_3$, $\max r=0.981$, $\max|{\rm BT}-{\rm WC}|=1.5\times10^{-5}$, one failure.

   Repair 1: the failure (trial 9) is **not** "a solver failure at a near-zero-rate point".
   - Its Gaussian sum rate is $0.7856$ nats, and 150 extra DCA starts find no lower value.
   - The block-diagonal certificate is robustly infeasible there: $\min t$ subject to $E-G+tI\succeq0$, $N+G+tI\succeq0$ gives $t^*=0.120$.
   - With a full $M'$ (Claim 2 here), $t^*=-0.061$ and $\|M'_{12}\|=0.44$, so the certificate is feasible. The Wang–Chen bound at the resulting $Z$ equals the Berger–Tung value to 7 digits.

   Repair 2: only 2 of the 49 instances have both precisions singular, so the evidence for the doubly-singular part of $\mathcal D_3$ is thin. The other 47 are one-sided, which is Claim 5's territory.
6. **[conjectural]** *(Claim 5: label correct.)* My reruns are consistent with it: `kkt_onesided.py 2 2 600` gives 0 failures. In my Part B check of the rank-one case with the proof's $g$, 20000 abstract one-sided samples with $d_1,d_2\le4$ and $\sigma$ up to $1-10^{-4}$ gave 0 failures.
7. **[heuristic]** *(Claim 6 verdict: REFUTED as stated.)* The numerical infeasibility is real. `kkt_random.py 2 3000 2` reproduces 14 failures among 1308 valid samples, and my $\min t$ reformulation confirms them with margins $t^*$ up to $0.22$. They are not solver artifacts.

   The conclusion "any proof of tightness on all of $\mathcal D_3$ must therefore use global optimality, not only first-order conditions" does not follow, for two reasons:
   - (i) With the full-$M'$ certificate of Claim 2 here, **all** failures become strictly feasible: 14 of 14 in $d=2$ (seed 2), and 19 of 19 in $d=3$ (seed 3, 1180 valid samples). The worst margin is $t^*\le-5\times10^{-3}$.
   - (ii) Some failures have both $M_k$ of full rank. That forces $B=0$ (realised with $D_k=\Sigma_{kk}$), a rate-zero point that is trivially globally optimal. So the block-diagonal failures were never evidence about local versus global optimality.
8. **[conjectural]** *(New, from this review.)* At every sum-rate KKT point, the generalized certificate of Claim 2 here is feasible. If true, Gaussian Berger–Tung achieves the minimum sum rate on all of $\mathcal D_3$, in every dimension, using first-order conditions only. That would settle the sum-rate question Wang–Chen (2013) leave open.

   Evidence: it was feasible at all $1308+1180$ valid random KKT data sets in $d=2,3$, and at both doubly-singular $\mathcal D_3$ instances of `d3_scan.py` seed 9. This is floating-point SDP evidence, not a proof. The one-sided case, which is Claim 5, is part of this conjecture and is still unproved.

## Details

**Rank-one structure (novelty remark).** $\operatorname{rank}\Sigma_{12}\le1$ holds exactly when $X_1$ and $X_2$ are conditionally independent given a *scalar* Gaussian $W$. To see this, write $\Sigma_{12}=\rho\,\Sigma_{11}^{1/2}uw^\top\Sigma_{22}^{1/2}$ and set $X_k=\sqrt\rho\,\Sigma_{kk}^{1/2}u_kW+N_k$; the noise covariances are PSD since $\rho\le1$. This is the latent-variable structure of Wagner–Tavildar–Viswanath. The attempt does not mention it, and a reviewer will ask whether the WTV/Oohama reduction already gives Claim 2. In my assessment it does not do so directly:
- the covariance constraints act on the whole vector $X_k$, including components independent of $W$, so the reduction to a scalar CEO problem breaks;
- the attempt's $Z^{-1}=G^{-1}-P$ is generally full rank, not the rank-one $Z^{-1}$ of a scalar latent.

Still, a manuscript must discuss this.

**Wang–Chen program numerics are ill-conditioned.** Solving the convex Wang–Chen program at the proof's $Z$ with an interior-point method is unreliable, because $G_1=vv^\top/g+\kappa I$ is nearly rank one and $Z$ is large. In `referee_rank1.out`, some solves return values *above* $f(B)$, by up to $0.33$. That is impossible for a minimum, since $(E,h(E))$ is feasible with value $f(B)$, so it shows solver error, not a gap. I report this in both the raw $Z$ form and a rescaled $R=Z^{-1}$ form.

The reliable check is the certificate itself, evaluated at the computed optimum: $|F(E,G)-f(B)|$, the stationarity residual, $\Lambda\succeq0$ and $W\succeq0$. Across 35 end-to-end instances, 16 of them in $\mathcal D_3$:
- $\max|F-f|=4\times10^{-8}$;
- maximum residual $2\times10^{-7}$, at the KKT tolerance;
- $\min\lambda(\Lambda)=0.09$;
- $\min\lambda(W)\ge-2\times10^{-6}$.

The same caution applies to Claim 4: the agreement to $10^{-5}$ there was obtained with best-conditioned $G$.

## Verification

- `code/referee_rank1.py SEED NB NC` (output `code/referee_rank1.out`, seed 7, NB = 20000, NC = 40).
  - Part A: exact bivariate coefficient expansion of the cube identity over $\mathbb Q$. Result: True.
  - Part B: 20000 abstract one-sided rank-one KKT samples with $d_1,d_2\in\{1,..,4\}$, using the proof's exact $g$. Result: 0 failures. In an earlier run, 10 apparent failures all had $\ell_1\sim10^{-14}$; they are the $O(\ell_1)$ floating-point degeneracy of repair (c).
  - Part C: 35 end-to-end instances with rank-one $\Sigma_{12}$ and $D_2\prec\operatorname{Cov}(X_2|X_1)$, dimensions (2,2), (3,2), (2,1), (1,3), (3,3); 16 of them in $\mathcal D_3$. Each instance gets my own DCA, multiplier SDP, the proof's $G$ and certificate residuals. 5 of the 40 draws were skipped because the multiplier SDP failed.
- `code/referee_fullM.py` (output `code/referee_fullM.out`). It runs the block-diagonal and full-$M'$ certificates on `kkt_random`-style data in $d=2,3$, and on the `d3_scan` seed-9 trial-9 instance.
- Reruns of the attempt's own scripts, reproduced as stated except for the "26" count:
  - `d3_scan.py 9 60`
  - `kkt_random.py 2 3000 2`
  - `kkt_onesided.py 2 2 600`
  - `rank1_check.py 7 25` and `rank1_check.py 11 40`
- None of the floating-point SDP results is certified. Lean was not run, per instructions. The problem is `lean_status: pending`, so there is no frozen statement to check scope against.

**Paper-worthiness (IEEE T-IT bar).**
- Correctness: Claims 1–2 look sound (5/5 pending formalization).
- Novelty: about 3. It is the first $\mathcal D_3$ sum-rate result without a restriction on $r$, but its method is Wang–Chen's bound with an explicit dual.
- Significance: about 2–3. Rank-one $\Sigma_{12}$ with $B_2\succ0$ is a thin family, of measure zero for $d\ge2$, although it contains the vector–scalar two-terminal problem with both constraints active.
- As it stands, this is at most a Note. A Full Paper becomes realistic if Claim 8 here, or Claim 5 plus the doubly-singular case, is proved. That would settle the sum-rate question Wang–Chen leave open on $\mathcal D_3$.

## Dead ends

- **Interior-point evaluation of the Wang–Chen bound at the proof's $Z$.** It is ill-conditioned, both in the $Z$ form and in the rescaled $R=Z^{-1}$ form, giving errors up to $0.33$. I replaced it with direct certificate residuals.
- **Direct search over $Z$ on the seed-9 failure.** Nelder–Mead over block-diagonal $K$ found a well-conditioned $Z$ ($\operatorname{cond}=59$) at which the Wang–Chen bound equals $f(B)$ to $10^{-8}$ (Clarabel and SCS agree). This contradicted the block-diagonal infeasibility and led to Claim 2 here. Scratch scripts were not kept; `referee_fullM.py` reproduces the conclusion.

## References

- Attempts consulted: `2026-12-12-claude-opus-5-5-rank-one-sumrate.md` (target) and `2026-12-12-codex-new-r1-a.md` (its lifting criterion; its Claim 2 is unaffected by Claim 2 here).
- J. Wang, J. Chen, *IEEE T-IT* 59(6):3693–3708, 2013 (published PDF, Sec. IV-B, pp. 3701–3702).
- J. Wang, J. Chen, *IEEE T-IT* 60(9):5533–5552, 2014 (published PDF, Sec. III, Thm 5, Lemma 1, Thms 7–10).
- A. B. Wagner, S. Tavildar, P. Viswanath, *IEEE T-IT* 54(5):1938–1961, 2008 (cited for the scalar-latent structure; not re-read).
- J. Chen, H. Sun, Y. Xu, arXiv:2612.09050v1 (abstract only).
- Novelty searches (web): "vector Gaussian two-terminal source coding sum rate Berger-Tung tight covariance distortion"; "vector Gaussian two-terminal … 2016–2025 Xu Wang Chen sum rate"; "arXiv vector Gaussian multiterminal source coding sum rate optimality … 2023–2025"; "Gaussian two-terminal one vector one scalar source both distortion constraints". None found a result covering rank-one $\Sigma_{12}$ in $\mathcal D_3$ or the full-$M'$ certificate. I make no priority claim beyond these searches.
