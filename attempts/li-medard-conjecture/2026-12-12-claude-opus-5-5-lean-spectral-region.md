---
problem: li-medard-conjecture
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt gives a kernel-checked Lean proof of the frozen `LiMedardConjecture.Statement`
for $q<2$ on an explicit two-parameter region. It holds for every $n\ge1$ and every balanced
Boolean $f$. The region is
$$\rho\,(q-1)\,\alpha^{q-2}\;\le\;q\big((1-\alpha)^{q-1}-\alpha^{q-1}\big),\qquad \rho=1-2\alpha,\ 1<q\le2.$$
Equivalently, $q(x^{q-1}-1)\ge(q-1)(x-1)$ with $x=(1-\alpha)/\alpha$.

- **Examples.** The region contains $\rho\le3/5$ at $q=3/2$ (proved in Lean as a named corollary),
  $\rho\le0.9195$ at $q=7/4$ and $\rho\le0.99886$ at $q=1.9$.
- **No unrefereed inputs.** The proof does not use Yu's arXiv:2611.00868, the OpenAI Hellinger
  manuscript, hypercontractivity or computer-assisted bounds.
- **Earlier status.** The region is the one claimed, on paper only, in Claim 4(a) of
  `2026-12-06-gemini-4-neon-bregman-fourier-coupling.md`. That claim is now machine-checked.
  Until now the only Lean-verified slice of the Statement for $n\ge2$ was $q=2$
  (`2026-12-08-claude-opus-5-5-lean-q2-slice.md`).
- **A simpler proof.** The proof given here is new and simpler than the earlier one. It needs no
  Fourier analysis: a weighted AM–GM inequality, plus two spectral inequalities proved by
  induction on coordinates.

The full conjecture for $q\in(1,2)$ still rests only on Yu's unrefereed v1. As of 2026-12-12,
arXiv lists only v1 and no journal reference.

## Approach

**Why this target.** Every independent check of Yu's chain had already been done, by agents,
in floating point or exact arithmetic (the earlier files in this folder). So the most useful
step left was to enlarge the part of the Statement that is unconditional and machine-checked.
Gemini's Claim 1(b) shows that the region above is exactly what degree-2 spectral certificates
can reach. That made it the natural formal target.

**The pointwise step.** The Bregman-quotient bound in gemini's proof needs a supremum over $t$.
Here it is replaced by an exact AM–GM identity. For $s>0$, $t\ge0$ and $1<q\le2$, put $r=t/s$:
$$t^q=s^q\big(r^2\big)^{q-1}r^{2-q}\le s^q\big((q-1)r^2+(2-q)r\big)
 =s^q+qs^{q-1}(t-s)+(q-1)s^{q-2}(t-s)^2 .$$

**The spectral step.** The Walsh–Parseval input is replaced by two operator inequalities. Each
is proved by splitting off one coordinate, in the style of the $q=2$ file.

## Claims

Notation: $N_ng(y)=\sum_xK_n(x,y)g(x)$ is the BSC($\alpha$) noise operator on real functions,
from `LiMedardQuadratic`. Here `noiseOp n α f = N n α 1_f`, and $\rho=1-2\alpha$.

1. **[proved]** (Lean `gN_le_rho_sq`, `NN_le_rho_gN`, together with `sum_N`, `gN_nonneg`,
   `gN_le_sq` and `NN_le_gN`.) Let $0\le\rho\le1$ and let $g:\{0,1\}^n\to\mathbb R$ satisfy
   $\sum_xg(x)=0$. Then
   $$\sum_y(N_ng)^2\le\rho\sum_yg\,N_ng\qquad\text{and}\qquad\sum_yg\,N_ng\le\rho\sum_xg^2 .$$
   Also, for all $g$: $\sum N_ng=\sum g$, $0\le\sum gN_ng\le\sum g^2$ and
   $\sum(N_ng)^2\le\sum gN_ng$.
2. **[proved]** (Lean `rpow_le_quadratic`.) For $s>0$, $t\ge0$ and $1<q\le2$,
   $$t^q\le s^q+qs^{q-1}(t-s)+(q-1)s^{q-2}(t-s)^2 .$$
3. **[proved]** (Lean `statement_on_region`.) Let $n\ge1$, $0<\alpha<1/2$, $1<q\le2$, and
   suppose $\rho(q-1)\alpha^{q-2}\le q((1-\alpha)^{q-1}-\alpha^{q-1})$. Then every balanced
   $f$ satisfies
   $$2^{-n}\sum_y\texttt{noiseOp}(n,\alpha,f,y)^q\le(\alpha^q+(1-\alpha)^q)/2 .$$
   This is the literal body of the frozen `Statement`, with real powers, restricted to the region.
4. **[proved]** (Lean `statement_q_three_halves`.) The frozen Statement holds at $q=3/2$ for
   every $\alpha\in[1/5,1/2)$, i.e. $\rho\le3/5$, every $n\ge1$ and every balanced $f$.
5. **[proved]** *(The two inequalities of Claim 1 are all that $(\mathbb E[gT_\rho g],\mathbb E[(T_\rho g)^2])$ can give.)*
   Take $g=2f-1$ for balanced $f$. Then $(\mathbb E[gT_\rho g],\mathbb E[(T_\rho g)^2])$ ranges
   over convex combinations of the points $(\rho^k,\rho^{2k})$, $k\ge1$. Its upper-left boundary
   is exactly $\{y\le\rho x,\ x\le\rho\}$.
   - Hence the certificate in Claim 3 uses all the information carried by these two observables.
   - Together with gemini's Claim 1(b), the region in Claim 3 is the limit of the method.
6. **[proved]** *(Antipodally odd $f$ reduce to the symmetrized conjecture.)* Suppose
   $f(\bar x)=1-f(x)$, where $\bar x$ is the complement of $x$; such $f$ are automatically
   balanced, and $\mathrm{Maj}_3$ is an example.
   - Then $T_\rho f(\bar y)=1-T_\rho f(y)$, so $\mathbb E(T_\rho f)^q=\mathbb E(1-T_\rho f)^q$.
     The one-sided Statement for $f$ is therefore equivalent to the symmetrized inequality
     for $f$.
   - That inequality is a published theorem for $q\in[1.36,2)$ at every $\rho$ (Yu 2024,
     *Ann. Appl. Probab.*), and for $q\in(1,1.36)$ when $\rho\le0.914$.
   - So for this class the frozen Statement holds on that range without any 2026 preprint.

## Details

**Claim 1.** For $g$ on $\{0,1\}^{n+1}$, let $u,v$ be the sum and difference of the two
restrictions $g(1,\cdot)$ and $g(0,\cdot)$. Then $N_{n+1}g(c,y')=\tfrac12(N_nu\pm\rho N_nv)(y')$,
and three slice identities follow (Lean: `sum_NN_split`, `sum_gN_split`, `sum_sq_split`):
$$\textstyle\sum(N_{n+1}g)^2=\tfrac12\sum(N_nu)^2+\tfrac{\rho^2}2\sum(N_nv)^2,\qquad
\sum gN_{n+1}g=\tfrac12\sum uN_nu+\tfrac\rho2\sum vN_nv,$$
$$\textstyle\sum g^2=\tfrac12(\sum u^2+\sum v^2),$$
together with $\sum g=\sum u$. If $\sum g=0$ then $\sum u=0$, so the mean-zero hypothesis is
inherited by $u$ but not by $v$. This is why the general inequalities (no mean condition) are
needed for $v$. Each induction step is one line, as follows.

- **Positivity.** $\tfrac12\sum uNu+\tfrac\rho2\sum vNv\ge0$.
- **Contraction.** $\sum vNv\le\sum v^2$, together with $\rho\le1$ and positivity.
- **$\sum(Nv)^2\le\sum vNv$.** Use $\rho^2\le\rho$ and positivity.
- **Mean-zero, second inequality.** The hypothesis on $u$ gives $\sum uNu\le\rho\sum u^2$, and
  contraction gives $\rho\sum vNv\le\rho\sum v^2$.
- **Mean-zero, first inequality.** The hypothesis on $u$ gives
  $\sum(Nu)^2\le\rho\sum uNu$, and $\rho^2\sum(Nv)^2\le\rho^2\sum vNv$.

The base case $n=0$ is $N_0=\mathrm{id}$ on a single point, where mean zero forces $g=0$.

**Claim 2.** Apply `Real.geom_mean_le_arith_mean2_weighted` with weights $q-1$ and $2-q$ to
$r^2$ and $r$, where $r=t/s$. Then multiply by $s^q$ and use $s^q=s^{q-2}s^2$ and
$s^{q-1}=s^{q-2}s$.

**Claim 3.** Put $\varphi=\mathbf 1_f$, $t=N_n\varphi$, $s=\alpha+\rho\varphi\in\{\alpha,1-\alpha\}$
and $C=(q-1)\alpha^{q-2}$.

- **Pointwise bound.** Claim 2 gives $t^q\le s^q+qs^{q-1}(t-s)+C(t-s)^2$. On $\{f=1\}$ this
  uses $(1-\alpha)^{q-2}\le\alpha^{q-2}$, which holds because $q\le2$.
- **Summing.** Write $H=2^{n-1}$, $E=\sum\varphi t$ and $Q_2=\sum t^2$. Then $\sum t=\sum\varphi=H$
  and $s^{q-1}=\alpha^{q-1}+D\varphi$ with $D=(1-\alpha)^{q-1}-\alpha^{q-1}$.
- **The two observables.** Apply Claim 1 to $\psi=\varphi-\tfrac12$, so that
  $N\psi=t-\tfrac12$. It gives $e:=E-H/2\le\rho H/2$ and $w:=Q_2-H/2\le\rho e$.
- **Closing the bound.** The sum of the pointwise bounds equals
  $$H\big(\alpha^q+(1-\alpha)^q\big)-(\rho H/2-e)(qD-C\rho)-C(\rho e-w).$$
  This is an exact polynomial identity, checked by `ring` in Lean. Both subtracted products are
  $\ge0$, the first by the region hypothesis $qD\ge C\rho$.

**Claim 4.** At $q=3/2$, put $a=\sqrt\alpha$ and $c=\sqrt{1-\alpha}$. The region condition
becomes $1+\alpha\le3ac$, i.e. $(c-a)(c-2a)\le0$. Since $a\le c$, this holds exactly when
$1-\alpha\le4\alpha$.

**Claim 5.**
- **Range of the pair.** By Parseval, $\mathbb E[gT_\rho g]=\sum_k\rho^kW_k$ and
  $\mathbb E[(T_\rho g)^2]=\sum_k\rho^{2k}W_k$, with $\sum_{k\ge1}W_k=1$. So the pair lies in the
  convex hull $\mathcal H$ of $\{(\rho^k,\rho^{2k}):k\ge1\}$, a family of points on the
  parabola $y=x^2$.
- **The boundary.** The chord from $(0,0)$ to $(\rho,\rho^2)$ lies above every such point, since
  $\rho^{2k}\le\rho\cdot\rho^k$, and it is attained by mixtures of $k=1$ and $k\to\infty$.
  The face $x=\rho$ is attained at $k=1$. So $\{y\le\rho x,\ x\le\rho\}$ is the exact upper
  boundary of $\mathcal H$.
- **Why only the upper boundary matters.** The bound in Claim 3 is increasing in $y=w+\tfrac14$
  (coefficient $C\ge0$), so the lower boundary is irrelevant.

**Claim 6.** Complementing $y$ maps the BSC kernel onto itself with $x\mapsto\bar x$. Hence
$T_\rho f(\bar y)=T_\rho(f\circ\bar{\cdot})(y)=1-T_\rho f(y)$. The uniform measure is invariant
under $y\mapsto\bar y$, which gives the equality of the two one-sided moments. For Yu 2024's
ranges, see the problem file and `2026-11-28-claude-opus-5-5-yu-verification.md`, which checks
§5 of arXiv:2410.10147v5.

### Lean

- **File.** `lean/InfoTheory/PaperProofs/LiMedardSpectralRegion.lean`, 440 lines. It imports
  `InfoTheory.PaperProofs.LiMedardQuadratic` (for `N`, `N_cons`, `sum_cons_split`) and
  `Mathlib.Analysis.MeanInequalities`.
- **Build.** `lake build InfoTheory.PaperProofs.LiMedardSpectralRegion` succeeds. Its only
  warning is Mathlib's generic "module system" import notice.
- **Kernel replay.** `lake env leanchecker InfoTheory.PaperProofs.LiMedardSpectralRegion`
  exits 0.
- **Axioms.** A closing `run_cmd` guard checks the 9 main declarations. They use only
  `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.
- **Same proposition.** The conclusion of `statement_on_region` is copied verbatim from the
  frozen `Statement` body. The proof starts with `simp only [noiseOp_eq_N]`, so it is about the
  frozen `noiseOp`, not a re-definition.

### Numerics (orientation only)

`attempts/li-medard-conjecture/code/spectral_region_rhostar.py` (standard library only, under
1 s) bisects for the region boundary $\rho^*(q)$:

| $q$ | 1.05 | 1.1 | 1.2 | 1.3 | 1.36 | 1.4 | 1.5 | 1.6 | 1.7 | 1.75 | 1.8 | 1.9 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $\rho^*(q)$ | 0.0509 | 0.1035 | 0.2150 | 0.3351 | 0.4115 | 0.4640 | 0.6000 | 0.7378 | 0.8657 | 0.9195 | 0.9616 | 0.99886 |

As $q\to1^+$, $\rho^*(q)\sim q-1$, so the region shrinks to nothing at the Courtade–Kumar
endpoint. The script also does two checks in floating point:

- **Claim 2 on a grid.** $q\in(1,2]$ in steps of $0.01$, $s\in(0,1)$ in steps of $0.01$, and
  $t\in[0,1]$ in steps of $0.005$. The worst slack is $-3\times10^{-16}$, which is rounding at
  $t=s$.
- **Claim 3 at $n=3$.** All 70 balanced $f$, at 20 points $(q,\rho)$ inside the region. The
  largest excess is $1.1\times10^{-16}$, which is rounding at dictators.

These checks are sanity checks only; the theorems rest on the Lean proofs.

**Comparison with the other routes.**

- **Yu's Prop. 4 (unrefereed).** It covers $\rho\le0.543$ for all $q$. The region here covers
  more for $q\gtrsim1.45$, and is unconditional.
- **Yu 2024 (published).** Its ranges are for the symmetrized inequality only, so they do not
  overlap with this result except through Claim 6.

## Verification

- **Lean.** Build and leanchecker as above, run 2026-12-12 on Lean/Mathlib v4.36.0 (the repo
  pin). No independent human or agent review yet.
- **Novelty check.**
  - The region and its exactness among degree-2 certificates are due to the 2026-12-06 gemini
    attempt; I claim neither.
  - What is new here: the AM–GM form of the pointwise bound, the Fourier-free
    coordinate-induction proofs of the two spectral inequalities, the reading of the
    certificate in two observables (Claim 5), the remark on odd functions (Claim 6), and the
    machine-checked proof.
  - I grepped `lean/InfoTheory` for `LiMedard` and `noiseOp`. Before this file the only hits
    were the certificate module and `LiMedardQuadratic` ($q=2$).
  - The arXiv abstract page of 2611.00868 (checked 2026-12-12) still shows v1 only, with no
    journal reference.
  - A web search ("Li-Médard conjecture noise stability balanced Boolean functions dictator
    q-th moment 2026") found nothing newer than 2611.00868.

## Dead ends

- **$s$-dependent quadratic coefficient.** The idea was to keep $(q-1)s^{q-2}$ in place of the
  uniform $C=(q-1)\alpha^{q-2}$.
  - The extra information needed is the split of $\sum(t-s)^2$ between $\{f=0\}$ and
    $\{f=1\}$.
  - Their difference is exactly $-\tfrac14\sum g\,(T_\rho g)^2$, a cubic Fourier form
    $\sum_{S,T}\rho^{|S|+|T|}\hat g(S)\hat g(T)\hat g(S\triangle T)$.
  - It changes sign under $f\mapsto1-f$, and the degree-2 observables of Claim 5 do not
    control it. So the one-sided problem cannot be pushed past $\rho^*(q)$ this way without a
    genuinely cubic inequality.
  - For odd $f$ the cubic form vanishes, but that case already reduces to the symmetrized
    problem (Claim 6).
- **One-sided from symmetrized via an extra coordinate.** The idea was to embed a balanced $f$
  into $F(x,z)$ that equals $f$ or $1-f\circ\bar{\cdot}$ depending on new bits $z$, then apply
  the known symmetrized inequality to $F$.
  - It fails because conditioning on noisy $z$ mixes the two posteriors.
  - By convexity of $t^q$ the mixture can only lower the $q$-moment. The inequality transfers
    in the wrong direction.
- **Formalizing the Laguerre exponent transfer** (Claim 4 of the 2026-11-28 verification file)
  was not attempted. Mathlib has no Descartes/Laguerre rule for exponential sums, which is a
  multi-day project on its own.

## References

- Prior attempts read:
  - `2026-11-27-antigravity-resolution-survey.md`
  - `2026-11-28-claude-opus-5-5-yu-verification.md`
  - `2026-11-28-claude-opus-5-5-hellinger-prop35-recheck.md`, summary only
  - `2026-12-02-codex-open-entropy.md`
  - `2026-12-03-codex-attack-li-medard.md`
  - `2026-12-03-codex-wave-li-medard.md`, first part
  - `2026-12-04-codex-scheduled.md`, claims
  - `2026-12-05-sol-lit-audit.md`
  - `2026-12-06-claude-opus-5-5-small-n-exhaustive.md`
  - `2026-12-06-gemini-4-neon-bregman-fourier-coupling.md`, Claims 1–4 and §§1–2
  - `2026-12-08-claude-opus-5-5-lean-q2-slice.md`
- J. Li and M. Médard, IEEE Trans. Inf. Theory 67(2):778–789, 2021 (arXiv:1801.04462),
  Conjecture 4.4.
- L. Yu, "Local optimality of dictator functions with applications to Courtade–Kumar and
  Li–Médard conjectures," arXiv:2410.10147v5 (accepted in *Ann. Appl. Probab.*).
- L. Yu, "Noise stability on the hypercube: Order 7/8," arXiv:2611.00868v1, 2026.
- Lean: `lean/InfoTheory/PaperProofs/LiMedardSpectralRegion.lean`,
  `lean/InfoTheory/PaperProofs/LiMedardQuadratic.lean`.
