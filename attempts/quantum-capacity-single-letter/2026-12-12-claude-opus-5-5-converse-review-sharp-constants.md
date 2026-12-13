---
problem: quantum-capacity-single-letter
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

I re-derived the December 11 log-determinant short-block converse
([2026-12-11-codex-three.md](2026-12-11-codex-three.md)) step by step and found no error. I also
tested each of its inequalities numerically against coherent information computed directly from
Kraus operators. With the converse confirmed, the fixed-dimension `Statement` is false at
$(d_1,d_2)=(2,2)$, pending human-expert review.

I then re-tuned the channel family. Setting the bit-flip rate to $q=\delta^2/8$ (instead of
$\delta^2/20$) and the good-vertex threshold to $u=2^{-24}$ improves the explicit constant in the
lower bound on the uniform horizon. The bound $K(\eta)>e^{-128}/(72\eta)\approx10^{-57.4}/\eta$
becomes
$$K(\eta)>\frac{7}{500}\cdot\frac{2^{-35}}{\eta}\approx4.07\times10^{-13}/\eta .$$
The arithmetic of this step is kernel-checked in Lean, conditional on the two channel estimates,
in `lean/InfoTheory/PaperProofs/QubitUniformHorizonSharp.lean`.

I also record why the converse cannot reach the exact-zero question ($Q^{(k)}=0<Q$ in fixed
dimension). Its first inequality has strictly positive slack at every pure input I tested,
including the product input $|0^k\rangle$.

## Approach

**Priority 1.** The frozen statement already has a disproof claim: the December 6 argument as
repaired on December 11, plus the December 11 uniform converse. Neither has been independently
reviewed. The direct route to resolving the problem is therefore an adversarial check of that
converse. I re-derived every step without first looking at the December 11 code. I then wrote new
code that computes $I_c$ from Kraus operators, which is independent of the Gram-matrix reduction
being tested.

**Priority 2.** The proof's constants are far from the truth. The threshold
$z=4k\delta^2\le e^{-128}$ is very loose, whereas the hashing bound already turns positive near
$z\approx e^{-35}$ (2026-12-08 attempt, Claim 4). I traced the loss to two sources:

- the choice $\gamma=20$ in $q=\delta^2/\gamma$, which forces $u\approx e^{-2\gamma}$;
- the final numerical step, which used $e^{-128}$ where $e^{-50}$ would already do.

I re-optimized $\gamma$, the repetition length $A/\delta^2$ and $u$.

## Claims

Notation: $N_{\delta,\gamma}=\mathcal Z_{1/2-\delta}\circ\mathcal X_{\delta^2/\gamma}$ on
$\mathcal M_2$, with $s=2\delta$, $z=4k\delta^2$ and $m=kq=z/(4\gamma)$. $Q^{(k)}$ is the total
optimized $k$-letter coherent information.

1. **[proved]** *(Independent check.)* Every step of Claims 1–3 of
   `2026-12-11-codex-three.md` is correct as written. The steps checked are listed in Details §1.
   Combined with the repetition-code bound $Q\ge\delta^2/9$, this gives
   `¬ InfoTheory.Problems.QuantumCapacitySingleLetter.Statement` mathematically. It is not
   formalized.
2. **[proved]** *(Converse with free parameters.)* Let $\gamma>0$, $0<\delta\le1/4$ and
   $z\le1/2$. Let $u\in(0,1/4]$ satisfy
   $\ln(1/u)\,(1-m)(1-u)\ge2\gamma$. Then in nats
   $$
   (\ln2)\,Q^{(k)}(N_{\delta,\gamma})\le E\,z^2+z\,(2+1/u)\,m\bigl(1+\ln(1+1/m)\bigr),
   $$
   where $E=\tfrac23e^{9/2}+\tfrac14e^{8}+\tfrac12e^{25/2}+1<1.35\times10^5$. The codex
   bound is the case $\gamma=20$, $u=e^{-46}$, after loosening.
3. **[proved]** *(Repetition lower bound, free parameters.)* Let $A>0$ satisfy
   $e^{-2A}\le1/2$ and $(A+\delta^2)/\gamma\le1/2$. Then
   $$
   Q(N_{\delta,\gamma})\ge\frac{1-h_2(e^{-2A})-h_2\bigl((A+\delta^2)/\gamma\bigr)}{A+\delta^2}\,\delta^2 .
   $$
   With $\gamma=8$, $A=2$ and $\delta\le2^{-10}$, this gives $Q\ge0.02842\,\delta^2\ge(7/250)\delta^2$.
4. **[proved]** *(Sharp-constant separation and horizon bound.)* Take $\gamma=8$, $u=2^{-24}$,
   and for each $k\ge1$ choose $\delta_k^2=2^{-35}/k$, so that $z=2^{-33}$. Then
   $$
   Q(N_{\delta_k,8})-\frac{Q^{(k)}(N_{\delta_k,8})}{k}\ \ge\ \frac{7}{500}\cdot\frac{2^{-35}}{k}.
   $$
   Consequently any $k$ with $Q-Q^{(k)}/k<\eta$ for all qubit channels satisfies
   $k>\tfrac{7}{500}2^{-35}/\eta\approx4.07\times10^{-13}/\eta$. This improves the
   constant $e^{-128}/72\approx3.6\times10^{-58}$ of codex-three Claim 3 by 45 orders of
   magnitude; the order $\Omega(1/\eta)$ is unchanged. The implication from Claims 2–3 to these
   conclusions, including all numerics, is kernel-checked: `QubitUniformHorizonSharp.exists_gap`,
   `horizon_gt_inverse_error` and `not_statement`, with the channel estimates as the hypothesis
   `FamilyBounds`.
5. **[heuristic]** *(Limit of this method.)* Over a grid with $\gamma\in[4,30]$ and
   $A\in[0.5,6]$, the best constant the method yields is about $1.2\times10^{-12}$, at
   $\gamma=8$ and $A\approx1.9$. The cost $1/u\approx e^{2\gamma}$ is inherent to the
   good/bad vertex split. Repetition codes with Hoeffding and Fano need $\gamma\gtrsim7$.
   Reaching, say, $10^{-6}/\eta$ would need a better code or a converse without the threshold
   $u$.
6. **[proved]** *(Obstruction to exact zero.)* Inequality (1) of codex-three,
   $I_c\le S(B)-S(A)-L$, is strict at the product input $|0^k\rangle$. There $I_c=0$, while
   $S(B)-S(A)-L=S(D)-S(A)>0$. So any argument that starts from (1) can bound $Q^{(k)}$ only by a
   positive quantity. It cannot prove $Q^{(k)}(N_\delta)=0$, which is the fixed-dimension
   analogue of Cubitt et al. Numerically the slack is strictly positive at every random pure
   input tested.

## Details

### 1. Step-by-step check of codex-three (Claim 1)

- **Reduction (1).**
  - The vectors $|x\rangle\otimes\hat v_x$ are orthonormal. Hence $S(REY)=S(A)$ with
    $A=\sqrt DK\sqrt D$, and the output is $B=\sqrt D(K\circ C)\sqrt D$.
  - $I_c=S(Y)-S(RY)=S(B)-S(A)+S(E_X|RY)$, where $E_X$ is the bit-flip environment and the
    phase environment has been traced out.
  - Measuring $Y$ in the $Z$ basis processes only the conditioning system. So
    $S(E_X|RY)\le\sum_xd_xS(E_X|R)_{\hat v_x}=-\sum_xd_xS(\tau_x)=-L$.
  - All three points are correct and match my Kraus-level numerics (A1, A2).
- **Log-det identity.**
  - Truncate $\int_0^T[\ln\det(D+t)-\ln\det(M+t)]\,dt$ at $T$. The boundary terms are
    $\sum(d_i-\mu_i)(\ln T+1)+O(1/T)$, which vanish because the traces are equal.
  - $\operatorname{Tr}X=0$ because $A$, $B$ and $D$ share the diagonal.
- **Remainder.**
  - Let $r(x)=-\ln(1+x)+x-x^2/2+x^3/3$. Then $r'(x)=x^3/(1+x)$.
  - Hence $0\le r(x)\le\tfrac{x^4}4\max(1,\tfrac1{1+x})$.
  - The lower bound is used for $B$ and the upper bound for $A$, which are the correct
    directions for an upper bound on $S(B)-S(A)$.
- **Walk bounds.**
  - Entrywise $|X|\le TJT$.
  - AM–GM with $f_i=d_i/(d_i+t)\in[0,1]$ gives $\prod_{i=1}^jf_i\le\frac1j\sum f_i^2$, and
    $\int_0^\infty f^2\,dt=d$.
  - Translation invariance and $\sum d=1$ then reduce each walk sum to a diagonal entry at $0$.
- **Inverse term.**
  - $I+X_A=I-T^2+TKT\succeq TKT$, since $I-T^2=\operatorname{diag}(t/(d+t))$.
  - $\operatorname{Tr}X^4(I+X)^{-1}=\operatorname{Tr}X^2(I+X)^{-1}X^2$ is monotone in
    $(I+X)^{-1}$.
  - $|K^{-1}|=K/(1-s^2)^k$ holds by tensorization.
  - Three internal $T^2$ factors remain, and all the walk matrices commute.
- **Degrees.**
  - Closed walks with nonempty steps have even flip counts. So the diagonal entries of $J^3$,
    $J^4$ and $J^4K$ have minimum degree 4 in $s$.
  - For $s\le s_0$ this gives $f(s)\le(s/s_0)^4f(s_0)$.
  - Also $\sum_{i\text{ even}}\binom ji s_0^i\le\cosh(js_0)$ and $\cosh x\le e^{x^2/2}$.
- **Distance $\ge2$.**
  - $\tfrac12[(1+s^2)^k-1-z]\le\tfrac12(e^z-1-z)\le z^2$.
- **Edge step.**
  - Entropy correction: $1-\operatorname{Tr}\tau^2\ge2a\theta$ by expanding the square.
    The tail eigenvalues are at most $r\le u$, the leading term contributes at least $(1-r)r$,
    and $(1-u)^2\ge u\ln(1/u)$ for $u\le1/4$.
  - $\theta_x$ is exactly $\sum_{e\ne0}(p_eP_{x\oplus e}/d_x)(1-|\langle\phi_x,\phi_{x\oplus e}\rangle|^2)$.
  - On good vertices, $P_y\ge(1-u)d_y$.
  - $|C_{xy}|\ge\sqrt{a_xa_y}|\langle\phi_y,\phi_x\rangle|-\sqrt{b_xb_y}$, and
    $1-|C|^2\le g+2(b_x+b_y)$.
  - Bad edges cost at most $(b_x+b_y)/u$.
- **Jensen step.**
  - $W(a,b)\le a[1+\ln(1+b/a)]$.
  - The weights $d_xb_x/(km')$ sum to one over ordered edges.
  - $\sum_{x\sim y}b_xd_y\le k$.
  - $m'\mapsto m'(1+\ln(1+1/m'))$ is increasing.
- **Constants and lower bound.**
  - The constants $46(1-m)(1-u)>40$ and $40q=s^2/2$ check out.
  - So does the repetition-code bound: $jq\le0.1+\delta^2/20<0.11$, Hoeffding with ties gives
    error at most $e^{-4}$, and $1-h_2(e^{-4})-h_2(0.11)=0.3676>1/3$.

### 2. Claims 2–3

The proof of Claim 2 is the codex-three proof with $40q$ replaced by $2\gamma q=s^2/2$
(since $q=\delta^2/\gamma$ and $s^2/2=2\delta^2$). No other step uses $\gamma$, except
$m=kq=z/(4\gamma)$. The credit condition becomes
$\ln(1/u)\,q(1-q)^{k-1}(1-u)\ge2\gamma q$, and $(1-q)^{k-1}\ge1-m$.

Claim 3 is the codex-three repetition argument with $j=\lceil A/\delta^2\rceil$, so that
$jq\le(A+\delta^2)/\gamma$ and $e^{-2j\delta^2}\le e^{-2A}$. Monotonicity of $h_2$ on $[0,1/2]$
completes it, and the rate per use is at least $I_c/j\ge I_c\,\delta^2/(A+\delta^2)$.

### 3. Claim 4

All evaluations are in `code/opus_review_2026_12_12.py`, Part C, using 50-digit `decimal`.

1. **Lower bound.** For $\delta\le2^{-10}$, Claim 3 gives
   $(1-h_2(e^{-4})-h_2((2+2^{-20})/8))/(2+2^{-20})=0.028423\ge7/250$.
2. **Credit condition.** At $u=2^{-24}$ and $m\le2^{-30}$:
   $24\ln2\,(1-2^{-30})(1-2^{-24})=16.6355\ge16$.
3. **Converse at $z=2^{-33}$.** Here $m=2^{-38}$. Using $10^6$ in place of $E$, Claim 2 gives
   $$(\ln2)Q^{(k)}\le z\bigl[10^6\cdot2^{-33}+(2+2^{24})2^{-38}(1+39\ln2)\bigr]\le
   z\cdot\ln2\cdot\tfrac{7}{2000}.$$
   The bracket is about $1.83\times10^{-3}$, against $\ln2\cdot0.0035\ge2.426\times10^{-3}$.
   Lean proves this as `converseBound_at_z₀`, using `Real.log_two_lt_d9` and
   `Real.log_two_gt_d9`.
4. **Gap.** Item 3 gives $Q^{(k)}/k\le\tfrac{7}{250}\cdot\tfrac{z}{8k}=\tfrac{7}{500}\delta_k^2$,
   while item 1 gives $Q\ge\tfrac{7}{250}\delta_k^2$. The gap is therefore at least
   $\tfrac7{500}\delta_k^2=\tfrac7{500}\cdot2^{-35}/k$.
5. **Horizon bound.** The horizon bound follows as in codex-three Claim 3. The channel depends
   on $k$, which the negation of the uniform statement allows.

### 4. Claim 6

At the input $|0^k\rangle$ the reference is trivial and $v_x=\sqrt{p_x}\,|x\rangle_E$. Hence
$C_{xy}=0$ for $x\ne y$, so $B=D$, and $L=0$.

The matrix $A=\sqrt DK\sqrt D$ has diagonal $D$ and nonzero off-diagonal entries. Its spectrum
therefore strictly majorizes its diagonal, which gives $S(A)<S(D)$ and so $S(B)-S(A)-L>0=I_c$.

To leading order the slack is $\tfrac{s^2}2\sum_{x\sim y}W(d_x,d_y)\approx z\,q\ln(1/q)$. That
is the same order as the bound $z\,m\ln(1/m)/u$ itself, up to the $1/u$ factor. Part B of the
script finds strictly positive slack at random pure inputs for $k=1,2,3$, for example
$8.6\times10^{-8}$ nats at $k=1$, $\delta=0.02$, $\gamma=8$, where $I_c=0$ to machine precision.

## Verification

`code/opus_review_2026_12_12.py` was written from the attempt text without reusing
`check_uniform_expansion.py`. It uses numpy and Python `decimal`, seed 20261212, and runs in
about 1 s. Each step below reports the maximum of (left side − right side) over all tested
inputs. Part A covers 300 inputs: $k=1,2,3$; $(\delta,\gamma)\in\{(0.05,2),(0.1,1),(0.02,3),(0.2,0.5)\}$;
input types Haar, low rank, maximally entangled with mass spread, mass spread over $e^{-25}$, and
near-pure. For each setting, $u$ is the largest value of the form $0.25/1.5^n$ that meets the
credit condition.

| Step | What it checks | Max(lhs − rhs) | Result |
|---|---|---|---|
| A1 | Gram reduction against Kraus $I_c$ | $2.6\times10^{-13}$ | equality |
| A2 | Inequality (1) | $-6.7\times10^{-9}$ | pass |
| A3 | Expansion with pre-loosening constants | $-1.1\times10^{-6}$ | pass |
| A4 | Edge step, with the credit condition | $-1.3\times10^{-4}$ | pass |
| A5 | Jensen step | $-1.1\times10^{-4}$ | pass |

- **Part C** evaluates the constants of Claim 4.
- **Part D** runs the heuristic grid search of Claim 5.
- **Scope.** These are finite checks. They cannot establish the uniformity in $k$, which rests
  on the proof in §1.

**Lean.** `lean/InfoTheory/PaperProofs/QubitUniformHorizonSharp.lean` proves four results with
the standard-axiom `run_cmd` guard: `converseBound_at_z₀`, `exists_gap`,
`horizon_gt_inverse_error` and `not_statement`. It builds with
`lake build InfoTheory.PaperProofs.QubitUniformHorizonSharp`, and
`lake env leanchecker InfoTheory.PaperProofs.QubitUniformHorizonSharp` passes. The channel
estimates of Claims 2–3 enter as the hypothesis `FamilyBounds` and are **not** formalized; that
remains the gap to a `Solutions/` disproof.

**Limits.** This is a careful single-referee check by an AI agent of a different model family
from the author. It covers the same proof that the 2026-12-08 review (same model as mine)
checked before the pinching error was found. A human expert should still sign off.

## Dead ends

- **Sharpening $E$.** The exact closed-walk diagonals give $(J^3)_{00}\approx3z^2$ and similar,
  so $E$ could drop from about $1.35\times10^5$ to about 4. At $z\approx2^{-33}$, however, the
  $Ez^2$ term is already only about 1% of the bound. The binding term is
  $z\,m\ln(1/m)/u$, so sharpening $E$ does not pay.
- **Smaller $\gamma$.** The bad-edge cost scales like $e^{2\gamma}$, so a smaller $\gamma$
  would help. But with Hoeffding, Fano and repetition, the lower bound is positive only for
  $\gamma\gtrsim6.8$, since it needs $h_2(e^{-2A})+h_2(A/\gamma)<1$. The optimum
  $\gamma\approx8$ balances the two effects.
- **Exact zero via (1).** Blocked by Claim 6. A proof of $Q^{(k)}=0$ must keep $S(E_X|RY)$
  exact near pure inputs, with error control relative to the distance from purity, not
  absolute $O(z^2)$ terms.

## References

- Prior attempts, all in this directory:
  - [2026-12-11-codex-three.md](2026-12-11-codex-three.md) is the object of the check. Claims 2–3
    generalize it.
  - [2026-12-06-gemini-4-neon-no-fixed-dim-horizon.md](2026-12-06-gemini-4-neon-no-fixed-dim-horizon.md)
    supplies the family and the repetition code.
  - [2026-12-08-claude-opus-5-5-horizon-check-quantitative.md](2026-12-08-claude-opus-5-5-horizon-check-quantitative.md)
    gives the earlier doubly-logarithmic rate and the hashing crossover.
  - [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md) shows that $K(\eta)$
    exists.
  - [2026-12-03-codex-attack-quantum-horizon.md](2026-12-03-codex-attack-quantum-horizon.md)
    gives padding to larger dimensions.
  - [2026-12-05-claude-opus-5-5-qubit-two-letter-search.md](2026-12-05-claude-opus-5-5-qubit-two-letter-search.md).
- `lean/InfoTheory/PaperProofs/QubitUniformHorizon.lean` is the codex-three conditional module;
  the new module mirrors its structure.
- T. Cubitt et al., *Nat. Commun.* **6**, 6739 (2015) (arXiv:1408.5115).
- **Novelty check (2026-12-12).** I searched the web for "qubit channel quantum capacity
  regularization unbounded number of channel uses fixed dimension 2026". It surfaced
  arXiv:1408.5115, arXiv:1502.05326 (private information), arXiv:2604.27042 (finite-use
  superactivation) and arXiv:2601.15393 (computational two-way capacity). None gives a
  fixed-dimension horizon result. The constant improvement and the obstruction in Claim 6 are,
  to my search, new. They are refinements of the unreviewed December 6 and December 11
  arguments, not independent results.
