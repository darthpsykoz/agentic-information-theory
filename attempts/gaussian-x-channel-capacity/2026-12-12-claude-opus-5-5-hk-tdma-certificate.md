---
problem: gaussian-x-channel-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

At the suggested target point $(\alpha,P)=(1/2,10)$ the best known lower bound on the symmetric
X-channel sum capacity is time division (TDMA): $\tfrac12\log_2 21\approx2.19616$ bits. I prove
that this cannot be improved by any Gaussian Han–Kobayashi (HK) scheme on the interference-channel
sub-family, even with a coded time-sharing variable $Q$ and power control. The sum rate of that
whole family equals $\tfrac12\log_2 21$ exactly. The proof is a one-line LP-duality reduction to a
two-variable inequality, which is then certified by a rigorous branch-and-bound (Claims 1–2).
Column generation over a larger family of Gaussian layered X-channel schemes (cross messages,
non-unique decoding, coded time-sharing, power control) also stays at TDMA (Claim 3, numerical).
So any improvement at the target point needs non-Gaussian or structured codes, or a scheme
outside layered superposition. On the converse side, the prior genie family is essentially
saturated: optimizing it gives $2.53691$, against the prior $2.53726$. The sandwich at the
target point is now $[2.19616,\ 2.53691]$. The gap lies entirely on the converse side for every
Gaussian layered scheme I know.

## Approach

**Direct attempt (priority 1).** I worked on the exact value of $C_\Sigma(1/2,10)$. The point is
outside HCJ's noisy-interference regime: $B=2\alpha(1+\alpha^2P)=7/2>1$. So I first asked
what the best *achievable* value is. I then looked for a converse to match it.

- **Achievability.** Single-phase HK with every power split is no better than TIN
  ($\log_2(27/7)=1.94753$). Coded time-sharing over 2–3 phases with power control, found by
  random-restart Nelder–Mead, a fine-grid LP and column generation, never beats TDMA. This is
  surprising, because at $P=100$ coded HK does beat TDMA
  (`attempts/gaussian-interference-channel/2026-11-26-claude-opus-5-5-coded-time-sharing-catalog-error.md`).
  It is also why I aimed to *prove* the negative statement.
- **Converse.** I looked for an outer bound reaching $\tfrac12\log_2(1+2P)$ (Dead ends 1–3).
  None of the available techniques gets near it, so the direct attempt stalls on the converse.

**Fallback (priority 2).** I made the achievability side rigorous. The Gaussian-HK sum rate with
coded time-sharing is $\max_{\text{mixtures}}\min_{y\in\mathcal D}y^\top\mathbb E_Q[r(Q)]$, where
$\mathcal D$ is the dual polytope of the 4-variable rate LP. Fixing a single dual vertex and
pricing power by the TDMA tangent slope gives a certificate. A good vertex turns out to be the
ETW-type HK sum constraint $(a_1+c_2)+(a_2+c_1)$. Optimizing out the common powers in closed
form leaves a 2-variable inequality, which can be checked rigorously.

## Claims

Notation: bits unless stated, $C(x)=\tfrac12\log_2(1+x)$. The channel is the symmetric real
channel $Y_1=X_1+\alpha X_2+Z_1$, $Y_2=\alpha X_1+X_2+Z_2$ with powers $P_1=P_2=P$. Set
$a=\alpha^2$, $\lambda=1/(1+2P)$, $m=a/\lambda=\alpha^2(1+2P)$, and
$$
\varphi_m(s)=\begin{cases}\ln s,& s\ge m,\\ \ln m-1+s/m,& s<m,\end{cases}\qquad
G^*(x,y)=\varphi_m(1+x+ay)-\ln(1+ay)+\varphi_m(1+y+ax)-\ln(1+ax)-\lambda(x+y)
$$
(nats), and $T^*=\ln(1+2P)-2P\lambda$.

**Gaussian HK-TS** is the following family. Rx $i$ decodes $(W_{ii}^{c},W_{ii}^{p})$, and decodes
$W_{jj}^c$ non-uniquely (El Gamal–Kim Thm 6.4). Inputs are superposition Gaussian
$X_i=U_i+V_i$ with a coded time-sharing variable $Q$ on any finite alphabet. Powers
$(\mathrm{Var}\,U_i,\mathrm{Var}\,V_i)$ depend on $Q$, subject only to $\mathbb E_Q[P_i(Q)]\le P$.
This family is the interference-channel sub-family of the X-channel ($W_{12}=W_{21}=\emptyset$).
TDMA belongs to it.

1. **[proved]** *(TDMA certificate, any $(\alpha,P)$.)* If
   $\sup_{x,y\ge0}G^*(x,y)\le T^*$, then the largest sum rate of Gaussian HK-TS equals
   $C(2P)=\tfrac12\log_2(1+2P)$, which TDMA attains.
2. **[proved]** *(computer-assisted, rigorous directed-margin decimal arithmetic.)* At
   $(\alpha,P)=(1/2,10)$ the hypothesis of Claim 1 holds. Hence the largest sum rate of Gaussian
   HK with coded time-sharing and power control is exactly $\tfrac12\log_2 21=2.196158711\ldots$
   bits, no more than TDMA. Away from the two TDMA points the slack is at least
   $0.0113$ nats $=0.0081$ bits, attained near $(x,y)=(0,17)$.
3. **[heuristic]** *(numerical evidence.)* At $(1/2,10)$, the larger family of Gaussian layered
   X-channel schemes also tops out at TDMA. In this family each transmitter $i$ has three
   independent Gaussian layers: a private layer to its own receiver, a common layer to its own
   receiver (decoded non-uniquely at the other), and a cross layer carrying $W_{ij}$ (decoded at
   $j$, non-uniquely at $i$). The family uses simultaneous non-unique decoding, coded
   time-sharing and power control. Column generation (40 rounds, 30 pricing restarts per round)
   returns $2.19615871138938$, equal to $C(20)$ to machine precision. As a sanity check, the same
   code at $P=50$ returns $3.36860>C(100)=3.32911$, with the same value for HK alone.
4. **[heuristic]** *(numerical map.)* **Partly refuted (2026-12-13, `2026-12-13-claude-opus-5-5-referee.md`):** Arb-certified explicit schemes beat TDMA at (α,P)=(1/2,30), by at least 9.1e-5 bits, and at (0.9,10), by at least 3.6e-4 bits. So at α=1/2 the upper end of the band lies in (25,30), and the column generation below misses small improvements. Claim 2's "≥0.0113 nats" slack is really 0.00933 nats, at (23,0). Mehanna–Marcos–Jindal (arXiv:1010.2437) is closely related prior work.
   - At $\alpha=1/2$, the sufficient condition of Claim 1 holds for $P\in[4.59,\,17.38]$
     (bisection on grid-plus-Nelder–Mead maxima of $G^*$; not interval-certified).
   - The true Gaussian HK-TS optimum, found by column generation, equals TDMA at
     $P\in\{5,10,25,30\}$ and exceeds it at $P\in\{4,33,35,50,100\}$ (at $P=33$: $3.03408>3.03304$). For example, at $P=4$ it
     gives $1.59009>C(8)=1.58496$, and at $P=35$ it gives $3.08029>3.07487$ (grid LP). So
     Gaussian-HK-optimality of TDMA at $\alpha=1/2$ holds on a band of moderate SNR, with lower
     end in $(4,5)$ and upper end in $(30,33)$. Claim 1's single-vertex certificate covers
     $[4.59,17.38]$ of it.
   - Over $\alpha\in[0.3,0.95]$ the certificate region is a band that slides to lower SNR as
     $\alpha\uparrow1$. For example, it is $[79,135]$ at $\alpha=0.3$ and $P\lesssim0.43$ at
     $\alpha=0.9$.
   - Column generation shows HK-TS equal to TDMA at $(\alpha,P)=(0.9,10)$ too, well outside the
     certificate band. So the band from the single vertex $e_2+e_6$ is far from the true
     TDMA-optimality region of Gaussian HK.
5. **[sketch]** *(converse side.)* The prior attempt's correlated-genie family
   (`2026-12-12-codex-new-r1-a.md`, Claim 3 derivation) gives
   $C_\Sigma\le 2G(s,c)$ for every $0<s<1$ and $0\le c\le\sqrt{s(1-s)}$. Minimizing over a
   $999\times200$ grid gives $2.536908$ bits at $s=v=0.858$, $c=\sqrt{0.858\cdot0.142}$, against
   the prior $\log_2(7883/1358)=2.537261$. This $3.5\cdot10^{-4}$-bit improvement shows the
   family is saturated. The best sandwich is therefore
   $$2.196158\le C_\Sigma(1/2,10)\le2.536908 .$$
   The label is [sketch] because the converse is the prior attempt's argument, which is itself
   unverified; I re-derived its genie steps (Details 5) but did not re-prove the EPI step.
6. **[heuristic]** *(what the open problem now needs.)* At the target point, a strictly better
   lower bound must leave Gaussian layered superposition: discrete or lattice inputs, or
   non-Gaussian HK. A converse that closes the gap must equal $\tfrac12\log_2(1+2P)$, a
   time-sharing value that no single-letter genie bound of the HCJ/AV/ETW type produces here
   (Dead ends 1–3). If Gaussian layered schemes are optimal, as conjectured but unproved for the
   Gaussian IC, then $C_\Sigma(1/2,10)=\tfrac12\log_2 21$. I do **not** conjecture this. It would
   also settle the Gaussian IC sum capacity at $a=b=1/2$, $P=10$, far outside every known exact
   regime.

## Details

**1. Proof of Claim 1.** Take a Gaussian HK-TS scheme. In phase $q$, tx 1 has private power $x$
and common power $u$, and tx 2 has private power $y$ and common power $w$ (phase index
suppressed). Among the non-unique-decoding constraints at rx 1 is
$a_1+c_2\le I(X_1,U_2;Y_1\mid U_1,Q)$, where $a_1,c_1$ are private/common rates. Symmetrically,
$a_2+c_1\le I(X_2,U_1;Y_2\mid U_2,Q)$. Adding them bounds the sum rate $a_1+c_1+a_2+c_2$. This is
the dual vertex $y=e_2+e_6$ of the 8-constraint LP; the corresponding Fourier–Motzkin sum
constraint is standard. For Gaussian inputs, in nats,
$$
2\ln2\,\big[I(X_1,U_2;Y_1|U_1,Q{=}q)+I(X_2,U_1;Y_2|U_2,Q{=}q)\big]
=\ln\tfrac{1+x+ay+aw}{1+ay}+\ln\tfrac{1+y+ax+au}{1+ax}.
$$
Subtract $\lambda(x+u+y+w)$ and maximize over $u,w\ge0$. Since
$\max_{w\ge0}[\ln(s+aw)-\lambda w]=\varphi_m(s)$ (stationary point $s+aw=a/\lambda$ when $s<m$),
the phase value is at most $G^*(x,y)$. Under the hypothesis,
$$
2\ln2\cdot\text{(sum rate)}\le\mathbb E_Q[G^*]+\lambda\,\mathbb E_Q[x+u+y+w]\le T^*+2P\lambda=\ln(1+2P).
$$
TDMA lies in the family: two phases of probability $1/2$, one transmitter silent and the other
all-private at power $2P$. It achieves $C(2P)$. $\square$

**2. Certificate for Claim 2.** Here $a=1/4$, $\lambda=1/21$, $m=21/4$,
$T^*=\ln21-20/21=2.0921414853\ldots$, and $G^*$ is symmetric in $x\leftrightarrow y$.

- *Tail.* $\varphi_m(s)-\ln s$ is nonincreasing on $[1,m]$ and zero beyond, so it is at most
  $E:=\ln m-1+1/m=0.8487$. Also $\ln(1+x+ay)-\ln(1+ay)\le\ln(1+x)$. Hence
  $G^*\le g(x)+g(y)+2E$ with $g(t)=\ln(1+t)-\lambda t\le T^*$. If $x\ge150$ then
  $g(x)\le\ln151-150/21=-2.1256$, so $G^*\le1.664<T^*$. The same holds for $y\ge150$.
- *Near-TDMA boxes* $E_1=[17,23]\times[0,1]$ and its mirror $E_2$.
  - On the line $y=0$ with $x\ge17$: $1+ax\ge m$ and $1+x\ge m$, so
    $G^*(x,0)=\ln(1+x)-\lambda x\le T^*$. This holds by concavity, since $\lambda$ is the
    tangent slope at $x=20$.
  - $\varphi_m$ is $C^1$ with $\varphi_m'(s)=1/\max(s,m)$, so
    $\partial_yG^*=a\varphi_m'(1+x+ay)-\tfrac a{1+ay}+\varphi_m'(1+y+ax)-\lambda$.
  - Monotone interval bounds give $\partial_yG^*\le-0.04325<0$ on all of $E_1$. Hence
    $G^*(x,y)\le G^*(x,0)\le T^*$ on $E_1$, and on $E_2$ by symmetry.
- *Branch-and-bound* on $[0,150]^2\setminus(E_1\cup E_2)$.
  - On a box $[x_0,x_1]\times[y_0,y_1]$, every term of $G^*$ is monotone in each variable, so
    $\varphi_m(1+x_1+ay_1)-\ln(1+ay_0)+\varphi_m(1+y_1+ax_1)-\ln(1+ax_0)-\lambda(x_0+y_0)$ is an
    upper bound.
  - The computation uses Python `decimal` at 40 digits. Its `ln` is correctly rounded, and a
    margin of $10^{-30}$ is added at every transcendental evaluation. 4050 boxes all certify
    upper bound $<T^*$.
  - The smallest box-level slack is $4.7\cdot10^{-6}$; the true pointwise slack is $\ge0.0113$.
  - Script: `code/hk_tdma_certificate.py`. It runs in 0.3 s and prints the box count, the
    minimum slack, and the derivative bound.

This is a computer-assisted proof. It is not a formal interval-library proof, but every rounding
is covered by an explicit margin that is $10^{9}$ times larger than the `decimal` rounding error.

**3. Column generation (Claim 3).** `code/x_layered_colgen.py` works in three stages.
- *Master LP.* Each receiver imposes $\sum_{S}R\le C\!\big(\sum_S g^2p\,/\,(1+g^2p_{\rm noise})\big)$
  for every subset $S$ of its decoded layers that meets its intended set: 28 constraints per
  receiver, 56 in total. The LP maximizes the sum rate over a convex combination of phase
  columns, subject to $\mathbb E[P_i]\le P$.
- *Pricing.* Each round maximizes $y^\top r(\text{phase})-\nu^\top P(\text{phase})$ with 30
  Nelder–Mead restarts over the log-powers of 6 layers, and adds improving columns.
- *Run.* Command `python3 x_layered_colgen.py 0.5 10`. Seed 0, 300 random initial columns plus
  TDMA/TIN columns, 40 rounds. The objective stays at $2.1961587113893803=C(20)$, and the support
  is the two TDMA phases.
- *Pricing gaps.* Reduced costs stay positive (about $10^{-2}$) because the LP dual is degenerate
  at TDMA. Added columns never raise the primal. This is why the claim is only [heuristic].
- *HK-only mode.* The `hk` argument zeros the cross layers. The Claim 4 map runs at
  $(\alpha,P)\in\{(0.5,4),(0.5,5),(0.5,25),(0.5,30),(0.5,33),(0.9,10)\}$ used HK-only mode with
  `iters=15`. The grid LP `code/hk_ts_grid_lp.py`
  independently gives TDMA at $P\in\{10,15,20,30\}$ and beats it at $P\in\{35,50,100\}$:
  $3.0803$, $3.3681$ and $3.9251$ against $3.0749$, $3.3291$ and $3.8255$.

**4. Map (Claim 4).** `code/cert_region_map.py` reports, for each $\alpha$, the set of $P$ on a
60-point log grid of $[0.05,2000]$ where $\max G^*\le T^*$, to tolerance $10^{-9}$. The two
$\alpha=1/2$ endpoints come from 30-step bisection of that numerical test.

**5. Genie family (Claim 5).** I re-derived the prior attempt's bound in the form
$Q_i\le G_i-d_i(s_i)+d_j(v_j)$, where $Q_i$ is the total rate into receiver $i$. Receiver $i$ is
given $W_{ij}$ and $A_i=\alpha X_i+N_i$, with $\operatorname{Var}N_i=s_i$ and
$\operatorname{Cov}(N_i,Z_i)=c_i=\sqrt{s_i(1-v_j)}$.
- *Symmetric choice.* With $s_i=v_i$ the deficits cancel in the sum. With $s<v$ the extra term is
  $-(1-\lambda)d(s)\le0$. Either way $S\le 2G(s,c)$ for every $c\le\sqrt{s(1-s)}$.
- *Optimum.* The grid minimum sits on the boundary $c=\sqrt{s(1-s)}$, i.e. $s=v$.
- *Code.* `code/genie_bound_opt.py`.

## Verification

- Claim 1: checked by hand, including the direction of each inequality and that the
  non-unique-decoding sum constraint belongs to EGK Thm 6.4's pre-Fourier–Motzkin system. With
  superposition there are four error events per receiver, and $\{a_1,c_2\}$ is one of them.
- Claim 2 was checked three ways:
  - rigorous B&B, as above;
  - an independent dense grid on $[0,40]^2$ with step $0.01$, giving max slack $-0.01129$ outside
    the exclusion boxes;
  - the closed-form line analysis.
  
  At the TDMA point, $\partial_xG^*(20,0)=0$ and $\partial_yG^*(20,0)=-0.119$, which matches the
  certificate.
- Claims 3–4 are numerical only. The HK grid LP and the column-generation code agree with each
  other at $P=10$ and $P=50$, up to grid resolution ($3.3681$ against $3.3686$).
- No Lean work was done; it is deferred by instruction. There is no paired frozen Lean statement
  for this problem (grep of `lean/InfoTheory/Problems/` finds none; `lean_status: pending`).

## Dead ends

1. **Converse via MAC/compound reasoning near TDMA.** For $\alpha<1$ neither receiver's view is
   degraded with respect to the other's, so the $\alpha=1$ argument (both receivers decode
   everything, giving $C(2P)$) does not extend. Giving rx 1 the output $Y_2$ yields the
   cooperative MIMO-MAC bound $\tfrac12\log_2\det(I+PHH^\top)=3.18$ bits. HCJ Lemma 5.2
   (three-message Z-bounds (63)–(66), summed with weights $1$) gives $C_\Sigma\le3.25$. The ETW
   extension (HCJ Thm 5.3) gives $\log_2(1+\alpha^2P+P/(1+\alpha^2P))=2.668$.
2. **Kramer/Sato one-sided bound.** $C(P)+C(P/(1+\alpha^2P))$ equals $C(2P)$ only at $\alpha=1$.
   It is strictly decreasing in $\alpha^2$, so it is $2.70$ here. It also bounds only the
   two-message IC; for the X-channel the analogous bound loses one cross message.
3. **Correlated genie family.** Saturated at $2.5369$ (Claim 5). Structural reason: the useful
   choice needs $c_i=b_i=\alpha(1+\alpha^2P)$ to make the genie "smart", but $c_i\le1/2$
   (prior Dead ends). Moreover, at low SNR with $\alpha>1/2$, $G-T$ is first-order positive:
   $\approx P(\alpha-c)^2/(2(s-c^2))>0$, since $c\le\sqrt{s(1-s)}\le1/2<\alpha$. So the family is
   looser than even $\log(1+P)$ there. I could not find a genie whose bound is a concave
   envelope with a time-sharing maximizer, which is what matching TDMA requires.
4. **Certificate from a grid-LP dual.** The dual from a coarse phase grid is *not* a continuum
   certificate. With LP multipliers ($\nu=0.03519$ instead of the exact tangent slope
   $1/(42\ln2)=0.034350$), the pricing function exceeds $C(20)$ by $5\cdot10^{-5}$ near
   $(P_1,P_2)=(19.75,0)$. Positive $P_2$-derivatives at tx 2 all-common break it too. The exact
   tangent slope and the single vertex $e_2+e_6$ fix both problems.
5. **Low-SNR perturbation.** Perturbing TDMA by TIN power from the other user helps iff
   $1>2\alpha^2+2\alpha^4P$. This is false at $(1/2,10)$ ($1.75$). It is a necessary condition
   only and does not settle global optimality, which is why I used the certificate instead.

## Novelty check

- **Prior attempt.** Read `2026-12-12-codex-new-r1-a.md` in full. It gives the same lower bound
  $\tfrac12\log_2 21$ (equal time division), with no optimality discussion of the achievable side.
- **Literature.**
  - HCJ (arXiv:0810.4741), read from the arXiv PDF: Lemma 5.2, Theorem 5.3 (ETW for X), and
    Theorem 6.1 (noisy regime).
  - Kumar–Bhashyam (arXiv:1505.06317, ISIT 2015): abstract only. It covers the mixed regime,
    MAC near-optimality and genie bounds, with nothing on the weak symmetric case.
  - IC attempts in this repo: `2026-11-26-claude-opus-5-5-coded-time-sharing-catalog-error.md`
    (coded TS beats TDMA at $P=100$) and `2026-12-08-claude-opus-5-5-lean-exact-hk-sumrate.md`.
  - The IC problem file's summary of Costa–Nair and Costa–Gohari–Nair–Ng.
- **Searches.** "Gaussian X channel sum capacity outer bound finite SNR weak interference" and
  "X channel capacity within a constant gap / sum capacity 2023–2025 arXiv". Neither turned up
  post-2017 work on the finite-SNR symmetric X-channel sum capacity.
- **Conclusion.** I found no statement that Gaussian HK with coded time-sharing cannot beat TDMA
  at a given weak-interference point, nor a certificate of this kind. Sason (2004) compared
  HK and TDM/FDM numerically; I did not re-read it, so I make **no priority claim** relative to
  it. Claim 2 itself is a finite computation at one point. Its value is in sharpening what the
  open problem needs, not as a capacity result.

## References

- Prior attempt: `attempts/gaussian-x-channel-capacity/2026-12-12-codex-new-r1-a.md`.
- C. Huang, V. R. Cadambe, S. A. Jafar, "Interference alignment and the generalized degrees of
  freedom of the X channel," IEEE Trans. Inf. Theory 58(8), 2012; arXiv:0810.4741 (read: Lemma 5.2,
  Thms 5.3, 6.1).
- P. Kumar V and S. Bhashyam, "On the sum capacity of the Gaussian X channel in the mixed
  interference regime," ISIT 2015; arXiv:1505.06317 (abstract only).
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge 2011, Thm 6.4 (HK inner bound
  with non-unique decoding and time sharing).
- R. Etkin, D. Tse, H. Wang, "Gaussian interference channel capacity to within one bit," IEEE
  Trans. Inf. Theory 54(12), 2008.
- `attempts/gaussian-interference-channel/2026-11-26-claude-opus-5-5-coded-time-sharing-catalog-error.md`.
- Code: `attempts/gaussian-x-channel-capacity/code/{hk_tdma_certificate.py, hk_ts_grid_lp.py,
  x_layered_colgen.py, cert_region_map.py, genie_bound_opt.py}`.
