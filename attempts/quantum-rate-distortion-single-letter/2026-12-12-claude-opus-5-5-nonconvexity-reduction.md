---
problem: quantum-rate-distortion-single-letter
date: 2026-12-12
attempter: claude-opus-sweep-3
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is the first attempt in this directory. The single-letter formula
$R_Q(\rho,D)=E_p^{(1)}(\rho,D)$ is false at a given $D$ whenever $D\mapsto E_p^{(1)}(\rho,D)$
lies strictly above its own lower convex envelope there. The reason is that $R_Q$ is
convex and is at most that envelope. For the qubit sources $\rho=\mathrm{diag}(p,1-p)$ I
rewrite $E_p^{(1)}$ as a minimum output entropy and minimize it numerically. Every
optimizer run returns the amplitude-damping value $\mathrm{AD}(p,D)$ to $10^{-9}$. For
$p\le 0.8$ that curve is visibly non-convex. At $p=\tfrac12$, $D=0.3$ it gives
$E_p^{(1)}\approx0.772$, while a rigorous two-letter time-sharing code gives
$\tfrac12E_p^{(2)}\le 0.610$. A rigorous disproof therefore needs one fact:
a certified global lower bound $E_p^{(1)}(I/2,0.3)>0.6097$. I could not prove it. As a
rigorous partial result I prove a lower bound for purifications in which Bob holds no
ancilla.

**Concurrent attempt.** `2026-12-12-codex-new-r1-d.md` landed while I was writing this
file. It claims, labeled [proved], a uniform lower bound $E_p^{(1)}(I/2,D)=1-2D^2/\ln2+o(D^2)$,
and from it a strict two-copy gain for $0<D\le2^{-20}$. That would be a rigorous disproof
in the regime $D\downarrow0$. Its lower bound is exactly the $D\to0$ case of my
Conjecture A (Claim 8), and its upper bound uses the same amplitude-damping channel as my
Claim 3. My numerics (Claim 7) agree with its asymptotics. I have not refereed its proof.
What this file adds on top of it:
- the minimum-output-entropy form (Claim 1);
- the numerical finding that AD is optimal up to $D\approx0.5$, with a non-convexity gap
  of $0.18$ at $D\approx0.29$, far from $D\to0$;
- non-convexity of the AD curve for $p\le0.8$, beyond $p=\tfrac12$ (Claim 9);
- the crossover to isotropic-state values at $D\ge0.6$;
- a single certificate target at moderate $D$, namely $E_p^{(1)}(I/2,0.3)>0.6097$.

## Approach

$R_Q(\rho,\cdot)$ is convex in $D$ by time sharing (Wilde, Datta, Hsieh and Winter, IEEE
T-IT 2013, Remark 5). That remark asserts that "for any finite $k$" the $k$-letter
expression is not convex in $D$, but the only reason it gives is that $E_p$ is not convex in
the state. That does not follow: the minimum over channels can be convex even when $E_p$ is
not. So any genuine non-convexity of the single-letter function, shown by computation or by
proof, is a counterexample to single-letterization. I therefore (i) turned $E_p^{(1)}$ into
a cleaner optimization, (ii) minimized it numerically with auxiliary dimensions up to 12,
(iii) identified the optimizer analytically, and (iv) looked for a certified lower bound.

## Claims

Notation: $h$ is the binary entropy in bits. For $p\ge\tfrac12$ let
$s(D)=(\sqrt{1-D}-p)/(1-p)$, $\mathrm{AD}(p,D)=h\big((1-p)s(D)^2\big)$, and
$D_{\max}=1-\max(p,1-p)^2$.

1. **[proved]** (Minimum-output-entropy form.) For every finite-dimensional source,
   $$E_p^{(1)}(\rho,D)=\min\Big\{S\big(K(\rho)\big):\ K:A\to B\otimes B'\ \text{CPTP},\ 1-F_e\big(\rho,\mathrm{Tr}_{B'}\!\circ K\big)\le D\Big\}.$$
   Equivalently, it is the minimum of $S(RR')$ over broadcast channels $W:A\to B\otimes R'$
   with $1-F_e(\rho,\mathrm{Tr}_{R'}W)\le D$, where $RR'$ is the output of
   $\mathrm{id}_R\otimes\mathrm{Tr}_B W$ on $\psi^\rho_{RA}$.
2. **[proved]** (Non-convexity is enough.) $R_Q(\rho,\cdot)$ is convex and
   $R_Q(\rho,D)\le\breve E(\rho,D)$, the lower convex envelope of $D\mapsto E_p^{(1)}(\rho,D)$.
   More concretely, $E_p^{(2)}(\rho^{\otimes 2},D)\le E_p^{(1)}(\rho,D_1)+E_p^{(1)}(\rho,D_2)$
   whenever $D_1+D_2=2D$. Hence a certified $E_p^{(1)}(\rho,D)>\tfrac12[E_p^{(1)}(\rho,D_1)+E_p^{(1)}(\rho,D_2)]$
   is a disproof in exactly the form the problem file asks for.
3. **[proved]** (Explicit upper bound.) For $p\ge\tfrac12$ and $0\le D\le D_{\max}$,
   $E_p^{(1)}(\rho,D)\le\mathrm{AD}(p,D)$. This value is attained by the amplitude-damping
   channel toward $|0\rangle$ with $\gamma=1-s^2$, with $R'$ the full environment and $B'$
   trivial. The case $p<\tfrac12$ follows by relabeling $|0\rangle\leftrightarrow|1\rangle$.
4. **[proved]** (Zero-rate threshold; both formulas agree there.)
   $R_Q(\rho,D)=E_p^{(1)}(\rho,D)=0$ if and only if $D\ge D_{\max}$. *Problem-file remark:* the
   stated range $D\in(0,1-p)$ does not match $D_{\max}$. For $p<(3-\sqrt5)/2\approx0.382$ the
   range includes distortions at which both sides are trivially $0$. For $p>\tfrac12$ the
   range stops short of $D_{\max}=1-p^2$.
5. **[proved]** (Bob-ancilla-free purifications.) Let $\rho=I/2$. For every qubit channel $N$
   with $1-F_e(I/2,N)\le D\le\tfrac12$ we have $S(N(I/2))\ge h(\tfrac12+D)\ge 1-4D^2$. So every
   single-letter purification with trivial $B'$, i.e. Alice keeps the whole environment, has
   $S(RR')\ge 1-4D^2$. This is strictly above the rigorous time-sharing bound
   $R_Q(I/2,D)\le 1-\tfrac43D$ for all $D\in(0,\tfrac13)$. If the single-letter formula held
   at such a $D$, its minimizer would have to use a nontrivial Bob ancilla $B'$.
6. **[proved]** (Rigorous upper bound on $R_Q$, isotropic case.) Time-sharing between
   $(0,1)$ and the AD point at $D_1=0.6990$ gives
   $R_Q(I/2,D)\le 1-1.3686\,D$ for $D\in[0,0.699]$. For example $R_Q(I/2,0.2855)\le0.6093$,
   and the two-letter code (identity on one copy, AD at $D_1=0.6$ on the other) gives
   $\tfrac12E_p^{(2)}((I/2)^{\otimes2},0.3)\le\tfrac12(1+\mathrm{AD}(\tfrac12,0.6))=0.6097$.
   Proving this needs only the explicit evaluations behind Claim 3. The best rigorous lower
   bound on $R_Q(I/2,D)$ known to me is Devetak–Berger/WDHW (Thm. 12),
   $h(\tfrac12+\sqrt{D(1-D)})$, which equals $0.279$ at $D=0.2855$.
7. **[heuristic]** (Numerical value of $E_p^{(1)}$.) For $p\in\{0.5,0.7,0.9\}$, $D\le0.1$,
   and auxiliary dimensions $(\dim B',\dim R')\in\{(2,2),(2,3),(3,3)\}$, and also for $p=0.5$,
   $D\le0.5$ with $(3,4)$, the best of 25 random-restart SLSQP runs equals
   $\mathrm{AD}(p,D)$ to within $|{\rm diff}|\le 3.4\times10^{-9}$. No run went below it. For
   $p=\tfrac12$, $D\ge0.6$ the optimizer does go below AD: it gives $0.21333$ against
   $0.2193$ at $D=0.6$, and $0.03558$ against $0.04199$ at $D=0.7$, matching the isotropic
   (Werner) state's $E_p$. So $E_p^{(1)}=\mathrm{AD}$ only holds conjecturally on a
   small-to-moderate $D$ range.
8. **[conjectural]** (Conjecture A.) For $p\ge\tfrac12$ and $0\le D\le D_c(p)$, with some
   $D_c(\tfrac12)\in(0.5,0.6)$, $E_p^{(1)}(\rho,D)=\mathrm{AD}(p,D)$.
9. **[heuristic]** (Conditional disproof.) Conjecture A together with Claims 2 and 6 gives
   $R_Q(\rho,D)<E_p^{(1)}(\rho,D)$ for $p=\tfrac12$ on all of $D\in(0,0.699)$. The largest
   gap is $0.183$, at $D=0.2855$ ($0.7925$ vs. $\le0.6093$). By the same reasoning the AD curve
   is non-convex, and the single-letter formula would fail, for $p=0.55,0.6,0.7,0.8$, with
   maximal gaps $0.140,0.102,0.044,0.010$. At $p=0.9$ the gap is below $10^{-4}$, and for
   $p\ge0.95$ the AD curve has no gap below the chord from $(0,h(p))$. The answer to the
   problem would then be **No**, already at blocklength 2, for the isotropic qubit. Only
   Conjecture A at $D=0.3$, or the weaker bound $E_p^{(1)}(I/2,0.3)>0.6097$, is unproved.

## Details

**Claim 1.** Take a purification $|\phi\rangle_{RR'BB'}$ of $\omega_{RB}=(\mathrm{id}\otimes N)(\psi^\rho)$.
Then $H(RR')=H(BB')$, and the state on $BB'$ is $K(\rho)$, where $K:=\mathrm{Tr}_{R'}\circ\,(\text{isometry }A\to BB'R')$.
Every purification of $\omega_{RB}$ arises this way from a Stinespring isometry of $N$
followed by an isometry on the environment. Conversely, every CPTP $K:A\to BB'$ whose
$B$-marginal is $N$ yields a purification of $\omega_{RB}$, namely the Stinespring
dilation of $K$ applied to $\psi^\rho$. Minimizing over $N$ and $K$ jointly gives the
formula. The broadcast form comes from relabeling $R'$ (the environment of $K$) as an
output of $W$. The minimum is attained because purifying dimensions can be bounded
(Terhal et al. 2002) and the feasible set is compact. Achievability of $S(K(\rho))$ is
direct: apply $K^{\otimes n}$, Schumacher-compress $(BB')^n$, decompress, and discard $B'^n$.
This is the protocol behind DHW Theorem 5.

**Claim 2.** Time sharing (WDHW Remark 5) gives convexity of $R_Q$. Subadditivity
$E_p(\omega\otimes\omega')\le E_p(\omega)+E_p(\omega')$ (take product purifications)
together with the product channel $N_1\otimes N_2$ gives the two-letter inequality. The
average distortion of a product channel is the mean of the per-copy distortions, since
entanglement fidelity is computed per copy. With $R_Q=\lim\frac1nE_p^{(n)}$ (DHW 2013),
$R_Q\le\breve E$ follows. If $R_Q(D)=E_p^{(1)}(D)$ held, then $E_p^{(1)}(D)\le\breve E(D)\le E_p^{(1)}(D)$,
so a strict gap $E_p^{(1)}>\breve E$ is a contradiction.

**Claim 3.** The AD Kraus operators are $A_0=\mathrm{diag}(1,s)$ and $A_1=\sqrt{1-s^2}\,|0\rangle\langle1|$,
with $s\in[0,1]$. Then $F_e=\sum_j|\mathrm{Tr}\rho A_j|^2=(p+(1-p)s)^2$, so $D=1-(p+(1-p)s)^2$.
The output is $N(\rho)=\mathrm{diag}(1-(1-p)s^2,(1-p)s^2)$. Take $K=N$ (trivial $B'$), so
that $S(K(\rho))=h((1-p)s^2)$, and use Claim 1. At $s=0$ the distortion is $D_{\max}$ and the
rate is $0$.

**Claim 4.** If $D\ge D_{\max}$, the replacement channel onto the dominant eigenvector gives
a product $\omega_{RB}$, so $E_p^{(1)}=0$ and therefore $R_Q=0$. If $D<D_{\max}$, then
$R_Q\ge R_{ea}=\tfrac12\min I(R;B)$ (DHW 2013). The minimum is attained over a compact set.
$I(R;B)=0$ only for product $\omega_{RB}=\rho\otimes\sigma$, which means $N$ is a replacement
channel. Its distortion is $1-\sum_i\lambda_i^2\sigma_{ii}\ge1-\lambda_{\max}^2=D_{\max}>D$,
which is infeasible. Hence $R_Q>0$, and so $E_p^{(1)}\ge R_Q>0$.

**Claim 5.** Write $N$'s Kraus operators as $A_j=c_jI+T_j$ with $\mathrm{Tr}\,T_j=0$. For
$\rho=I/2$, $\mathrm{Tr}(\rho A_j)=c_j$, so $F_e=\sum_j|c_j|^2$. Trace preservation gives
$\sum_j\|T_j\|_2^2=2-2\sum_j|c_j|^2=2(1-F_e)\le2D$. Using $\sum_jA_j^\dagger A_j=I$,
$$N(I/2)-I/2=\tfrac12\sum_j\big(A_jA_j^\dagger-A_j^\dagger A_j\big)=\tfrac12\sum_j\big(T_jT_j^\dagger-T_j^\dagger T_j\big),$$
because the $c_j$ cross terms cancel. Its trace norm is at most
$\tfrac12\sum_j2\|T_j\|_2^2\le2D$. A traceless $2\times2$ Hermitian matrix with eigenvalues
$\pm x$ has trace norm $2x$, so $x\le D$ and $S(N(I/2))\ge h(\tfrac12+D)$ for $D\le\frac12$.
The bound $h(\frac{1+t}{2})\ge1-t^2$ with $t=2D$ gives $1-4D^2$. Finally, $1-4D^2>1-\tfrac43D$
if and only if $D<\tfrac13$. The upper bound $1-\tfrac43D$ comes from time sharing between
Schumacher coding (rate $1$, $D=0$) and discarding (rate $0$, $D=\tfrac34$). With $B'$
trivial, $S(RR')=S(BB')=S(B)=S(N(I/2))$.

**Claim 6.** These are exact evaluations of $h$ at explicit points, with $s=2\sqrt{1-D}-1$
for $p=\tfrac12$:
- $\mathrm{AD}(\tfrac12,0.6)=h(0.035089)=0.2193$.
- $\mathrm{AD}(\tfrac12,0.699)=0.0434$, so the slope is $(1-0.0434)/0.699=1.3686$.

`ad_hull_gap.py` reproduces them on a 200001-point grid in $s$. The two-letter code is
the identity on copy 1 ($D=0$, $E_p=1$) and AD at $D=0.6$ on copy 2. Its average
distortion is $0.3$ and its rate is $(1+0.2193)/2=0.6097$.

**Claims 7–9.** These come from the code in this directory:
- `ep1_numerics.py` parametrizes the Stinespring isometry
  $U:\mathbb C^2\to\mathbb C^2_B\otimes\mathbb C^m_{B'}\otimes\mathbb C^r_{R'}$ by
  $U=X(X^\dagger X)^{-1/2}$. It minimizes $S(\mathrm{Tr}_{R'}U\rho U^\dagger)$ subject to
  $F_e\ge1-D$ (SLSQP, `ftol=1e-10`, up to 400 iterations).
- `small_D_scan.py` runs seed 7 with 25 restarts for each $(p,m,r,D)$ and compares the
  result with $\mathrm{AD}$.
- `werner_ep.py` (seed 3, 4 restarts, $\dim R'=\dim B'=4$, BFGS) gives upper bounds on $E_p$
  of the isotropic state $(1-D)\Phi+\frac D3(\text{other Bell states})$, which is the point
  WDHW Fig. 2 uses.

Output of `python3 ep1_numerics.py 0.5 3 4 2 6`, columns $D$, $\min S$, $F_e$:
```
0.02 0.99886 0.98 | 0.05 0.99296 0.95 | 0.1 0.97247 0.9 | 0.15 0.93939 0.85 | 0.2 0.89449 0.8
0.3 0.77218 0.7   | 0.4 0.61186 0.6   | 0.5 0.42225 0.5 | 0.6 0.21333 0.4   | 0.7 0.03558 0.3
```
Up to $D=0.5$ these are $\mathrm{AD}(\tfrac12,D)$ to all printed digits. At $D=0.6$ and $0.7$
they match the isotropic-state $E_p$ from `werner_ep.py`:

| $D$ | 0.05 | 0.1 | 0.2 | 0.3 | 0.4 | 0.5 | 0.6 | 0.7 |
|---|---|---|---|---|---|---|---|---|
| $E_p$(isotropic) $\le$ | 0.99915 | 0.99631 | 0.98269 | 0.95256 | 0.7449 | 0.46075 | 0.21333 | 0.03558 |
| AD | 0.99296 | 0.97247 | 0.89449 | 0.77218 | 0.61186 | 0.42225 | 0.2193 | 0.04199 |

So the depolarizing channel is far from optimal for small $D$. For $D\le0.5$, the
single-letter optimum is the non-unital AD channel, which does not respect the source's
$SU(2)$ symmetry. Because $E_p$ is not convex, the twirling argument that works for the EA
and classically-assisted functions does not apply here. Output of `small_D_scan.py`
(columns $p,m,r,D$, numerical minimum, AD, difference): every one of the 45 rows has
$|\text{num}-\text{AD}|\le3.4\times10^{-9}$. Two sample rows:
`0.5 3 3 0.005 num 0.999928 AD 0.999928 num-AD 3.35e-09` and
`0.9 2 2 0.1 num 0.1617424 AD 0.1617424 num-AD -4.86e-11`.

Output of `ad_hull_gap.py`, with the chord taken from $(0,h(p))$ to the AD curve and
restricted to $[0,D_1]$:
```
p=0.5:  slope 1.3686 to D1=0.6990; max gap 0.1832 at D=0.2855 (AD=0.7925, chord=0.6093)
p=0.55: slope 1.4742 to D1=0.6323; max gap 0.1395 at D=0.2518
p=0.6:  slope 1.5893 to D1=0.5591; max gap 0.1016 at D=0.2171
p=0.7:  slope 1.8704 to D1=0.3946; max gap 0.0436 at D=0.1459
p=0.8:  slope 2.2962 to D1=0.2114; max gap 0.0100 at D=0.0746
p=0.9:  slope 3.1818 to D1=0.0264; max gap <1e-4
p>=0.95: no gap below the chord from (0,h(p))
```

**Perturbative picture behind Conjecture A near $D=0$ ($p=\frac12$) [heuristic].** Write the
purification as $\sqrt{1-D}\,|\Phi\rangle_{RB}|\chi\rangle_{B'R'}+\sqrt D\,|\tau\rangle$ with
$(\langle\Phi|\otimes I)|\tau\rangle=0$.
- If $\chi$ is a product state, the $\sqrt D$ cross terms only couple the
  eigenvalue-$\tfrac12$ block to the kernel. When the Schur complement vanishes, the rank
  stays 2, and the in-block splitting is $O(D)$ by the isometry constraint. That gives an
  entropy loss of $O(D^2)$, the same order as AD.
- If $\chi$ has Schmidt weight $\mu$ on $B'R'$, the zeroth-order cost is $+h(\mu)$.
  Second-order splitting of the degenerate blocks gains at most $O(D)$. Since
  $h(\mu)\gg D$ for $\mu\gtrsim D$, this case is worse.

So one expects $E_p^{(1)}(I/2,D)=1-\Theta(D^2)$. By contrast, $R_Q(I/2,D)\le1-1.3686D$.

## Verification

- The algebra in Claims 1–5 was checked by hand. The identity in Claim 5 is exact.
- The numbers in Claims 3 and 6 were recomputed independently in `ad_hull_gap.py` and
  `small_D_scan.ad`.
- The optimizer values were cross-checked across three auxiliary-dimension pairs and two
  independent scripts (`ep1_numerics.py` and `werner_ep.py`).
- The numerics give only feasible points, i.e. upper bounds on $E_p^{(1)}$. They do **not**
  certify a minimum. That is why Claims 7–9 carry the labels they do.
- No Lean formalization: the problem has no frozen statement yet (`lean_status: pending`,
  and there is no `lean/InfoTheory/Problems/` module). The quantity also depends on
  minimizing von Neumann entropies over channels of unbounded dimension, which `Core.Quantum`
  does not cover.

## Dead ends

- **Entropic lower bounds cannot separate $E_p^{(1)}$ from $R_Q$.** These chains bound
  $S(BB')$ from below:
  - $S(BB')\ge S(B)-S(B'|R')$;
  - $S(RR')\ge1-S(R'|B')$, using $\omega_{B'R'}=(1-D)\chi+D\tau_E$; the cross terms vanish;
  - monogamy of squashed entanglement: $-S(R'|R)\le E_{sq}(R{:}R')\le1-E_{sq}(R{:}B)$.

  Optimized, they collapse to $\tfrac12I(R;B)$ (the EA bound, about $0.32$ at $D=0.3$) or to
  $1-E_{sq}$-type bounds. All of these also bound the regularized $R_Q$, so they can never
  exceed the time-sharing chord. A useful lower bound has to use the qubit dimension of a
  single letter in a non-tensorizing way, as Claim 5 does.
- **Squared-concurrence monogamy.** With $R$ a qubit, $C^2(R{:}R')\le1-(1-2D)^2\approx4D$.
  That gives only $-S(R'|R)\lesssim h(D)$, which is $O(D\log\frac1D)$ and too weak against a
  linear chord.
- **Dropping the marginal constraint $\omega_R=I/2$.** Minimizing $H(\lambda)$ over Schmidt
  spectra of $RR'|BB'$ subject only to fidelity $\ge1-D$ with $\Phi_{RB}$ gives
  $h(\tfrac12+\sqrt{D(1-D)})$, which is $0.25$ at $D=0.3$. This is useless: the marginal
  constraint is essential.
- **Twirling.** The symmetrization that single-letterizes the EA and classically-assisted
  functions for the isotropic source (WDHW Thms. 11–12) fails because $E_p$ is not convex.
  The numerics confirm that the symmetric (depolarizing) channel is far from optimal for
  small $D$.

## Follow-up (most promising)

Certify $E_p^{(1)}(I/2,0.3)>0.6097$. The margin is about $0.16$, since Conjecture A gives
$0.772$. That single certificate disproves the problem at $n=2$. A promising template is
the computer-assisted method of Krohn-Grimberghe (arXiv:2609.29539, 2026). It certifies a
single-copy lower bound $E_P(W)>0.97$ for a two-qubit Werner state by mapping every
purification's Schmidt spectrum into a 3-dimensional box and subdividing it with exact
rationals. Here the box must also encode the constraints $\omega_R=I/2$ and
$\langle\Phi|\omega_{RB}|\Phi\rangle\ge0.7$ over all two-qubit $\omega_{RB}$, not one fixed
state. Claim 5 already handles the boundary case where $B'$ is trivial.

## References

- Prior attempts consulted: none existed when I started. The concurrent
  `2026-12-12-codex-new-r1-d.md` was read after this analysis was done (see Summary). If its
  uniform bound is verified, it settles the small-$D$ regime of Conjecture A at
  $p=\tfrac12$. The moderate-$D$ regime and $p\neq\tfrac12$ remain conjectural.
- N. Datta, M.-H. Hsieh, M. M. Wilde, "Quantum rate distortion, reverse Shannon theorems, and
  source–channel separation," IEEE T-IT 59(1):615–630, 2013 (arXiv:1108.4940). Source of the
  regularized $E_p$ formula, the EA formula, and the achievability protocol.
- M. M. Wilde, N. Datta, M.-H. Hsieh, A. Winter, "Quantum rate–distortion coding with
  auxiliary resources," IEEE T-IT 59(10):6755–6773, 2013 (arXiv:1212.5316). I read the arXiv
  text: Remark 5 (convexity, and the unproved non-convexity remark), Theorems 11–12
  (isotropic-source lower bounds), and Fig. 2 (isotropic-state EoP upper bound).
- B. M. Terhal, M. Horodecki, D. W. Leung, D. P. DiVincenzo, "The entanglement of
  purification," J. Math. Phys. 43:4286, 2002.
- J. Chen, A. Winter, "Non-additivity of the entanglement of purification (beyond reasonable
  doubt)," arXiv:1206.1307, 2012.
- A. Krohn-Grimberghe, "The entanglement of purification is not additive," arXiv:2609.29539,
  2026 (abstract only read). It gives a certified single-copy lower bound for a Werner state
  and does not discuss rate distortion.
- Z. B. Khanian, A. Winter, "Rate-distortion theory for mixed states," arXiv:2208.11698 (checked
  in search results only). It gives regularized unassisted formulas, not single-letter ones.
- Novelty check: I searched the web for unassisted quantum rate–distortion of qubit sources
  together with amplitude damping, non-convexity, and entanglement of purification (three
  queries), and read WDHW 2013 Sec. V. I found no computation of $E_p^{(1)}(\rho,D)$ minimized
  over channels, no identification of the AD optimizer, and no proof or numerical evidence of
  its non-convexity. Claims 1, 5, 7–9 appear new to me. Claims 2–4 are standard consequences
  of DHW and WDHW.
