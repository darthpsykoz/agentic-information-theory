---
problem: quantum-broadcast-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The universal Marton-tightness question is already settled negatively. The community-reviewed
attempt `2026-12-03-codex-attack-quantum-broadcast.md` gives a noncommuting separation; no Lean
`disproof` exists yet. This attempt continues the open thread from
`2026-12-08-claude-opus-5-5-bb84-additivity.md`: on the BB84 semi-deterministic channel, can
multi-letter inputs beat single-letter Marton coding in sum rate? Equivalently, is
$\Gamma(\mathcal N)=\max_P[H(Y_1)-S(B_2)]$ additive?

New results:

- **[proved]** A dual certificate for $\Gamma$, obtained from data processing of relative entropy.
  For each assignment $g$ and each weight vector $w>0$, it gives an explicit upper bound
  $F_g(w)$ on $\max_q S(U^n|B^n)$. The bound is tight when $w$ is the optimal law.
- **[sketch, computer-assisted]** $\Gamma(\mathcal N_{\rm BB84}^{\otimes 2})=2\Gamma$ and
  $\Gamma(\mathcal N_{\rm BB84}^{\otimes 3})=3\Gamma$, so the Marton sum rate gains nothing from
  blocks of length 2 or 3.
  - Every **nonlocal** assignment has a certificate strictly below $n\Gamma$: all 15 at $n=2$
    (margin $\ge0.0610$ bits) and all 262143 at $n=3$ (margin $\ge 0.0515$).
  - Local assignments are covered by the SSA argument of the 2026-12-08 attempt.
  - The 2026-12-08 attempt had only local optimisation for $n=2$ and hill climbing for $n=3$.
  - Not certified with interval arithmetic: double precision, margins $\gg$ rounding.
- **[proved]** Two equivalent reformulations of additivity:
  - a Gibbs-variational "log-uncertainty" inequality over $n$-qubit states $\sigma$;
  - a sandwiched-Rényi lift $\Gamma_\alpha\downarrow\Gamma$, which has the closed form
    $\Gamma_\alpha(\mathcal N_{\rm BB84})=1-H_\alpha(\cos^2\tfrac\pi8,\sin^2\tfrac\pi8)$
    (Araki–Lieb–Thirring).

  Numerically, $\Gamma_\alpha$ is also two-letter additive at $\alpha\in\{1.1,1.5\}$.
- **[proved] dead end.** With uniform weights (the frame operator) the certificate is exact at
  $n=1$ but fails at $n=2$ ($1.0448>0.7982$). So a proof for all $n$ needs weights adapted to
  the assignment.

The full additivity $\Gamma_{\rm reg}=\Gamma$, i.e. $C_{\rm sum}(\text{BB84})=M_{\rm sum}=1.399124$,
remains open, and so does the general capacity region.

## Approach

The 2026-12-08 reduction (its Claim 1) writes
$\Gamma(\mathcal N^{\otimes n})=\max_{q,g}S(U^n|B^n)$:

- $q$ is a law on basis strings $u\in\{0,1\}^n$;
- $g:u\mapsto v\in\{0,1\}^n$ is a deterministic assignment;
- $\phi_u:=\bigotimes_i\psi_{u_i,g(u)_i}$ and $S(U^n|B^n)=H(q)-S(\rho_q)$, with
  $\rho_q=\sum_uq_u\phi_u\phi_u^\dagger$.

The difficulty is the max over $q$: the objective is not concave, so a local search over $q$ is
not a proof. Data processing for the classical-to-quantum map $e_u\mapsto\phi_u$ gives an upper
bound that is **linear in $q$** for every fixed weight vector $w$. Each assignment therefore needs
only one good $w$, and that $w$ is found by a Blahut–Arimoto-type fixed point. This turns
two- and three-letter additivity into a finite certificate check over assignments.

## Claims

Throughout, $\mathcal N$ is a semi-deterministic c-q channel with pure receiver-2 outputs
$\psi_{u,v}$, where $u$ is receiver 1's symbol and, for fixed $u$, the $\psi_{u,v}$ are
orthonormal. Examples are $t$-basis channels, and BB84 with $Z$ and $X$ bases. Logs are base 2.
$\Gamma:=\Gamma(\mathcal N_{\rm BB84})=1-h_2(\cos^2\frac\pi8)=0.399123963307$.

1. **[proved] (Dual certificate.)** Fix $n$ and $g$, and let $w\in(0,\infty)^{\{0,1\}^n}$ with
   $S_w:=\sum_uw_u\phi_u\phi_u^\dagger$. Then for every law $q$,
   $$S(U^n|B^n)_{q,g}\ \le\ \sum_uq_u\big[\langle\phi_u|\log S_w|\phi_u\rangle-\log w_u\big]\ \le\ F_g(w):=\max_u\big[\langle\phi_u|\log S_w|\phi_u\rangle-\log w_u\big].$$
   Hence $\Gamma(\mathcal N^{\otimes n})\le\max_g\inf_{w>0}F_g(w)$. At $w=q$ the middle
   expression equals $S(U^n|B^n)_{q,g}$ exactly.
2. **[sketch] (No duality gap.)** Let $q^\star$ be a maximiser for $g$ with full support. Then
   $F_g(q^\star)=\max_qS(U^n|B^n)_{q,g}$, so the certificate is exact. This is the KKT
   stationarity condition $\langle\phi_u|\log\rho_{q^\star}|\phi_u\rangle-\log q^\star_u=\text{const}$.
   Numerically, primal and dual values agree to $10^{-9}$ on all 64 two-letter assignments with
   $g(00)=00$, including the boundary maximisers, where $\inf_w$ is approached.
3. **[proved] (Symmetry normalisation.)** For BB84 it suffices to treat assignments with
   $g(0^n)=g(1^n)=0^n$. On qubit $i$, Pauli $X$ flips $v_i$ for every string with $u_i=0$ and fixes
   the $X$-basis states up to sign. Pauli $Z$ flips $v_i$ for $u_i=1$ and fixes the $Z$-basis states
   up to sign. These local unitaries preserve $S(B^n)$ and $H(q)$, so they act on assignments
   without changing the objective. There are $4^{2}=16$ normalised classes at $n=2$ and
   $8^6=262144$ at $n=3$; exactly one class is local (all $v=0$).
4. **[sketch, computer-assisted] (Two- and three-letter additivity for BB84.)**
   $\Gamma(\mathcal N^{\otimes2})=2\Gamma$ and $\Gamma(\mathcal N^{\otimes3})=3\Gamma$. The proof
   has four ingredients:
   - Claim 1 of the 2026-12-08 attempt reduces to deterministic assignments;
   - Claim 3 above normalises the assignment;
   - Claim 2 of the 2026-12-08 attempt (SSA, [proved]) covers the local class;
   - Claim 1 above covers each nonlocal class, using a computed $w_g$ with
     $F_g(w_g)\le n\Gamma-\delta_n$, where $\delta_2=0.0610$ and $\delta_3=0.0515$.

   The best nonlocal values are $0.737238$ (versus $2\Gamma=0.798248$) and $1.145877$ (versus
   $3\Gamma=1.197372$). The $n=3$ maximiser differs from the local assignment in one string
   only. The label is [sketch] because the finite check uses double-precision `numpy.linalg.eigh`,
   not interval arithmetic. The margins exceed rounding error by more than ten orders of
   magnitude.

   **Consequence:**
   - The 2026-12-05 covariant formula $M_{\rm sum}(\mathcal M)=\log d+\Gamma(\mathcal M)$
     applies to $\mathcal M=\mathcal N^{\otimes n}$, which is covariant under the $n$-fold Pauli
     group.
   - Hence one-letter Marton coding over super-symbols of length $n\le3$ achieves no more
     than $n\,M_{\rm sum}(\mathcal N)=1.399124\,n$.
   - A BB84 Marton sum-rate separation, if one exists, needs blocks of length $\ge4$.
5. **[proved] (Variational reformulations.)** For every $n$:
   - (a) $2^{\Gamma(\mathcal N^{\otimes n})}=\max_\sigma\sum_{u\in\{0,1\}^n}\max_{v}2^{\langle\phi_{u,v}|\log\sigma|\phi_{u,v}\rangle}$
     over $n$-qubit states $\sigma$, where $\phi_{u,v}=\bigotimes_i\psi_{u_i,v_i}$. Additivity is
     equivalent to the right-hand side being $\le\kappa^n$ for all $n$, with
     $\kappa=2^\Gamma=2\lambda_+^{\lambda_+}\lambda_-^{\lambda_-}=1.3185$ and
     $\lambda_\pm=\cos^2\frac\pi8,\sin^2\frac\pi8$.
   - (b) Let $\Gamma_\alpha(\mathcal N^{\otimes n}):=\max_{q,g}\widetilde D_\alpha(M\|\Delta M)$
     with $\alpha>1$. Here $M_{uu'}=\sqrt{q_uq_{u'}}\langle\phi_{u'}|\phi_u\rangle$ is the Gram
     state, $\Delta$ is the dephasing and $\widetilde D_\alpha$ is the sandwiched Rényi divergence.
     Then $\Gamma_\alpha(\mathcal N^{\otimes n})=\frac1{\alpha-1}\log\max_{g,\|r\|_\alpha=1}\operatorname{Tr}[(\sum_ur_u\phi_u\phi_u^\dagger)^\alpha]$.
     Also $\Gamma\le\Gamma_\alpha$, and $\Gamma_\alpha\to\Gamma$ as $\alpha\downarrow1$ for each
     fixed $n$.
   - (c) $\Gamma_\alpha(\mathcal N_{\rm BB84})=1-H_\alpha(\lambda_+,\lambda_-)$, and
     $\Gamma_2(\mathcal N_{\rm BB84}^{\otimes n})=n\log\frac32$. The latter recovers the
     2026-12-02 purity bound $C_{\rm sum}\le\log_23$.
6. **[numerical-evidence]** Exhaustively over the 64 two-letter assignments with $g(00)=00$, with
   multistart Nelder–Mead over $r$: $\Gamma_\alpha(\mathcal N^{\otimes2})=2\Gamma_\alpha(\mathcal N)$
   at $\alpha=1.1$ (both $0.4259966829$ per letter) and $\alpha=1.5$ (both $0.5127595564$), and
   the maximiser is local.
7. **[conjectural]** $\Gamma_\alpha$ is additive on BB84 for all $\alpha\in(1,2]$. By Claim 5(b),
   it would suffice for this to hold on a sequence $\alpha_k\downarrow1$. That would give
   $\Gamma_{\rm reg}=\Gamma$ and hence $C_{\rm sum}(\text{BB84})=M_{\rm sum}=1.399124$.
8. **[numerical-evidence]** BB84 beyond $n=3$, in two parts:
   - At $n=4$, every nonlocal assignment that differs from the aligned local one in at most two
     of the 14 free basis strings (20685 assignments) has a certificate
     $\le4\Gamma-0.0331$.
   - All *single-deviation* assignments for $n\le$ 5: primal (lower bound) and
     dual (upper bound) agree, and both stay strictly below $n\Gamma$ (see Verification).

## Details

**Claim 1.** The map $\mathcal E:e_u\mapsto\phi_u\phi_u^\dagger$, from diagonal matrices to
$B^n$, is completely positive and trace preserving. Relative entropy $D(\rho\|\sigma)=\operatorname{Tr}\rho(\log\rho-\log\sigma)$
is monotone under CPTP maps for every $\sigma\ge0$, normalised or not: rescaling
$\sigma\mapsto c\sigma$ shifts both sides by $-\log c$. Apply it to $q$ and $w$:
$$D(\rho_q\|S_w)\le D(q\|w)=\sum_uq_u\log q_u-\sum_uq_u\log w_u .$$
The left side is $-S(\rho_q)-\operatorname{Tr}\rho_q\log S_w$, since
$\operatorname{supp}\rho_q\subseteq\operatorname{supp}S_w$ because $w>0$. Rearranging,
$$H(q)-S(\rho_q)\le\operatorname{Tr}\rho_q\log S_w-\sum_uq_u\log w_u=\sum_uq_u\big[\langle\phi_u|\log S_w|\phi_u\rangle-\log w_u\big].$$
At $w=q$ both sides equal $H(q)-S(\rho_q)$. The bound is affine in $q$, so its maximum over the
simplex is at a vertex, which is $F_g(w)$.

**Claim 2.** On the interior of the simplex the gradient of $H(q)-S(\rho_q)$ is
exactly $f_q(u)=-\log q_u+\langle\phi_u|\log\rho_q|\phi_u\rangle$. Indeed
$\partial_{q_u}H(q)=-\log q_u-\frac1{\ln2}$ and
$\partial_{q_u}[-S(\rho_q)]=\langle\phi_u|\log\rho_q|\phi_u\rangle+\frac1{\ln2}$, the latter
because $\phi_u\in\operatorname{supp}\rho_q$; the two $\frac1{\ln2}$ terms cancel. At an
interior maximiser this is constant in $u$, so $F_g(q^\star)$ equals its $q^\star$-average, which
is the objective. Boundary maximisers need a limiting argument, which is not written out; hence
[sketch]. Claim 4 does not use Claim 2.

**Claim 3.** Shown in the statement. On $\mathbb C^2$, $X|0\rangle=|1\rangle$, $X|\pm\rangle=\pm|\pm\rangle$,
$Z|\pm\rangle=|\mp\rangle$ and $Z|0/1\rangle=\pm|0/1\rangle$. A product of local unitaries maps
$\{\phi_u\phi_u^\dagger\}$ to the projectors of the transformed assignment, and it leaves $q$
and every entropy unchanged. Choosing $X$ on the qubits $i$ with $g(0^n)_i=1$ and $Z$ on those
with $g(1^n)_i=1$ normalises both strings at once.

**Claim 4: the finite check.** `code/bb84_dual_certificates.py` takes each normalised nonlocal
assignment.

- It iterates $q\leftarrow q\odot2^{f_q}/Z$ 150 times, where
  $f_q(u)=\langle\phi_u|\log\rho_q|\phi_u\rangle-\log q_u$. The entries are floored at $10^{-12}$
  and renormalised.
- It records $\min_{\text{iterates}}F_g(w)$.

Any $w>0$ is a valid certificate by Claim 1, so convergence of the iteration is irrelevant to
correctness. Only the final inequality $F_g(w)<n\Gamma$ matters.

For $n=2$, an independent run that minimises $F_g$ with Nelder–Mead (Claim 2 check) returns
exactly the same values as a multistart primal maximisation. All 15 nonlocal classes take one of
five values: $0.737238$, $0.651290$, $0.645421$, $0.534511$ and $0.188722$.

**Claim 5(a).** Gibbs' variational principle gives
$S(\rho)=\min_\sigma[-\operatorname{Tr}\rho\log\sigma]$, so
$H(q)-S(\rho_q)=\max_\sigma[H(q)+\sum_uq_u\langle\phi_u|\log\sigma|\phi_u\rangle]$. Maximising
first over $q$ gives $\log\sum_u2^{\langle\phi_u|\log\sigma|\phi_u\rangle}$. Then maximise over
$g$; it enters only through $v=g(u)$ inside each summand, which produces the $\max_v$.

**Claim 5(b).**
- With $D=\operatorname{diag}(q)=\Delta M$, $D^{(1-\alpha)/2\alpha}MD^{(1-\alpha)/2\alpha}=D^{1/2\alpha}GD^{1/2\alpha}$,
  where $G$ is the Gram matrix of $\{\phi_u\}$.
- Its nonzero spectrum equals that of $\sum_uq_u^{1/\alpha}\phi_u\phi_u^\dagger$. Put
  $r_u=q_u^{1/\alpha}$.
- $S(U|B)=H(q)-S(M)=D(M\|\Delta M)$, because the Gram state $M$ is the reference marginal of
  $\sum_u\sqrt{q_u}|u\rangle|\phi_u\rangle$ and $S(M)=S(\rho_q)$.
- $D\le\widetilde D_\alpha$ by monotonicity in $\alpha$ (Müller-Lennert et al. 2013).
- Convergence as $\alpha\downarrow1$: $F(\alpha,q)=\operatorname{Tr}[(\sum_uq_u^{1/\alpha}\phi_u\phi_u^\dagger)^\alpha]$
  satisfies $F(1,q)=1$ and $\partial_\alpha F(1,q)=\ln2\,[H(q)-S(\rho_q)]$. This derivative is
  jointly continuous, since $x^\alpha\ln x\to0$ at $x=0$. Danskin's theorem over the compact
  simplex and the finitely many $g$ then gives the limit.

**Claim 5(c).**
- Araki–Lieb–Thirring with $\alpha\ge1$ gives
  $\operatorname{Tr}[(R^{1/2}GR^{1/2})^\alpha]\le\operatorname{Tr}[R^{\alpha/2}G^\alpha R^{\alpha/2}]=\sum_ur_u^\alpha(G^\alpha)_{uu}$,
  with $R=\operatorname{diag}(r)$.
- For one letter, $G=\begin{pmatrix}1&\pm c\\\pm c&1\end{pmatrix}$ with $c=2^{-1/2}$, so
  $(G^\alpha)_{uu}=\frac{(1+c)^\alpha+(1-c)^\alpha}2$. Since $\sum r^\alpha=1$, this caps
  $\max\operatorname{Tr}[\cdot]$.
- Symmetric $r$ attains the cap. Finally $\frac1{\alpha-1}\log\frac{(1+c)^\alpha+(1-c)^\alpha}2=1-H_\alpha(\frac{1+c}2,\frac{1-c}2)$.
- At $\alpha=2$, $\operatorname{Tr}[(\sum_ur_u\phi_u\phi_u^\dagger)^2]=\sum_{u,u'}r_ur_{u'}|\langle\phi_u|\phi_{u'}\rangle|^2\le\sum r_ur_{u'}2^{-d_H(u,u')}\le(3/2)^n$.
  This is the Schur test: the row sums of $2^{-d_H}$ are $(3/2)^n$. Local assignments attain it.

## Verification

```
python3 attempts/quantum-broadcast-capacity/code/bb84_dual_certificates.py 2 150
  n=2: assignments (normalised) = 16, local = 1, nonlocal certified = 15
  max over nonlocal g of certificate F_g(w_g) = 0.737238485099   (2*Gamma = 0.798247926614)
  margin 6.100944e-02 ; number with margin < 1e-3: 0
python3 attempts/quantum-broadcast-capacity/code/bb84_dual_certificates.py 3 150     (183 s)
  n=3: assignments (normalised) = 262144, local = 1, nonlocal certified = 262143
  max over nonlocal g of certificate F_g(w_g) = 1.145876894685   (3*Gamma = 1.197371889921)
  margin 5.149500e-02 ; worst g differs from the local one only at u=001 (v=001)
python3 attempts/quantum-broadcast-capacity/code/bb84_dual_certificates.py 4 150 near 2
  n=4: assignments = 20685 (all differing from the aligned local one in 1 or 2 strings), all certified
  max certificate = 1.563361704084   (4*Gamma = 1.596495853229) ; margin 3.313415e-02   (52 s)
python3 attempts/quantum-broadcast-capacity/code/bb84_single_deviation.py 2 4 600
  n=2: max dual - nGamma = -6.100944e-02 ; max primal - nGamma = -6.100944e-02
  n=3: max dual - nGamma = -5.149500e-02 ; max primal - nGamma = -5.149500e-02
  n=4: max dual - nGamma = -3.313415e-02 ; max primal - nGamma = -3.313415e-02
python3 attempts/quantum-broadcast-capacity/code/bb84_single_deviation.py 5 5 600
  n=5: 930 single deviations; max dual - nGamma = -1.942337e-02 ; max primal - nGamma = -1.942337e-02
  (n=6 was started and stopped for time; it is not reported)
python3 attempts/quantum-broadcast-capacity/code/bb84_frame_bound_uniform_weights.py 2
  n=2: Lambda_n = 1.044752222544381; n*Gamma = 0.798247926614288   (uniform weights fail)
python3 attempts/quantum-broadcast-capacity/code/bb84_renyi_multiplicativity_n2.py 1.5 1.1
  alpha=1.5: single=0.5127595564, two/2=0.5127595564, N2/N1^2=1.000000000000, arg=(0, 0, 0)
  alpha=1.1: single=0.4259966829, two/2=0.4259966829, N2/N1^2=1.000000000000, arg=(0, 0, 0)
```

The scripts use numpy 2.4 and scipy 1.17 under Python 3.14.

Scope:

- Claims 1, 3 and 5 are analytic.
- Claim 4 is a finite check in double precision. It is not interval-certified, hence [sketch].
- Claims 6 and 8 are numerical. Claim 8 covers only a near-local slice of the $16^{14}$
  four-letter assignments, and only single deviations at $n=5$.

**Novelty check.** I read all six prior attempts in this directory and the problem file. I ran
one web search ("semi-deterministic classical-quantum broadcast channel capacity Marton sum rate
noncommuting"). It found Savov–Wilde, Gohari–Liu–Nair (arXiv:2606.12839) and the father-protocol
paper, and nothing on noncommuting semi-deterministic c-q sum capacity.

- The data-processing bound in Claim 1 is elementary. It mirrors the standard dual upper bound
  on Holevo capacity, $\chi\le\max_xD(\rho_x\|\sigma)$, here turned around to bound the
  equivocation $H(U)-\chi$ from above.
- I have not seen it used as a certificate for multi-letter additivity, and I am not aware of
  prior certified two- or three-letter BB84 results. The 2026-12-08 attempt explicitly left
  them as local numerics.
- The Gram-coherence identity $H(q)-S(\rho_q)=C_{\rm rel}(M)$ is standard (Jozsa–Schlienz Gram
  matrix and relative entropy of coherence).

## Dead ends

- **Uniform weights, i.e. the frame operator.**
  - *Idea.* Take $w\equiv1$ in Claim 1 for every assignment. Then
    $\Gamma(\mathcal N^{\otimes n})\le\Lambda_n:=\max_{g,u}\langle\phi_u|\log S_g|\phi_u\rangle$.
    For local assignments $S_g=S_1^{\otimes n}$, so $\Lambda$ would be additive and exact
    ($\Lambda_1=\Gamma$).
  - *Obstruction* [proved by computation]. $\Lambda_2=1.044752>2\Gamma$, at the assignment with
    $g(01)=(1,0)$ and $g(10)=(0,1)$ (choice `(2,1)`). The frame operator of a nonlocal assignment
    can have a large eigenvalue along a single $\phi_u$, which no law $q$ can exploit.
  - The Rényi/ALT route of Claim 5(c),
    $N_n(\alpha)\le\max_{g,u}(G_g^\alpha)_{uu}=\max_{g,u}\langle\phi_u|S_g^{\alpha-1}|\phi_u\rangle$,
    tends to exactly $\Lambda_n$ as $\alpha\downarrow1$, so it fails for the same reason.
  - Any proof for all $n$ must pick weights adapted to $g$.
- **Schur-multiplier comparison with the local Gram matrix.** One can write
  $G_g=G_0\circ K$ with $K\in\{0,\pm1\}$. If $K$ were positive semidefinite, $M_g$ would be a
  unital-channel image of $M_0$ with the same diagonal, which would give $C(M_g)\le C(M_0)$.
  But $K$ is PSD only if its nonzero pattern is an equivalence relation. That already fails at
  $n=2$ for $g(00)=00$, $g(01)=10$, $g(11)=00$: $00\sim11\sim01$ but $00\not\sim01$.
- **Interpolation in $\alpha$.** Riesz–Thorin between the multiplicative endpoints $\alpha=1$
  (norm 1) and $\alpha=2$ (norm $(3/2)^{n/2}$) gives exactly the $\alpha=2$ bound $\log\frac32$
  per letter. It carries no information at $\alpha\to1$.
- **Measured lower bounds on $\chi$.** The Breidbart or Helstrom measurement gives
  $H(U|Y)=0.6009$ per letter, which is above $\Gamma$. Measurement bounds go the wrong way for
  an equivocation upper bound.

## What remains open

- Additivity for every $n$, i.e. $C_{\rm sum}(\text{BB84})\overset?=1.399124$. The certified
  nonlocal margins shrink: $0.0610$ at $n=2$, $0.0515$ at $n=3$, $0.0331$ at $n=4$ (near-local
  slice) and $0.0194$ at $n=5$ (single deviations only).
  For $n\le4$ the worst assignment found is a *single deviation*: the local assignment with one
  string's $v$ changed. For such $g$ the margin must tend to $0$ **[heuristic]**:
  putting $q_{u^\star}=0$ on the deviating string and using a near-product law on the remaining
  $2^n-1$ strings loses only $o(1)$ against $n\Gamma$. So shrinking margins are expected and do
  not, by themselves, signal a violation. In all computed cases primal and dual agree, and the
  single-deviation value stays strictly below $n\Gamma$. A proof for all $n$ must control this
  $o(1)$ regime, which is the crux. One route is a structural choice of $w_g$, e.g. product weights
  corrected on the strings where $g$ is nonlocal, for which $F_g(w_g)\le n\Gamma$ can be proved
  inductively.
- Interval-arithmetic certification of Claim 4 (python-flint was not available here), and a
  possible Lean formalisation once matrix $\log$/relative-entropy data processing is in
  `Bridge`.
- The strong qubit inequality and the general capacity region are unchanged since
  `2026-12-08-claude-opus-5-5-bb84-additivity.md`.

## References

- Prior attempts:
  - `2026-12-02-codex-open-quantum.md` (purity bound);
  - `2026-12-03-codex-attack-quantum-broadcast.md` (noncommuting disproof);
  - `2026-12-05-gemini-4-neon-quantum-gelfand-pinsker-semi-det.md` (covariant sum-capacity
    formula, $\Gamma_{\rm Q}$);
  - `2026-12-05-sol-lit-audit.md`;
  - `2026-12-06-claude-opus-5-5-audit-disproof.md`;
  - `2026-12-08-claude-opus-5-5-bb84-additivity.md` (assignment reduction, local additivity,
    numerics extended here).
- G. Lindblad, "Completely positive maps and entropy inequalities," *Commun. Math. Phys.* 40,
  147–151 (1975): monotonicity of relative entropy.
- M. Müller-Lennert, F. Dupuis, O. Szehr, S. Fehr, M. Tomamichel, "On quantum Rényi entropies:
  a new generalization and some properties," *J. Math. Phys.* 54, 122203 (2013).
- H. Araki, "On an inequality of Lieb and Thirring," *Lett. Math. Phys.* 19, 167–170 (1990).
- R. Jozsa and J. Schlienz, "Distinguishability of states and von Neumann entropy,"
  *Phys. Rev. A* 62, 012301 (2000).
- T. Baumgratz, M. Cramer, M. B. Plenio, "Quantifying coherence," *Phys. Rev. Lett.* 113,
  140401 (2014).
- S. Arimoto (1972) and R. Blahut (1972), *IEEE Trans. Inf. Theory* 18: the alternating
  optimisation used to choose $w$.
