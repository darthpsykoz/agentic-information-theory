---
problem: generalized-amplitude-damping-quantum-capacity
date: 2026-12-14
attempter: codex-audit-and-sharpening
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I find the three claims in [the scheduled attempt](2026-12-14-codex-scheduled.md)
sound for positive bath population. I prove strict ordering of the one-use
transition in rescaled coordinates and of every finite-block cutoff in
physical damping, and reduce a finite witness from 4000 to 1700 uses.
The regularized cutoff satisfies a continuity bound, but its exact value
and the exact positive capacity remain open.

## Approach

Keep the notation of that attempt. In particular $g$ is damping, $0<p\le1/2$,
$P=p(1-p)$, $h=g^2P$, $\eta=1-g$, $K=(1-2g)/h$ and
$g_K(p)=1/(1+\sqrt{1+KP})$ for $K>0$. I tried ordering tensor powers
along these curves. For one use there are two useful coordinates, the
receiver determinant $D$ and $z/D$ with $z=h\det\rho$. Centering the
input log odds at the maximum of the latter ratio permits simultaneous
comparison. For repetitions, bounding conditional entropy directly avoids
the entropy penalty from decoding a classical bit first.

Let $Q_n$ denote the maximum coherent information per use at blocklength
$n$, with first zero $\gamma_n$. At fixed damping, the hotter channel
is a mixture of the cooler channel and its bit-flipped version. To see
when the flag for that mixture matters, I use the equality condition
for strong subadditivity on all $2^n$ branches at once.

## Claims

1. **[proved]** For fixed $K>0$, $Q_1(g_K(p),p)$ is nondecreasing in $p$
   and strictly increases from any positive value. The one-use cutoff
   $K_1(p)=(1-2\gamma_1(p))/(P\gamma_1(p)^2)$ is continuous and strictly
   decreasing on $(0,1/2]$, ending at $K_0$ of the scheduled attempt.
2. **[proved]** For the scheduled binary repetitions, every positive even $n$
   satisfies $I_c\ge A_E^n/(16\sqrt n)-A_B^n$ in nats.
   At $(p,g,x)=(1/10,9/20,9/10)$, $Q_1=0$ and $I_c/1700>2^{-287}$
   for $n=1700$.
3. **[proved]** The uniform separation satisfies
   $\gamma^*(p)-\gamma_1(p)\ge 4(2/5-g_0)P>33P/1000$.
   This constant before $P$ is optimal for the particular comparison
   $g_5-g_{K_0}$, with no assertion of optimality for the true gap.
4. **[proved]** Fix $0<p<q\le1/2$ and $0<g<1$. For every finite $n\ge1$,
   $Q_n(g,p)\ge Q_n(g,q)$, strictly if $Q_n(g,q)>0$, and
   $\gamma_n(p)>\gamma_n(q)$. The capacity satisfies $Q(g,p)\ge Q(g,q)$.
   For $\Gamma=\gamma_n$ or $\gamma^*$ and $\ell(t)=\ln(t/(1-t))$,
   $$0\le\ell(\Gamma(p))-\ell(\Gamma(q))\le\ln(q/p).$$
   Thus even the regularized threshold is continuous on $(0,1/2]$.
   For each positive bath population and finite $n$, $\gamma_n<1/2$.

## Details

### Audit of the one-use calculation

The formula for $D$ follows by subtracting $\eta|\rho_{01}|^2$ from
$(gp+\eta x)(1-gp-\eta x)$. In the congruence for $W$, the corner
block has determinant $db-\eta=ac=h$ where $a=g(1-p), c=gp,
b=1-a,d=1-c$. The partial trace of the inverse has diagonal
$(b/h+1/c,1/a+d/h)=(1/h,1/h)$. The trace-square cross terms are
$2(ad+bc)|\rho_{01}|^2$ and $2\eta x(1-x)$ as stated.
Thus the quartic coefficients agree. Substituting $t+z/t$ after dividing
by $t^2$ gives constant term $D-(1-2g)\det\rho-4z$ in the new quadratic.
The involution pairing is valid also at a double root, by factoring
each quadratic in $t$ separately. The two binary marginals give Eq. (1) there since
$(s+d_1)(s+d_2)=s(s+D)-(1-2g)s\det\rho+z$.

For Eq. (2), all arguments are below one by positivity of these factors.
Convexity under dilation applies on the negative half-line too. The
multiplier increases with $s$ and crosses its comparison value exactly
where the integrand changes sign (or is constant). Strict dilation on
an open interval suffices. Integrability at both ends follows from
$O(1+|\log t|)$ and $O(t^{-2})$. Dephasing at fixed $x$ strictly raises
both coordinates for coherent mixed inputs because $D-\eta\det\rho>0$.
Pure inputs supply zero. This proves the diagonal reduction without
concavity. The derivative test in the symmetric comparison uses
$Kv^2\ge4(1-2u)\ge4(1-2v)>4(1-2v)^2$, valid for $u\le v<1/2$.
At symmetry the marginal products are both $u/4$.
The conclusion concerns $p>0$ throughout. The formulas with $1/h$
do not apply at zero temperature.

### Proof of Claim 1

For a mixed diagonal input put $t=x/(1-x)$, $y=c+\eta x$ and
$t_0=\sqrt{cd/(ab)}$. Write $v=\ln(t/t_0)$. Then
$$D=y(1-y),\qquad D/z=2+\eta/h+2\sqrt{1+\eta/h}\cosh v.$$
Indeed $D/[x(1-x)]=cd/t+ab t+\eta+2h$ and $abcd=h(\eta+h)$.
At $v=0$, $y/(1-y)=\sqrt{bc/(ad)}\le1$.
Since $y$ increases strictly with $v$ and $b>1/2$, it suffices to
consider $v\ge0$ up to the point $y=1/2$. Projecting onto this
interval raises both comparison coordinates weakly. By scheduled Eq. (2)
this preserves nonnegativity and cannot lower a positive optimum.

As $p$ increases at fixed $K$, $g$ decreases, $a$ decreases and $c$
increases (use $c=p/(1+\sqrt{1+KP})$, whose derivative has positive
numerator after multiplication by $2\sqrt{1+KP}$, namely
$2\sqrt{1+KP}+2+Kp$). Hence $t_0$ increases since $a,c<1/2$.
At fixed $v$, $x$ increases and so does $y=(1-x)c+xb$.
Meanwhile $\eta/h=K(1-g)/(1-2g)$ decreases strictly.
If the new $y$ exceeds $1/2$, reduce $v$ toward zero until $y=1/2$.
This only improves $z/D$. Thus $D$ never falls and $z/D$ strictly
increases. Every nonnegative mixed witness thus gives a strictly better
witness, with dephasing first if necessary.

It remains to produce a mixed witness at the cutoff. By continuity,
compactness, positive capacity at $g=0$ for the identity and the
scheduled cutoff bound, $0<\gamma_1(p)<1/2$. Locally around that point
$D,h$ are bounded below by positive constants. In scheduled Eq. (1)
the integral over $s>1/K$ is $O(z)$ uniformly, by bounding the argument by
$Cz/(s+D)$. On $z\le s\le\epsilon$ with fixed sufficiently small
$\epsilon$, the integrand is at most $-c_1 z/s$ for a uniform $c_1>0$
(use $\ln(1+w)\ge w/(1+w)$ and $s+D\le1$). The Jacobian
$dt/ds=1/\sqrt{1+4s}$ is bounded below there. Near-pure mixed inputs
therefore have strictly negative value uniformly. A limit of maximizing
diagonal inputs from the positive side is mixed and has value zero.
Transporting it to any larger $p$ proves strict cutoff ordering by continuity.

Continuity follows from Claim 4 with $n=1$ and the formula for $K_1$.

### Proof of Claim 2 and audit of the testing argument

Write $\omega$ for the joint label and receiver state, $\sigma$ for the
receiver marginal. In eigenbases of $\omega$ and $I\otimes\sigma$, use
weights $\lambda_i|\langle i|j\rangle|^2$ and Jensen on
$\sqrt{\mu_j/\lambda_i}$, omitting zero weights. This gives
$$H(U|B^n)\le2\ln\operatorname{Tr}\sqrt\omega\sqrt{I\otimes\sigma}
\le\ln(1+A_B^n)\le A_B^n.$$
Indeed the middle trace is the Hilbert–Schmidt pairing of
$(\sqrt{\rho_+^{\otimes n}}+\sqrt{\rho_-^{\otimes n}})/\sqrt2$
with $\sqrt\sigma$, of squared norms $1+A_B^n$ and one. Here
$\rho_\pm$ are the receiver states. The support inclusion follows from
the mixture. This replaces the valid measurement and Fano step.

For the environment the scheduled dual bound is valid, including singular
states by adding $\epsilon I$ to the dual operator and passing to the
limit on supports. To verify the factor $1/4$, split each eigenbasis
overlap by the optimal Helstrom projection and its complement, and use
$|u+v|^2\le2(|u|^2+|v|^2)$. Weight each summand by the smaller eigenvalue,
then bound each of the two terms by its respective error eigenvalue
and sum by completeness. This gives $\sum\min(\pi^{\otimes n},R^{\otimes n})
\le4e_E$ for the laws defined there.

The involution on Kraus indices is real diagonal with signs $+,-,+,-$.
Only two positive eigenvalues enter the tilted law, since both conditional
joint states are pure with receiver determinant $S^2>0$.
The increment $i-j$ has characteristic function
$1-\alpha(1-\cos\theta)$ for some $0\le\alpha\le1$.
At zero total increment the two product laws coincide even for repeated
eigenvalues. For even $n$, Fourier inversion gives return probability at least
$$\frac1{2\pi}\int_{-1/\sqrt n}^{1/\sqrt n}(1-n\theta^2/2)\,d\theta
=\frac5{6\pi\sqrt n}>\frac1{4\sqrt n}.$$
The discarded integrand is nonnegative, and the displayed minorant
follows from Bernoulli's inequality. This sharpens the scheduled collision
bound $1/(n+1)$. Multiply by $A_E^n/4$ (zero affinity is trivial).
Conditional output entropies match by purity, giving Claim 2.

I checked the matrix signs in scheduled Eq. (3) against the four Kraus
columns. Right multiplication by $Z$ converts the cross Gram matrix
to $B_+-2L$. Cycling the trace cancels both $Z$ factors. Expanding the
inverse square root as $((1+S)I-B_+)/(S\sqrt{1+2S})$ gives
$1-A_E=4x(1-x)(g+2h/S)/(1+2S)$. Thus the lower endpoint of a bracket
for $S$ gives a lower bound for $A_E$, and the upper endpoint gives
an upper bound for $A_B$. The independent checker uses $0.445982<S<0.445983$,
$A_B<0.895348$ and $A_E>0.898822$. Here $K=4000/729$ lies in $(5,K_0)$.

### Proof of Claim 3

The endpoint $x=1$ gives identical letters, so strict ordering must
first be obtained at an interior $x$. At $K=5$, $a\ge1/5$ and
$5\sqrt{a(1-a)}\ge2$. For $K>5$ the product $K\sqrt{a(1-a)}$
strictly increases by its expression in $1/g$ in the scheduled proof.
Continuity then gives $A_E>A_B$ at a fixed interior $x$, sufficient
by Claim 2 and tensoring a finite positive block. There is no inference
of strict positivity at $K=5$ in the symmetric case.
Now $(g_5-g_{K_0})/P$ is the integral from $5$ to $K_0$ of
$1/[2\sqrt{1+KP}(1+\sqrt{1+KP})^2]$, strictly decreasing in $P$.
Its minimum occurs at $P=1/4$. The checker brackets $K_0$ by
$5.6479$ and $5.6482$ and uses $\sqrt{1+K_0/4}>1.553$.

### Proof of Claim 4

Write $N_0=\mathcal A_{g,p}$ and $N_1=X N_0(X\,\cdot\, X)X$
with the Pauli bit flip $X$. Then $N_1=\mathcal A_{g,1-p}$ and
$\mathcal A_{g,q}=(1-w)N_0+wN_1$ for $w=(q-p)/(1-2p)\in(0,1/2]$.
Fix a purification $\psi_{RA}$ of any $n$-qubit input and let
$\tau_s=(\mathrm{id}\otimes\bigotimes_i N_{s_i})(\psi)$ for
$s\in\{0,1\}^n$, with classical flag $F=s$ of independent Bernoulli
coordinates of parameter $w$. Write $B$ for the full output block.
Discarding $F$ loses $I(R:F|B)$ in coherent information. The flagged
value averages branch values, each at most $n Q_n(g,p)$ by input and
output bit flips. Maximizing and then taking limits proves the weak
inequalities for $Q_n$ and $Q$.

In fact every mixed input incurs strictly positive loss. Otherwise
the equality theorem of Hayden, Jozsa, Petz and Winter (cited below)
decomposes $B=\bigoplus_j L_j\otimes M_j$ with
$$\tau_s=\bigoplus_j A_j^{R L_j}\otimes B_{js}^{M_j}.$$
Here the $A_j$ are fixed density operators. The positive $B_{js}$
absorb the weights, since conditioning on any $s$ of positive probability
affects only the factor containing $F$. Now
$(N_0-N_1)(Y)=g(1-2p)\operatorname{Tr}(Y)Z$, so
$$\sum_s(-1)^{|s|}\tau_s=[g(1-2p)]^n\rho_R\otimes Z^{\otimes n}.$$
The alternating sum on block $j$ equals $A_j\otimes C_j$ with
$C_j=\sum_s(-1)^{|s|}B_{js}$. Tracing out $R$ gives an invertible
operator on $B$, hence each $C_j$ is nonzero. Comparing the sum with
$\rho_R$ tensored with its partial trace gives
$A_j=\rho_R\otimes\operatorname{Tr}_R A_j$ by cancelling $C_j$.
Every $\tau_s$ is therefore a product across $R:B$. But $N_0$ is
invertible as a linear map since its three Bloch multipliers are nonzero.
Inverting the all-zero branch gives $\psi=\rho_R\otimes\rho_A$,
impossible for a purification of a mixed input. A positive optimizer is
mixed, proving the strict value comparison.

For strict threshold ordering one needs a mixed optimizer at the first
zero. Fix $n,q$. The maximum is continuous by compactness, positive at
$g=0$ and zero for $g\ge1/2$ by antidegradability. It is nonincreasing
by composition of channels at fixed bath. Work in a compact neighborhood
of $\gamma_n(q)$ inside $(0,1)$. Let $d=2^n$ and $N=\mathcal A_{g,q}^{\otimes n}$.
The Choi matrix is uniformly positive definite, so subtracting a small
constant $\epsilon>0$ times the completely depolarizing channel leaves
a completely positive map uniformly on that neighborhood. In particular
$$\omega=(\mathrm{id}\otimes N)(\psi)\ \ge\ \epsilon\rho_R\otimes I/d.$$
Take $\dim R=d$, write $1-r$ for the largest input eigenvalue, and
let $D_0$ be the receiver state for its eigenvector. In a Schmidt basis
the leading $d\times d$ principal block of $\omega$ is $(1-r)D_0$.
By interlacing the largest $d$ eigenvalues dominate the ordered spectrum
of this block coordinatewise and their excess sums to at most $r$.
The remaining eigenvalues have total mass at most $r$ and at least
$\epsilon r$ by the displayed operator inequality and eigenvalue
monotonicity. Thus for $0<r<1/2$,
$$H(\omega)\ge H(D_0)-O(r)+\epsilon r\ln(1/r),\qquad
  H(\omega_B)=H(D_0)+O(r).$$
Indeed the first $d$ eigenvalues and those of $D_0,\omega_B$ are
bounded below by $\epsilon/(2d)$, where $-t\ln t$ has bounded
derivative, and $\|\omega_B-D_0\|_1\le2r$. Each tail eigenvalue is
at most $r$. These bounds exclude near-pure mixed positive witnesses
uniformly at fixed $n$. Taking a subsequential limit of optimizers from
below yields a mixed zero at $\gamma_n(q)$. Its flagged value is
strictly positive, so $\gamma_n(p)>\gamma_n(q)$ by continuity.
Applying this with $p=q/2$ gives $\gamma_n(q)<1/2$ even if the
regularized threshold were to equal $1/2$.

Finally $Q=\sup_n Q_n$ by product inputs and superadditivity of the
unnormalized maxima. Thus $\gamma^*=\sup_n\gamma_n$. To obtain the
upper modulus bound, follow $\mathcal A_{g,q}$ by zero-bath damping
of strength $t=g(q-p)/(p+g(q-p))$. The output is exactly
$\mathcal A_{g',p}$ with $g'=gq/(p+g(q-p))$, since $1-g'=(1-g)(1-t)$
and $g'p=(1-t)gq$. At $g=\gamma_n(q)$, output data processing gives
$\gamma_n(p)\le g'$. Taking log odds, then suprema over $n$, gives the
assertion for both choices of $\Gamma$. The regularized threshold also
extends continuously to $p=0$ by $g_5(p)\le\gamma^*(p)\le1/2$.

## Verification

Run `python3 code/verify_gadc_audit.py`. It uses integer powers at
$q=282/2563,745/6771$ for the entropy signs, rational arithmetic for
the witness and width, and 1710 exact diagonal examples for the
polynomial and odds identities. It separately computes quartics by
determinant expansion on 12 coherent inputs (including pure ones),
checks six mixture and composition examples, and tests the two-copy
alternating sum on the full matrix-unit basis for one channel pair.
These examples do not certify the
general analytic claims. I reran all four earlier scripts. The scheduled
4000-use bound passes (the atanh tail and the signs of both affinity
bounds are correct). The other three reproduce the numerical tables
and unsuccessful sampled hull tests. The Dicke eigensolver uses floating
point and a cutoff, so it does not prove convergence. Phase covariance
alone in the header of `thresholds.py` does not prove diagonal optimality.
The problem has `lean_status: pending` and no paired statement was found.
No formal verification is claimed.

## Dead ends

I tried to propagate the finite-block exclusion near $1/2$ to a
zero-capacity interval. The loss $I(R:F|B)$ in Claim 4 is strictly
positive on mixed inputs, but I have no positive lower bound per use
as $n$ grows. Strict ordering need not survive taking suprema.
In particular if $\gamma^*(p)=1/2$ then the minimum blocklength
for positive coherent information must tend to infinity as damping
approaches $1/2$ from below, since every finite set of blocklengths
has maximum cutoff strictly below $1/2$. The completely depolarizing
fraction obtained by taking products decays exponentially, and the binary
product spectrum calculation is specific to a quartic. The finite witness
itself disproves tensorization of the one-use zero region. Even the
improved entropy comparison needs $KS>2$ and cannot reach $K\le4$.

## References and Novelty Check

- [2026-12-12-codex-new-r1-h.md](2026-12-12-codex-new-r1-h.md) for the
  affinities and low-temperature analysis, [2026-12-12-claude-opus-5-5-thermal-attenuator-transfer.md](2026-12-12-claude-opus-5-5-thermal-attenuator-transfer.md)
  for the conditional oscillator route, and the scheduled proof linked above.
  No oscillator hypothesis enters here.
- Khatri, Sharma and Wilde, *Phys. Rev. A* **102**, 012401 (2020),
  [v2, Prop. 2, (115)](https://arxiv.org/pdf/1903.07747) on
  antidegradability. Their diagonal reduction in (204) concerns reverse
  coherent information.
- García-Patrón et al., *Phys. Rev. Lett.* **102**, 210501 (2009),
  [v2, (11)–(14) and Appendix p. 7 after (36), Fig. 8](https://arxiv.org/pdf/0808.0210).
  Their bath parameter is $\alpha$ and retention is $\eta$. They already
  assert diagonal optimality for forward coherent information. Their
  analysis of the extra stationary points explicitly invokes a numerical
  search. Bausch and Leditzky, *New J. Phys.* **22**, 023005 (2020),
  [v2, §4.1 immediately after (10), Fig. 3](https://arxiv.org/pdf/1806.08781),
  cite that assertion and examine five bath populations. The scheduled
  proof gives an analytic justification and excludes all nondiagonal
  positive maximizers. The diagonal restriction itself is prior art.
- Bhalerao and Leditzky, [IEEE Trans. Inf. Theory (2026)](https://doi.org/10.1109/TIT.2026.3730244),
  [v1, §5.3, (5.38)–(5.40), Fig. 9 and Table 4](https://arxiv.org/pdf/2508.09978),
  report numerical separations for five baths. Their nine-use example at
  $(0.1,0.44035)$ in our $(p,g)$ order is a sample point, not a claimed
  limiting threshold. The repetition family is prior work. The proof here
  covers an interval at every bath with a much smaller guaranteed rate.
- Audenaert et al., [Commun. Math. Phys. **279**, 251–283 (2008)](https://doi.org/10.1007/s00220-008-0417-5),
  [v1, Thm. 2, (21)](https://arxiv.org/pdf/0708.4282) for
  the scheduled receiver bound. Claim 2 above uses a separate proof.
- Hayden, Jozsa, Petz and Winter, [Commun. Math. Phys. **246**, 359–374 (2004)](https://doi.org/10.1007/s00220-004-1049-z),
  [v2, Thm. 6, p. 4](https://arxiv.org/pdf/quant-ph/0304007),
  applied to $R,B,F$ in this order. The alternating sum uses the
  specific channel difference and is separate from that theorem.
- Web searches for generalized amplitude damping, GADC, single-letter
  coherent information, diagonal optimizer, superadditivity, thresholds
  and permutation-invariant codes, plus thermal-channel monotonicity
  and temperature ordering, did not turn up the strict rescaled
  cutoff ordering, the strict comparison at every finite blocklength
  or the all-bath separation. I make no absolute priority claim.

## IEEE T-IT Publication Triage

**PROMOTE to Full Paper** for independent review only. Correctness 4/5
(informal, formalization pending), Novelty 4/5, Significance 4/5,
Exposition 4/5. The main case is a converse for all one-use inputs
coupled to an unconditional separation at every positive temperature,
with a second structural comparison covering every finite blocklength.

**Strongest Case for Rejection.** The repetition family is known,
the diagonal restriction has long been used in numerical work,
$K$ changes the physical damping as temperature varies, and the certified
rate is tiny. Neither the exact threshold nor an operationally useful
rate follows. Strict ordering at finite blocklength does not settle
strict ordering after regularization. The analytic comparison proofs
and their uniform quantifiers must carry the paper.
