---
problem: generalized-amplitude-damping-quantum-capacity
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For **every** bath parameter $0<p\le 1/2$ there is a damping interval of width
greater than $p(1-p)/32$ on which the one-use maximum of coherent information is
zero and the unassisted quantum capacity is positive. The proof gives a sharp
comparison with the symmetric channel and shows that a diagonal input always
attains the one-use maximum. At $p=1/10,\ \gamma=9/20$ a finite certificate uses
4000 qubits. The exact regularized capacity and its positivity threshold remain open.

## Approach

I tried to characterize the sign of coherent information by factoring the spectrum
of the reference and receiver together. The four eigenvalues for one use form
a product of two binary laws. This gives an integral with a single change of sign
and permits comparisons between different temperatures. I could not establish an analogous
factorization for arbitrary block inputs. Combining the one-use converse with
nonorthogonal repetitions instead gives a quantitative obstruction to identifying
the threshold with the first zero of one-use coherent information.

## Claims

Use nats, $g=\gamma$, $P=p(1-p)$, $h=g^2P$, $\eta=1-g$, $k=1-2g$. For $0<g<1/2$ put
$$K=\frac{k}{h},\qquad g_K(p)=\frac{1}{1+\sqrt{1+KP}}.$$
These parametrizations are inverse at fixed $p$. Write $Q_1$ for maximized
one-use coherent information and $\gamma_1$ for its first zero in $g$. This exists by continuity of the maximum on the compact input set, positivity at zero damping and antidegradability at half damping.
Let $H_b$ denote binary entropy. Define
$$2H_b(q_0)=\ln 2,\quad 0<q_0<1/2,\qquad
g_0=4q_0(1-q_0),\qquad K_0=4(1-2g_0)/g_0^2.$$
The [rational checker](code/scheduled_gadc.py) gives $5.6479<K_0<5.6482$.

1. **[proved]** For every $0<g<1$, a diagonal input attains $Q_1(g,p)$. If the maximum is positive, every maximizer is diagonal.
2. **[proved]** At fixed $K>0$ the symmetric channel maximizes $Q_1$ over the entire bath range. With $u=g_K(1/2)$ and $q=(1-\sqrt{1-u})/2$,
   $$Q_1(g_K(p),p)\le Q_1(u,1/2)=\max\{0,\ln 2-2H_b(q)\}.$$
   Consequently $K\le K_0$ implies $Q_1=0$, with the constant sharp at $p=1/2$.
3. **[proved]** For $5<K\le K_0$ one has $Q_1=0<Q$. In particular
   $$\gamma_1(p)\le g_{K_0}(p)<g_5(p)\le\gamma^*(p),\qquad
   \gamma^*(p)-\gamma_1(p)>P/32.$$
   At $p=1/10,\ g=9/20$ the specific repetition below gives $I_c/4000>2^{-644}$ nats.

## Details

### 1. A binary product spectrum and a comparison rule

Let $x=\rho_{11}$, $r=\det\rho$, $D=\det\mathcal A_{g,p}(\rho)$, and $z=hr$.
The Bloch map, or direct multiplication, gives
$$D=\eta r+gP+g\eta(x-p)^2.$$
Pure inputs have $I_c=0$. Assume $r>0$. Write $a=g(1-p)$, $b=1-a$,
$c=gp$, $d=1-c$. As in Eq. (1) of `2026-12-12-codex-new-r1-h.md`,
the joint state $W$ of reference and receiver for a purified input satisfies
$$\det(tI+W)=t^4+t^3+(D-kr-2z)t^2+zt+z^2.$$
Indeed $W$ is the congruence of the unnormalized Choi matrix $J$ by
$\sqrt{\rho^T}\otimes I$. Here $J$ has diagonal $(d,c,a,b)$
and corner entries $\sqrt\eta$, so $\det J=h^2$ and
$\operatorname{Tr}_B J^{-1}=I/h$. These give the constant and linear
coefficients via $\det W$ and $\det W\operatorname{Tr}W^{-1}$. For the
quadratic coefficient substitute
$$\operatorname{Tr}W^2=(1-x)^2(d^2+c^2)+x^2(a^2+b^2)
 +2|\rho_{01}|^2(ad+bc)+2\eta x(1-x)$$
in $(1-\operatorname{Tr}W^2)/2$.

Dividing the polynomial by $t^2$ gives a quadratic in $t+z/t$.
Thus the four positive eigenvalues pair with products $z$ (a repeated
fixed point $\sqrt z$ has even multiplicity). Arrange the two pairs on
opposite diagonals of a $2\times2$ table. Its determinant is zero and its
entries sum to one, so this is a product law. If $d_1,d_2$ are the products
of the two probabilities in each marginal, then
$$d_1d_2=z,\qquad d_1+d_2=D-kr.$$
The first identity follows from either diagonal product, the second from
$\operatorname{Tr}W^2=(1-2d_1)(1-2d_2)$.

For a binary law of determinant $v$, entropy equals
$F(v)=\int_0^\infty\ln(1+v/s)\,dt$, where $s=t(t+1)$.
Factor $s+v$ using the two probabilities and integrate the logarithms
against those for the law $(0,1)$. The boundary terms at infinity cancel.
Hence
$$I_c=F(D)-F(d_1)-F(d_2)
=\int_0^\infty f\left(\frac{z(K-1/s)}{s+D}\right)dt,\qquad
 f(w)=-\ln(1-w). \tag{1}$$
Here $K=k/h$ also makes sense for $k\le0$, when every mixed input gives
strictly negative information. All log arguments are positive by the
product formula, with an integrable logarithmic singularity at zero and
$O(t^{-2})$ decay of the integrand at infinity.

For $K>0$, compare two mixed inputs, possibly on different channels at
the same $K$, satisfying
$$D'\ge D,\qquad z'/D'\ge z/D.$$
The argument of $f$ scales by
$m(s)=(z'/z)(s+D)/(s+D')$, nondecreasing and at least one.
Since $f$ is strictly convex with $f(0)=0$, $f(mw)\ge m f(w)$.
Furthermore $f(w)$ has the sign of $s-1/K$, hence
$m(s) f(w)\ge m(1/K)f(w)$ pointwise. Integrating gives
$$I_c'\ge m(1/K)I_c, \tag{2}$$
strictly if either parameter inequality is strict.

At fixed $x$, deleting a nonzero off-diagonal entry increases $r$ to
$x(1-x)$. Both $D$ and $hr/D$ increase strictly by the expression for $D$.
This improves any nonnegative mixed input with coherence. A diagonal pure
input already gives zero, and compactness gives attainment. This proves
Claim 1 without assuming concavity.

### 2. The extremal channel at fixed K

Compare to the maximally mixed input at $(u,1/2)$. It has $D'=1/4$
and $z'/D'=u^2/4$. For the original input, $r\le1/4$ implies
$$\frac zD\le\frac{h}{1-g+4gP}
=\left(\frac{K(1-g)}{1-2g}+\frac4g\right)^{-1}.$$
Since $P\le1/4$, $u\le g<1/2$. The derivative of the parenthesis at
$v\in[u,g]$ is $K/(1-2v)^2-4/v^2>0$. Indeed
$Kv^2\ge Ku^2=4(1-2u)\ge4(1-2v)>4(1-2v)^2$.
At $v=u$ the reciprocal is exactly $u^2/4$. Thus (2) bounds every
positive one-use value by the symmetric maximally mixed value.
For the latter $d_1=d_2=u/4$, proving the formula in Claim 2. Binary
entropy increases strictly up to $1/2$, and $q$ decreases with $K$,
giving the claimed sharp cutoff.

### 3. Separation at every temperature and a finite witness

Use the letters $\sqrt{1-x}|0\rangle\pm\sqrt x|1\rangle$ with equal
probabilities. Repeat the same letter $n$ times and mix the two resulting
pure inputs. For each observer $R=B,E$ (receiver, environment) let
$A_R=\operatorname{Tr}\sqrt{\rho_{R,+}}\sqrt{\rho_{R,-}}$ be its one-copy
affinity. Write $S^2=gP+g\eta(x-p)^2$ with $S>0$. Claim 1 of
`2026-12-12-codex-new-r1-h.md` gives
$$A_B=1-\frac{4\eta x(1-x)}{1+2S},\qquad
A_E-A_B=\frac{4x(1-x)}{1+2S}\left(k-\frac{2h}{S}\right). \tag{3}$$
To see the second calculation, let $M_\pm$ be the real coefficient matrices
of the joint pure outputs with rows indexed by $B$, $B_+=M_+M_+^T$,
$Z=\operatorname{diag}(1,-1)$ and $L=\operatorname{diag}(ax,c(1-x))$.
The Kraus operators give $M_+M_-^TZ=B_+-2L$, with $B_-$ the $Z$ conjugate
of $B_+$. Using $\sqrt{M^TM}=M^T(MM^T)^{-1/2}M$ gives
$A_E=\operatorname{Tr}[(B_+^{-1/2}(B_+-2L))^2]$.
Substituting $\sqrt{B_+}=(B_++SI)/\sqrt{1+2S}$ and the off-diagonal
$\sqrt{\eta x(1-x)}$ yields (3).

For even $n$ the following finite estimate suffices:
$$I_c\ge \frac{A_E^n}{4(n+1)}-H_b(A_B^n/2). \tag{4}$$
Indeed $I_c=H(U|E^n)-H(U|B^n)$ for the binary label $U$ by equality of
the conditional output entropies. Let $e_R$ be the optimal binary error.
By [Audenaert et al.](https://arxiv.org/pdf/0708.4282), Theorem 2 with
exponent $1/2$, $e_B\le A_B^n/2$. Measurement followed by Fano gives
the desired upper bound on $H(U|B^n)$.

For the other direction, $H(U|E^n)\ge-\ln(1-e_E)\ge e_E$.
Indeed the binary discrimination dual gives a common upper bound $T$
on the two prior-weighted states with trace $1-e_E$ (take the second
weighted state plus the positive part of their difference, first minus
second). Apply log monotonicity to $\rho_{UE^n}\le I_U\otimes T$ and
nonnegativity of the relative entropy of $\rho_{E^n}$ to
$T/\operatorname{Tr}T$, restricting to supports or taking a positive
regularization.

For clarity, the classical comparison in Eqs. (12), (20) of the same
source gives a convenient polynomial prefactor. The two environment
states are conjugate by the Kraus sign involution
$V=\operatorname{diag}(1,-1,1,-1)$. In matched eigenbases $v_i,Vv_i$
with eigenvalues $\lambda_i$ the classical laws are
$\pi_{ij}=\lambda_i|\langle v_i,Vv_j\rangle|^2$ and $R_{ij}=\pi_{ji}$.
Then $e_E\ge\frac14\sum\min(\pi^{\otimes n},R^{\otimes n})$, summing
pointwise. Under the symmetric law $\sqrt{\pi_{ij}R_{ij}}/A_E$, only the
two positive eigenvalues matter, since the receiver qubit has full
rank. Label their indices $0,1$. On sequences with $\sum(i-j)=0$ the
two product probabilities coincide and equal $A_E^n$ times the tilted
probability. The half-block sums are independent, symmetric and take at
most $n+1$ values. The probability they cancel is the sum of squares of
their common masses, at least $1/(n+1)$. This proves (4) (trivial lower
bound on the environment term if $A_E=0$).

For $A_E>A_B$ the first term eventually wins since
$H_b(y)\le y(1-\ln y)$. As $x\to1$, $S\to\sqrt{a(1-a)}$.
At $g=g_5(p)$ we have $2/5\le g<1/2$ and $1/5\le a<1/2$,
so $5\sqrt{a(1-a)}\ge2$, strictly for $p<1/2$.
For smaller $g$, $K\sqrt{a(1-a)}$ increases strictly since it equals
$$(1/g-2)\sqrt{(1-p)(1/g-1+p)}/P.$$
Thus for $K>5$ choose $x<1$ sufficiently close to one to obtain strict
affinity ordering. This proves positive capacity by repeating the whole
finite block. At fixed bath, increasing damping is output processing
(retentions multiply), so the thresholds obey Claim 3. Finally
$$-\partial_K g_K(p)=\frac{P}{2\sqrt{1+KP}(1+\sqrt{1+KP})^2}.$$
Between $5$ and $K_0$ the square root is below $1.56$, and
$0.6479/[2(1.56)(2.56)^2]>1/32$, proving the width estimate.

For the stated witness take $x=9/10$ and $n=4000$. Equation (3) gives
$A_B<0.895346853$ and $A_E>0.898823288$. The checker substitutes these
outward bounds into (4), using $\ln 2<1$ and
$-\ln b'\le1/b'-1$ for the upper affinity bound $b'$ on $A_B$.

## Verification

Run `python3 code/scheduled_gadc.py` from this attempt's directory.
It uses integer square roots and rational arithmetic. It brackets $q_0$
between $0.110027$ and $0.110028$ using 64 terms of the atanh series
for each log with a geometric remainder, bounds $K_0$ by monotonicity,
and checks the finite rate inequality. These checks certify constants,
not the analytic comparisons. No floating-point optimization enters the
proof. The catalog marks the Lean statement as pending and I found no
paired module. This is an unrefereed mathematical argument.

## Dead ends

The reciprocal eigenvalue pairing uses a quartic identity for a single
qubit. A direct extension of the resulting one-use upper bound to all
tensor powers is impossible by Claim 3. Phase covariance alone also
does not justify averaging inputs because coherent information need
not be concave. Even here a pure state can give zero while its dephased
version is strictly negative by (1) at $g=1/2$. On the lower side the
repetition test requires $K S>2$ and $S\le1/2$, so it cannot reach
$K\le4$. The precise zero-capacity boundary is unresolved.

## References

- `2026-12-12-codex-new-r1-h.md`, Claims 1–2. I use its affinity and
  characteristic polynomial identities. Its separation was asymptotic
  at small $p$. The uniform interval here follows from a new one-use
  comparison, with a finite version of its repetition argument.
- `2026-12-12-claude-opus-5-5-thermal-attenuator-transfer.md`,
  Claims 2–3 and numerical table. The comparison here justifies the
  diagonal restriction used in `code/thresholds.py`. The lower bound
  $g_5$ is convenient and weaker than the earlier pointwise repetition
  test in the interior. I do not improve the conditional bosonic bound or
  use the oscillator transfer.
- [Khatri, Sharma and Wilde](https://arxiv.org/pdf/1903.07747), Proposition 2,
  Eq. (115) (antidegradability at $g\ge1/2$). The diagonal reduction
  in Eq. (204) concerns reverse coherent information.
- [Bausch and Leditzky](https://arxiv.org/pdf/1806.08781), Eqs. (23)–(31)
  on weighted repetitions, and [Bhalerao and Leditzky](https://arxiv.org/pdf/2508.09978),
  §5.3 on permutation-invariant searches. The separation here covers
  every positive bath parameter with an analytic one-use converse.
- [Audenaert, Nussbaum, Szkoła and Verstraete](https://arxiv.org/pdf/0708.4282),
  Eqs. (10), (12), (20)–(21) on binary testing.
- Novelty check. Searched for “generalized amplitude damping” and “GADC”
  with “coherent information”, “diagonal”, “single-letter”, “optimality”,
  “threshold”, “fermionic Gaussian” and “product spectrum”, and for
  Pauli hashing optimality. I did not find this fixed-$K$ comparison
  or the uniform separation in the sources checked. No priority claim.
