---
problem: bb84-channel-quantum-capacity
date: 2026-12-14
attempter: codex-audit-and-sharpening
model: GPT-6
type: new-bound
status: unverified
---

## Summary

At low noise the possible gain over hashing is at most
$\exp[-(1/4-o(1))\ln(1/q)/q]$ nats per use, uniformly over block length. I obtain
the exact leading logarithmic constant for the **one-site comparison with arbitrary
quantum side information** underlying this converse. I also extend the exact finite-block
window and audit both oscillator constructions. The threshold and the exact positive
capacity at any fixed interior noise remain open.

## Approach

I tried to prove hashing optimal by comparing every receiver output to its
environment. The counterexample in `2026-12-14-codex-scheduled.md` shows why the
comparison can fail with an unrestricted reference. How *large* can the failure be?
An extreme ratio between two reference eigenvalues can erase the receiver's
advantage. I compare the two entropy deficits entry by entry, retaining the
logarithm of that ratio with its exact leading coefficient. Positivity then bounds
the aggregate weight of all entries with sufficiently extreme ratios, even when
the reference has unbounded dimension across the optimization.

Throughout, entropies and coherent information use nats unless bits are specified.
Let $B=\mathcal B_q$, $E$ its Pauli complement, $\pi=I/2$, and
$\tau=E(\pi)=\operatorname{diag}p$, with $p$ the two-bit product Bernoulli law.
For a state $\rho$ on a qubit and a finite reference with marginal $S$, define
$D_C=D((C\otimes\mathrm{id})\rho\Vert C(\pi)\otimes S)$ for $C=B,E$.
For an $n$-qubit input $\eta$ let $L_B=D(B^{\otimes n}\eta\Vert\pi^{\otimes n})$
and $G=I_c(\eta,B^{\otimes n})-n(\ln2-2h(q))$, with $h$ binary entropy.

## Claims

1. **[proved]** For $0<q\le10^{-3}$ put
   $a=\ln((1-q)/q)$, $d=4q+q^2$, $Y=(a-5)/d$ and $U=4d\exp(-1-Y)$.
   Then $D_E-(1-q^2)D_B\le U$ and $G+q^2L_B\le nU$.
   The maximum gain per use lies in $[0,U]$ at every length and in the
   regularized limit. For any qubit Pauli law with **total** nonidentity mass
   $q$ in this range, the same bounds hold with baseline $\ln2-H(p)$.
2. **[proved]** For BB84 the local comparison is sharp on this logarithmic scale.
   With the supremum over all finite references and joint states,
   $$
   \lim_{q\downarrow0}\frac{q}{\ln(1/q)}
      \ln\sup_{\rho}(D_E-D_B)=-\frac14.
   $$
   More generally for $p_0=1-q$, $p_k=q u_k$ with fixed
   $u_X+u_Y+u_Z=1$ and each $u_k>0$, the limit is
   $-1/[4(1-\min_k u_k)]$. The corresponding limsup upper bound
   applies to the regularized gain, with $\ln0=-\infty$.
3. **[proved]** For BB84 the unique maximizer is the maximally mixed input
   whenever $2\sqrt r+\sqrt{nU(1+r)^n/q^2}/\ln2<1$, where
   $r=2\sqrt{q(1-q)}/(1-2q)^2$. In particular this holds through
   $n\le K q^{-3/2}\ln(1/q)$ for every fixed $0<K<1/8$ at sufficiently small
   $q$. At $q=10^{-3},10^{-4}$ respectively it holds through $7200,525000$
   uses and the regularized gains are below $10^{-209},10^{-4574}$ bits per use.
4. **[proved]** Conditional on the flagged oscillator certificate at $51/400$
   in `2026-12-12-claude-opus-5-5-gad-and-certificates.md` and the finite
   transfer argument of `2026-12-12-codex-new-r1-c.md`, one obtains the explicit
   $Q(\mathcal B_q)>2.6\cdot10^{-22}$ qubits per use for $0<q\le51/400$.
   This combines the two arguments and improves the explicit rate, without
   moving the certified noise point.

5. **[proved]** Every finite-dimensional degradable extension of BB84,
   even allowing arbitrary receiver postprocessing to obtain $B$, has
   quantum capacity in bits at least
   $$
   \frac{(1-2q-2\sqrt{q(1-q)})_+^2}{4\ln2}.
   $$
   Hence the infimum of these upper bounds cannot certify zero capacity
   strictly below $(1-1/\sqrt2)/2$.

## Details

### Claim 1. A quadratic comparison with a bounded remainder

Suppose $W>0$ is a state and $0\le W+J\le4W$ is a state. In an eigenbasis
of $W$ with eigenvalues $w_i$ write
$$
 H=\sum_{ij}|J_{ij}|^2\frac{\ln w_i-\ln w_j}{w_i-w_j},
 \qquad T=\sum_{ij}\frac{2|J_{ij}|^2}{w_i+w_j},
$$
using $1/w_i$ at equality. Then
$$
 \tfrac12 H-\tfrac{\ln4}{4}T
 \ \le D(W+J\Vert W)\le\
 \tfrac12 H+\tfrac{\ln2+3/2}{4}T. \tag{1}
$$
The point is that $T$ has no logarithmic enhancement when eigenvalues separate.

Here is a derivation. Write $F_\pm(t)=\operatorname{Tr}(\pm J-tW)_+$
for $t>0$. Frenkel's integral [F, Thm. 6] gives
$$
 D=\int_0^3\frac{F_+(t)}{1+t}\,dt+
    \int_0^1\frac{F_-(t)}{1-t}\,dt,
 \qquad H/2=\int_0^3 F_+(t)\,dt+\int_0^1 F_-(t)\,dt .
$$
For a direct check let $Z_s=(W+sI)^{-1/2}J(W+sI)^{-1/2}$.
The integral over $s>0$ of $\operatorname{Tr}[Z_s-\ln(I+Z_s)]$
is $D$ by taking log determinants and integrating the scalar logarithms
(the linear trace terms cancel at infinity). The integral of
$\operatorname{Tr}Z_s^2$ is $H$ by partial fractions. For each sign the
integral over $s$ of the number of eigenvalues of $\pm Z_s$ exceeding $t$
is $F_\pm(t)/t$, by congruence with $\pm J-tW-tsI$. Integrating the
scalar derivatives $t/(1\pm t)$ or $t$ now gives both identities by
nonnegative integration, including when $W+J$ is singular.

For the positive spectral projection $P$ of $\pm J-tW$, weighted
Cauchy–Schwarz gives $|\operatorname{Tr}PJ|\le\sqrt{T\operatorname{Tr}(WP)}$
since $P^2=P$. Maximization over $\operatorname{Tr}(WP)$ gives
$F_\pm(t)\le T/(4t)$. Also $F_-$ is convex as a supremum of affine
functions of $t$ over projections, and vanishes at 1. Thus
$F_-(t)\le T(1-t)$ on $[1/2,1]$. The negative correction to $H/2$
has magnitude at most $T\ln4/4$ by integration on $[0,3]$.
The positive correction is at most
$T(\ln2/4+\int_{1/2}^1 t\,dt)$, proving (1).

### Claim 1 continued. Resolving the reference spectrum

Restrict to the support of $S=\operatorname{diag}(s_j)$. Write
$\rho=(I\otimes S+\sum_{k\ne0} P_k\otimes J_k)/2$ in Hermitian Paulis,
with addition of labels modulo two in each bit. Twirling on the input gives
$\pi\otimes S\ge\rho/4$ and hence (1) applies to both outputs, restricting
the environment to positive error probabilities. Also $-S\le J_k\le S$
by measuring $P_k$, so $K_k=S^{-1/2}J_k S^{-1/2}$ is a Hermitian contraction.

Fix an ordered entry $j,l$ with $s_j\le s_l$ and let $y=\ln(s_l/s_j)$.
For the reversed entry interchange indices, since the summed coefficients
are symmetric. Define
$$
 g(z)=\frac{z}{1-e^{-z}},\qquad f(z)=\frac{2}{1+e^{-z}},
 \qquad g(0)=1.
$$
The coefficients of $|(J_k)_{jl}|^2/s_l$ in $(H,T)$ are
$$
 B:\quad \lambda_k^2(g(y),f(y)),\qquad
 E:\quad (g_E,f_E)=
 \sum_{i:p_i p_{i+k}>0}p_i(g,f)\left(y+\ln\frac{p_{i+k}}{p_i}\right). \tag{2}
$$
Indeed the receiver has Pauli multiplier $\lambda_k$ and
$\operatorname{Tr}(P_kP_m)=2\delta_{km}$, canceling cross terms at the
repeated eigenvalues $s_j/2$. The environment entry connecting error
labels $i,i+k$ is $\sqrt{p_i p_{i+k}}(J_k)_{jl}$ up to phase. Its
comparison eigenvalues are $p_i s_j,p_{i+k}s_l$, giving (2).

The function $g$ is increasing and 1-Lipschitz by $e^z\ge1+z$ and
$g(z)-g(-z)=z$. Also $f\le g$ by the arithmetic versus logarithmic
mean inequality, $f\le2\min(1,e^z)$ and $g(z)\le1+z_+$.
For BB84 take $w=1,1,2$ for $X,Z,Y$ respectively. Then
$\lambda_k=(1-2q)^w$ and the random shift in (2) has law
$-wa+2a\operatorname{Bin}(w,q)$. Consequently
$$
 g_E\le g(y-wa)+0.028,\qquad f_E\le 2(e^{y-wa}+0.002),
 \qquad b_k=(1-q^2)\lambda_k^2\ge0.991,\quad 1-b_k\le wd. \tag{3}
$$
Here $2wqa\le4q\ln(1/q)<0.028$ and the chance of a nonzero binomial
count is at most $wq$. For general total error $q$ take $w=1$.
The identity shift is at most $-a$ when present. By the Lipschitz bound
the excess over $g(y-a)$ is at most
$q a+\sum_{i\ne0}p_i\ln(1/p_i)\le q(a+\ln(3/q))<0.028$,
with zero terms omitted. The remaining mass is at most $q$ and
$\lambda_k\ge1-2q$. This proves (3) for both parametrizations.

By (1) the coefficient in the upper bound for $D_E-(1-q^2)D_B$ is at most
$$
 C=\tfrac12g_E+0.55 f_E-b_k(\tfrac12g(y)-0.35 f(y)).
$$
The following three ranges keep the numerical margins explicit.

- For $0\le y\le3.7$, $wa-y>3.2$ and $e^{3.2}>24$. The first two terms
  sum to at most $(3.2/23+0.028)/2+1.1(1/24+0.002)<0.991\cdot0.15$.
  The subtracted quantity is at least $0.991\cdot0.15$ by $f\le g$ and $g(y)\ge1$.
- For $3.7\le y\le wa$, the first two terms sum to at most
  $1.05\cdot1.028<0.991(3.7/2-0.70)$ using $f_E\le g_E$.
- For $y\ge wa$, $2C\le (1-b_k)y-wa+1+0.028+2.2+1.4\le wd(y-Y)$.

Now $|(J_k)_{jl}|^2/s_l=s_l e^{-y}|(K_k)_{jl}|^2$.
The maximum of $e^{-y}(y-Y)_+$ is $e^{-1-Y}$. Sum first over the
smaller eigenvalue index using $\sum_j |(K_k)_{jl}|^2\le1$, then over
$l$ with $\sum_l s_l=1$. Include both orientations and use $\sum_k w\le4$.
This gives the claimed $U$, independently of reference dimension.

For tensor powers, $G=D(E^{\otimes n}\eta\Vert\tau^{\otimes n})-L_B$
because each environment marginal has diagonal $p$. Switch one receiver
output at a time to its complement with reference $E_{<i}B_{>i}$. The reference
deficits cancel in each difference and the sum telescopes to $G$. The
local $D_B$ terms sum to at least $L_B$, by discarding $E_{<i}$ and using
the conditional entropy chain rule. The uniform input gives $G=0$. No
assumption on the one-use optimizer or attainment of the regularized
supremum is needed.

### Claim 2. Matching local obstruction

For a fixed full-support ray one can use $d=4q(1-\min u_k)+q^2$
in (3) because $\lambda_k=1-2q(1-u_k)$. All other inequalities persist.
This gives both limsup assertions.

For the reverse local bound use the uniform pair of $P_k$ eigenstates
correlated with pure references $\sqrt{1-t}|0\rangle\pm\sqrt t|1\rangle$,
with matching signs. Put $z=1-\lambda_k^2$, $x(1-x)=t(1-t)z$ with
$x\le1/2$, and $p'_i=p_{i+k}$. Direct diagonalization gives
$$
 D_E-D_B=h(x)-[H((1-t)p+tp')-H(p)]
 \ \ge t(1-t)z\ln(1/t)-t D(p'\Vert p). \tag{4}
$$
Indeed the receiver's conditional reference states have determinant
$t(1-t)z$. The environment-reference output is $VV^*$ with $V$
formed by stacking $\sqrt{1-t}\sqrt\tau$ and $\sqrt{t}\sqrt\tau U_k$,
where $(U_k)_{ij}=\operatorname{Tr}(P_j P_i P_k)/2$ is a Hermitian
phased permutation. Thus $V^*V$ has diagonal law $(1-t)p+tp'$.
Use entropy concavity at $p$, $H(p')=H(p)$ and
$t(1-t)z\le x\le t$ for $t\le1/2$.

For BB84 choose $X$, so $z\sim4q$ and $D(p'\Vert p)=(1-2q)a$.
On a full-support ray choose $k$ minimizing $u_k$, so $z\sim4q(1-u_k)$
and $D(p'\Vert p)=\ln(1/q)+O(1)$ by isolating the shifted identity.
For fixed $\delta>0$ set $t=\exp[-(1+\delta)D(p'\Vert p)/z]$.
The right side of (4) is at least $t\delta D(p'\Vert p)/2$ at
sufficiently small $q$. Taking logs and then $\delta\downarrow0$ gives
the limits. For every fixed interior BB84 noise (4) is positive at
sufficiently small $t$, as in the scheduled attempt.

### Claim 3. Exact finite-block window

Here is the second comparison from `2026-12-14-codex-scheduled.md`, with
its dependence on the new bound explicit. For $\beta=B^{\otimes n}\eta$
write $\beta_k=\operatorname{Tr}(P_k\beta)$ for Pauli strings. The environment
deficit $L_E$ is at most $\sum_{k\ne0}r^{w(k)}\beta_k^2$, with $w$ counting
all label bits. Indeed for any state $V$ and positive definite state $W$,
$D(V\Vert W)\le H_W(V-W)$ with $H$ as in (1). Along the linear interpolation
the log-resolvent Hessian at time $t<1$ is at most $H_W/(1-t)$:
replace the interpolant by $(1-t)W$ in both inverse factors of the positive
tensor-product quadratic form, then rescale the integration variable.
Integration against $1-t$ gives the assertion by continuity. Bound the
divided difference by $1/\sqrt{w_iw_j}$ by Cauchy–Schwarz on the resolvents.
For a difference of error labels $k$, the overlap
$\sum_i\sqrt{p_i p_{i+k}}=(2\sqrt{q(1-q)})^{w(k)}$ with product weights.
Division by the squared receiver multiplier gives the claimed sum.

Clip $\beta$ at $2/2^n$. For $F(x)=x\ln x-x+1$ one has
$(\min(x,2)-1)^2\le4F(x)$ and $(x-2)_+\ln2\le F(x)$ by the second
derivative below 2 and the slope above 2. Pauli Parseval therefore
bounds the clipped nonconstant weighted norm by $2\sqrt{r L_B}$, and
the excess trace is at most $L_B/\ln2$. Any state has weighted norm at
most $(1+r)^{n/2}$ by retaining each site independently with probability
$r$ and bounding the sum of squared coefficients supported on retained
sites $A$ by $2^{|A|}\operatorname{Tr}\beta_A^2\le2^{|A|}$ for that state.
Consequently
$$
 \sqrt{L_E}\le2\sqrt{rL_B}+(1+r)^{n/2}L_B/\ln2.
$$
If $G\ge0$, Claim 1 gives $L_B\le nU/q^2$. The strict criterion forces
$L_B=0$, hence uniform input by invertibility. The logarithm of
$nU(1+r)^n/q^2$ is bounded above by
$(-1/4+2K+o(1))\ln(1/q)/q$ throughout the stated range.
Likewise the scheduled attempt's commuting-check conclusion strengthens
to $k/n\le 2U(1-2q)^{-4w}/q^2$ for $k$ independent checks of support
at most $w$. Each measurement gives at least $(1-2q)^{4w}/2$ deficit
by Pinsker, and the joint uniform law under $\pi^{\otimes n}$ allows
the deficits to be summed.

### Claim 4. Finite transfer and certificate audit

In the rotated frame write $b=(1-2q)^2$, $d_0=(1-b)/2$,
$a_0=1-d_0$, $t=d_0/a_0$. The downward and upward qubit damping steps
with probabilities $t,d_0$ fix the uniform state in composition and
produce multipliers $(\sqrt b,\sqrt b,b)$. This also checks the exact
generalized amplitude damping identity at thermal parameter $1/2$ and
damping $4q(1-q)$, including $q=0$ by continuity. Composition multiplies
$1-2q$, so the two thresholds transform monotonically.

For the finite transfer I rechecked the successive estimates of
`2026-12-12-codex-new-r1-c.md`, Claim 1, with $D$ the cutoff and
$n\ge64D^2$, $b\ge1/2$.

- Downward damping on level $s$ with $h$ decays has symmetric projection
  squared $\binom{n-h}{s-h}/\binom n{s-h}$. Its deficit is at most
  $h(s-h)/n$ by sampling without replacement. The joint Kraus columns
  have disjoint supports and permutation invariance removes cross blocks,
  giving the stated $3D^2/n$ full trace norm including leakage.
- For the upward generator the determinant is $a_0d_0$. The spin
  multiplicity times determinant power times the middle diagonal element
  is $\Pr(k)(n-2k+1)t^l/(n-k+1)$ under the auxiliary binomial law.
  The two triangular factors contribute the respective
  $\sqrt{\binom{l+s}s\binom{n-2k-l}s/\binom ns}\,a_0^{-s/2}$.
  Dividing by the amplifier amplitudes gives exactly the displayed
  $F_{sl}$ in that attempt, including the empty product at $s=0$.
  The good range implies $n-2k\ge7n/16\ge D$.
- At $x=0$ the logarithm bound $7D^2/n$ follows by summing the normalized
  deviations using $b\ge1/2$. The good-range numerator factors exceed
  $2/5$ and the varying denominator exceeds $7/10$.
  Hence the logarithmic derivative bounds $6D,27D$ hold. Since
  $7/64+6/32<\ln2$, the derivative bounds $12D,126D^2$ follow.
  On bad sectors the probability and first absolute moment bounds
  $256D^2/n,8D/n$ follow from the second moment. Taylor's remainder
  contributes at most $126D^2/(8n)$, giving the mean constant
  $14+16+256+96=382$. For the second moment,
  $2\cdot14^2/64+72+256<400$. Disjoint columns control both operator
  norms in the expansion. The reference-valued flag difference is minus
  the retained partial trace. Thus the **half** trace norm constant can
  be taken as $2\cdot382+400+3/2<1166$.
- The earlier rate calculation with $D=840$, $n=10^{21}$ passes using
  Lin's reported Table S1 enclosure. The two curvature coefficients at
  $q=1/8$ also agree upon substituting $(49,7,1,7)/64$ in label order
  $I,X,Y,Z$ and using $\ln7>27/14$.

For the stronger stored witness, $D=740$, $n=8\cdot10^{15}$ give
half trace distance $<8\cdot10^{-8}$. Winter's bound [W, Lemma 2]
for the reference qubit costs at most $28\cdot8\cdot10^{-8}$ bits
since $3(1+\epsilon)/\epsilon<2^{26}$ at $\epsilon=8\cdot10^{-8}$.
Subtract this from $4.379\cdot10^{-6}$ bits and divide by $n$.
Removing the decoder cannot reduce coherent information. Repeating the
block, monotonicity and finite-block continuity yield Claim 4 and the
strict threshold lower bound conditional on the stated inputs.

### Claim 5. Why degradable flags cannot lower the zero threshold

Write $B=C\circ M$ with $M$ degradable and $M^c=T\circ M$.
Feed $M$ the equiprobable $X$ eigenstates, keeping a classical label.
The difference of the two Holevo informations for $M,M^c$ equals
$I_c(\pi,M)$ since each pure letter gives equal output and environment
entropies. Apply [J, Thm. 2.1, Remark 2.2] to the labeled output
versus its product of marginals under $\mathrm{id}\otimes T$. The
recovery acts on the channel register alone because the comparison state
is a product. If $\delta=I_c(\pi,M)$ in nats, the recovered labeled
state has root fidelity at least $e^{-\delta/2}$. Its half trace distance
is thus at most $\sqrt\delta$, also after $C$. Equivalently the two
letters' mean reconstruction error in half trace distance is at most
$\sqrt\delta$.

The complementary output $M^c$ can be obtained from $E$ by discarding
the environment of $C$ in a composite dilation, up to an isometry by
Stinespring uniqueness. For the two letters, $E$ has half trace distance
$\sum_i\sqrt{p_i p_{i+X}}=2\sqrt{q(1-q)}$ by the phased permutation
formula in (2). The reconstructed pair therefore has distance at most
this large. The true $B$ pair has distance $1-2q$. Triangle inequality
gives $1-2q\le2\sqrt{q(1-q)}+2\sqrt\delta$. The unassisted capacity
of $M$ is at least $\delta/\ln2$ bits. This proves the obstruction
uniformly over extension dimensions.

The catalog's suggestion that degradable flags give a zero threshold
around $0.14$ has no support in [K, Fig. 3] and conflicts with Claim 5
if interpreted as a strict improvement. The Bell-diagonal extension test
[C, Thm. 1] gives $\sum p_i^2-4\sqrt{\prod p_i}=b\le1/2$ for
antidegradability. The exact boundary lies **above** $0.1464$ and
below $0.14645$. The earlier literal inequality $q^*\le0.1464$ needs
outward rounding. Neither observation proves positivity up to that boundary.

## Verification

The problem has `lean_status: pending`. I found no BB84 module or frozen
statement in `lean/InfoTheory/Problems/`. All conclusions concern the written
unassisted capacity. No formal resolution or Lean verification is claimed.

I audited the scheduled proof independently. The binary Holevo bound uses
$x(1-x)=u(1-u)P^2$ and $x\le u\le1/2$, so $x\le uP^2$. The rotated
Petz powers of the reference cancel, and pairing error labels gives the
cosine with half the integration variable of [J]. The two-dimensional
fidelity computation yields a contraction by $|1-2u|$, also when the
purifications coincide. The triangle loss $(1-c)^2d_{\rm orbit}^2/4$,
binary entropy maximum, penalty $2qs$ and telescoping directions check out.
For zero error probabilities one restricts the complement support.
The general Pauli pair normalization uses a weight sum at least $(1-m)/2$
with difference at most $m$, sufficient under $m<1/3$. The old tail and
commuting-check constants follow as in Claim 3. The old asymptotic
coefficients are $-1/8+2K$ and $-1/8+8K$, respectively. The local
counterexample also follows from (4). I found no substantive error there.

I reran the inline exact checks of the first attempt and the following
commands from this problem's `code/` directory, with Python 3, NumPy,
SciPy, SymPy, mpmath and python-flint 0.9.0 as applicable.

```
python3 -B verify_bb84_audit.py
python3 -B scheduled_low_noise.py
python3 -B check_gad_equivalence.py
python3 -B float_check.py cert_bb84_q51_400.json 700 740 780
python3 -B float_check.py cert_bb84_q629_5000.json 560 600 640
python3 -B probe_lin.py 0.3975 300 420 10.322 1.326 0.466 0,1
python3 -B probe_lin.py 0.3975 300 420 10.322 -1.326 0.466 0,1
python3 -B climb_bb84.py --M 12 --K 24 --v-list 0.5 --nbar 2 --r 0.5 --maxiter 1 --rounds 1 --out-dir /tmp
for f in cert_bb84_*.json; do
  python3 -B verify_bb84.py "$f" --checker arb --prec 256
  python3 -B verify_bb84.py "$f" --checker iv --dps 40
done
```

[The independent checker](code/verify_bb84_audit.py) uses exact rational
arithmetic, the positive series for $-\ln(1-z)$ through degree 60 with
geometric remainder and integer square roots rounded up. It verifies
the constants in the three ranges, old and new finite endpoints, input
support, thresholds and conditional rates. The old exact checker passed
all 60 multiplier tests and both rate tests. These scalar checks do
not verify the analytic comparison or diagonalize any oscillator output.

The symbolic check vanishes after using $|\sqrt{1-q}|^2=1-q$ and
the three rational spot checks vanish directly. Both float cutoff sweeps
agree at the displayed precision for coherent information. At the largest
cutoffs the float erasure probabilities can turn slightly negative.
Neither squeezed seed gave a positive value. After the smoke test, the coordinator reran
`python3 -B climb_bb84.py --mod 3 --res 0 1 --M 150 --K 230 --v-list 0.36 0.37 --out-dir "$(mktemp -d)"`
from the code directory with default optimizer settings. The floating-point
continuation returned approximately $0.012903$ and $0.002987$ bits,
respectively. These are heuristic values only.

I checked the two interval wrappers and the shared dependencies' loss and
amplifier powers, modular block indices, reference-valued tail subtraction,
polar-factor residuals and entropy endpoint/peak tests. The Arb wrapper
prints a dummy two-Pauli label but overrides the weights before deriving
the actual parameters. The IV header describes a different residual
than the implementation, which correctly uses $MU-UD$ and adds the
rounding and orthogonality costs. The $629/5000$ reruns both certified
positivity, with Arb center $3.54063480699577\cdot10^{-5}$ and IV
enclosure $[3.540614,3.540655]\cdot10^{-5}$ bits. The IV interval alone
does not certify agreement to ten digits. Both $51/400$ reruns certified positivity and reproduced the logged endpoints.
Arb at 256 bits took 548.1 seconds and gave
$4.37995652292493\cdot10^{-6}\pm4\cdot10^{-21}$ bits.
The 40-decimal IV run took 746.83 seconds. Its output
requires the outward enclosure $[4.379662,4.380204]\cdot10^{-6}$,
not the previously printed upper endpoint $4.380203\cdot10^{-6}$.
For the two original IV logs one can safely quote Weyl radii below
$5.75\cdot10^{-15}$ and $5.84\cdot10^{-15}$ respectively in order
$51/400,629/5000$. These small reporting errors do not affect positivity.

## Dead Ends

The local converse is sharp even with a separable qubit reference, but
its maximizing spectral asymmetry need not be attainable along a chain
of actual complementary and receiver outputs. I could not turn the
local obstruction into a lower bound on regularized gain. The clipped
tail in Claim 3 grows like $(1+r)^{n/2}$ at fixed noise. At the opposite
end, optimizing degradable flags cannot settle a strict gap below
antidegradability by Claim 5. The oscillator transfer remains one-way
and gives no converse.

## Novelty Check

I searched for BB84, independent X–Z and Pauli capacity with “low noise”,
“hashing”, “exponential”, “superadditivity”, “approximate degradability”,
“recovery”, “degradable extension”, “zero”, “Frenkel”, “SLD” and
“quadratic approximation”. I checked the three prior attempts, the
sources below and related depolarizing-channel attempts on complete
less-noisy comparisons. The accepted [L] article discusses XZ on p. 5.
The extended version's Corollary 18 prints a quantum correction
$-32q^2\log_2q+O(q^2)$ and labels the preceding one-use optimizer
identification numerical. Claims 1–3 require no such assumption.
The scheduled bound already beats that polynomial scale. The advance
here over the scheduled exponent $-1/(8q)+o(1/q)$ is the extra
$\ln(1/q)$ factor with sharp local coefficient, and an exact block
window growing by a logarithmic factor. The integral representation,
the local example and the tail estimate have clear precedents. I did
not locate this uniform remainder comparison and matching local limit
in the sources checked. I make no priority claim for Claim 4 or 5.

## IEEE T-IT Publication Triage

**PROMOTE to Full Paper** as a research candidate for **Claims 1–3
together with the scheduled attempt**. Correctness **4/5** pending
formal verification and independent review of the new proof, novelty
**4/5**, significance **4/5**, exposition **4/5**. The structural
contribution is the uniform estimate (1) controlling all reference
dimensions and its sharp use in a regularized converse. Claim 4 alone
is routine combination, and Claim 5 is a useful diagnostic. Both are
**HOLD / DO NOT PAPER** as standalone results. No manuscript is
cleared under the Lean gate.

### Strongest Case for Rejection

The sharp exponent belongs to a relaxation. Actual capacity may still
equal hashing identically near zero, and this bound does not determine
even the sign of the true gap. Compared only with the scheduled attempt,
another small numerical remainder would have limited value. The case
for promotion rests on the proof of the optimal order for the relaxation,
the extension to general Pauli laws and the all-block improvement over
published low-noise bounds. A paper must keep these distinctions explicit.

## References

- Prior attempts `2026-12-12-codex-new-r1-c.md`,
  `2026-12-12-claude-opus-5-5-gad-and-certificates.md` and
  `2026-12-14-codex-scheduled.md`. Related comparison methods in
  `../quantum-capacity-depolarizing/2026-12-12-codex-serial-r1.md`.
- [F] P. E. Frenkel, *Quantum* **7**, 1102 (2023),
  [published PDF, Theorem 6](https://real.mtak.hu/186629/1/q-2023-09-07-1102.pdf).
  Also checked [Hirche–Tomamichel, Theorem 2.2](https://arxiv.org/pdf/2306.12343).
- [J] M. Junge et al., *Ann. Henri Poincaré* **19** (2018),
  [arXiv:1509.07127v3](https://arxiv.org/pdf/1509.07127v3),
  Theorem 2.1 and Remark 2.2, (17)–(20).
- [L] F. Leditzky, D. Leung and G. Smith, *Phys. Rev. Lett.* **120**,
  160503 (2018), [accepted manuscript](https://link.aps.org/accepted/10.1103/PhysRevLett.120.160503),
  and [arXiv:1705.04335v3](https://arxiv.org/pdf/1705.04335v3),
  Theorem 17 and Corollary 18. The numbering belongs to v3.
- [K] F. Kianvash, M. Fanizza and V. Giovannetti, *Quantum* **6**, 647
  (2022), [arXiv:2008.02461v2](https://arxiv.org/pdf/2008.02461v2),
  §5.5, Fig. 3 and (54).
- [C] J. Chen et al., *Phys. Rev. A* **90**, 032318 (2014),
  [arXiv:1310.3530v2](https://arxiv.org/pdf/1310.3530v2), Theorem 1.
  [W] A. Winter, *Commun. Math. Phys.* **347** (2016),
  [arXiv:1507.07775v6](https://arxiv.org/pdf/1507.07775v6), Lemma 2.
- Preprints inspected for the threshold comparisons include
  [Lin v1, Table S1, last row](https://arxiv.org/html/2612.04887v1),
  [Mele et al. v2, supplement p. 39](https://arxiv.org/pdf/2607.27449v2)
  (numerics around $0.41$, interval proof at $0.3825$),
  [Ahmed et al. v3, Theorem 6](https://arxiv.org/html/2609.39747v3)
  (depolarizing), [Agarwal et al. v2, independent X–Z result](https://arxiv.org/html/2605.09138v2)
  ($0.118371$) and [Huang et al., Epi v1, Appendix A.11](https://arxiv.org/pdf/2610.24944v1)
  ($0.1198803$). These reported points are separate from the proof of
  Claims 1–3.
