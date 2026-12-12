---
problem: quantum-rate-distortion-single-letter
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

For $p=1/2$ and every $0<D\le 2^{-20}$ I obtain a strict two-copy gain by damping only one qubit. The key is a quadratic bound on how much the entropy of **any** purification can fall near perfect fidelity with a fixed maximally mixed reference. This disproves the proposed equality and leaves other single-letter formulas open.

## Approach

Write $E_k(D)=E_p^{(k)}((I/2)^{\otimes k},D)$ in bits. Concentrating distortion on one site doubles the leading entropy saving per site if the one-copy saving is quadratic. To prove the requisite converse, project a purification onto the maximally entangled target and control the singular vectors whose squared singular values exceed the uniform weight.

## Claims

1. **[proved]** $E_1(D)=1-2D^2/\ln 2+o(D^2)$ as $D\downarrow0$.
2. **[proved]** For $0<D\le 2^{-20}$, $R_Q(I/2,D)\le E_2(D)/2<E_1(D)$.
3. **[proved]** For every finite $K$, $R_Q(I/2,D)<\min_{1\le k\le K} E_k(D)/k$ for all sufficiently small positive $D$ (depending on $K$).

## Details

**1. Uniform lower bound.** Let $\omega_{RB}$ have $R,B$ of dimension $d\ge2$, $\omega_R=I/d$ and overlap at least $1-\epsilon$ with $|\Phi_d\rangle=\sum_i|ii\rangle/\sqrt d$. Assume $d\epsilon\le 1/64$. For any purification on $RX:BY$, write its coefficient matrix with rows $RX$ and columns $BY$ as
$$
M=M_0+Z,\qquad M_0=I_d\otimes C/\sqrt d,\qquad
\|Z\|_F^2\le\epsilon,\qquad \|C\|_F^2\le1.
$$
Here $C$ is the coefficient matrix of the unnormalized vector obtained by contracting with $\langle\Phi_d|$ on $RB$. The bounds follow by orthogonal projection. Use ancillary bases making $C$ rectangular diagonal with singular values $c_1\ge c_2\ge\cdots$, padding zeros as needed.

Let $s_i,u_i,v_i$ be singular data of $M$, with $Mv_i=s_i u_i$, and $\lambda_i=s_i^2$. We bound the total excess
$$
\sum_i(\lambda_i-1/d)_+\le t,\qquad
t=\frac{\epsilon}{(1-q)^2},\qquad q=\sqrt{2\sqrt{d\epsilon}}\le 1/2.
$$
If there is any excess, $1/\sqrt d<\|M\|_{\rm op}\le c_1/\sqrt d+\sqrt\epsilon$, so $c_2^2\le1-c_1^2\le q^2$. Let $P,Q$ project off the first ancillary coordinate on the row and column sides, respectively. Then $PM_0=PM_0Q$ has norm at most $q/\sqrt d$. For $s_i>1/\sqrt d$, putting $a_i=s_i\|Pu_i\|$, $b_i=s_i\|Qv_i\|$, the singular equations for $M,M^\dagger$ give
$$
a_i\le q b_i+\|Zv_i\|,\qquad b_i\le q a_i+\|Z^\dagger u_i\|.
$$
Taking Euclidean norms over just these indices gives $\|a\|_2\le q\|b\|_2+\sqrt\epsilon$ and the reverse with $a,b$ exchanged, by orthonormality. Hence $\sum a_i^2\le t$.

The compression of $MM^\dagger$ to the first $X$ coordinate is at most $I/d$, since the sum of all diagonal $X$ blocks is $\omega_R$. Compressing $\lambda_i u_i u_i^\dagger\le MM^\dagger$ gives $\lambda_i\|(I-P)u_i\|^2\le1/d$. Thus $\lambda_i-1/d\le a_i^2$, proving the excess bound.

Since $t\le4\epsilon<1/d$, the vector
$$
(1/d+t,\ \underbrace{1/d,\ldots,1/d}_{d-2},\ 1/d-t,\ 0,\ldots)
$$
majorizes $\lambda$ by the partial sum bounds $j/d+t$ for $j<d$ and total mass one thereafter. Entropy is Schur concave, so its value on this vector lower-bounds $E_p(\omega)$.

For $d=2$, $\epsilon=D$, this yields $E_1(D)\ge h_2(1/2+t)$, with $t=D(1+o(1))$. For the matching upper bound take the amplitude damping channel with Kraus operators
$$
K_0=\operatorname{diag}(1,1-x),\qquad K_1=\sqrt{2x-x^2}\,|0\rangle\langle1|,\qquad 0\le x\le1.
$$
Their adjoint products sum to $I$. The Bell overlap is $\sum_j|\operatorname{Tr} K_j|^2/4=(1-x/2)^2$ and the output on $I/2$ has larger eigenvalue $1/2+x-x^2/2$. Put all purifying systems on the reference side to upper-bound $E_p$ by the output entropy. Taking $x=D$ costs at most $D$. The expansion $h_2(1/2+z)=1-2z^2/\ln 2+O(z^4)$ now gives Claim 1.

**2. Explicit separation.** Use the identity on one copy and the above channel with $x=2D$ on the other. Average distortion is $(2D-D^2)/2\le D$, and $E_2(D)\le 1+h_2(1/2+b)$ with $b=2D(1-D)$. For $D\le2^{-20}$ we have $q\le1/16$, $t\le(16/15)^2D\le6D/5\le1/8$, and $b\ge9D/5$. For $g(z)=1-h_2(1/2+z)$, integrating $g''(z)=4/((1-4z^2)\ln 2)$ twice from zero gives
$$
\frac{2z^2}{\ln 2}\le g(z)\le\frac{2z^2}{(1-4z^2)\ln 2}\qquad(0\le z<1/2).
$$
Thus $g(b)>2g(t)$ for positive $D$ since $(9/5)^2>2(6/5)^2(16/15)$. It follows that $E_2(D)<2E_1(D)$. Repeating a feasible two-copy channel with product purifications gives $R_Q\le E_2(D)/2$ by the regularized formula.

**3. Fixed block lengths.** The local Bell projectors $\Pi_i$ commute, so $I-\prod_i\Pi_i\le\sum_i(I-\Pi_i)$. The global overlap with $\Phi_{2^k}$ is therefore at least $1-kD$ for every feasible channel, even with correlated errors. Apply the bound in part 1 with $d=2^k,\epsilon=kD$. For fixed $k$ the entropy of the displayed majorizing vector is $k-O_k(D^2)$ by Taylor expansion at $t=0$ (the two linear terms cancel). In contrast, replacing $\lfloor 4nD/3\rfloor$ predetermined qubits by a fixed pure state and transmitting the rest costs distortion $3/4$ per replacement, giving $R_Q\le1-4D/3$ for $0<D<1/2$ in the limit. Taking the worst quadratic constant over finitely many $k$ proves Claim 3.

## Verification

First attempt, with no prior filenames. Checked against `problems/quantum-rate-distortion-single-letter.md` and `proposed-problems/open_problems_v1.md` §179. The problem has `lean_status: pending` and no frozen Lean statement, so this is an unverified mathematical disproof only. I rechecked the compression inequality for arbitrary ancillary dimensions, the zero-excess case, the squared Bell overlap convention and the strict comparison using rational bounds. At $D=0$ the strict gap disappears. No numerical computation is needed.

I also checked the constant comparisons in part 2 with exact Python arithmetic ($q^4=8D$ for qubits). This checks only arithmetic.

```python
from fractions import Fraction as F
assert 8*F(1, 2**20) <= F(1, 16)**4
assert F(16, 15)**2 < F(6, 5)
assert F(9, 5)**2 > 2*F(6, 5)**2*F(16, 15)
```

## Dead ends

Nonadditivity for a fixed Werner state does not bound the minimum over all feasible one-copy outputs. Likewise, nonconvexity of $E_p$ in the state alone does not imply nonconvexity after minimization under a distortion constraint. The argument above supplies the missing uniform lower bound. Its witness uses unequal local distortions, so it leaves open whether convexifying the one-copy curve suffices, or whether another computable bounded-letter characterization exists.

## References

- Datta, Hsieh and Wilde, [published paper](https://www.markwilde.com/publications/06287590.pdf), Theorem 5, Eq. (24) and discussion after its proof. Used the regularized coding theorem.
- Wilde, Datta, Hsieh and Winter, [arXiv text](https://arxiv.org/pdf/1212.5316), Eqs. (6)–(9), Remark 5 and Eq. (22) with Fig. 2 discussion. Remark 5 already asserts finite-block nonconvexity. The isotropic example time-shares depolarizing channels using numerical purification costs. The distinction here is an explicit two-copy inequality against the optimized one-copy cost.
- Checked the abstracts of [Krohn-Grimberghe](https://arxiv.org/abs/2609.29539) and [Baghali Khanian and Negari](https://arxiv.org/abs/2610.03630) reporting rigorous Werner-state nonadditivity in 2026, beyond the problem file's numerical evidence. Neither result is needed here.
- Searched the repository for quantum rate distortion and entanglement of purification, and the web for unassisted qubit rate distortion with nonconvexity, time-sharing, amplitude damping, near-Bell purification bounds and 2026 nonadditivity. I found no explicit optimized two-copy comparison in the material checked. No priority claim.
