---
problem: bb84-channel-quantum-capacity
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For independent bit and phase flips of probability $q$, I bound the possible gain in unassisted quantum capacity over hashing by $2\log_2(1+\exp(-(1-2\sqrt{q(1-q)})^2/(8q)))$ bits per use. This determines the low-noise expansion to every algebraic order. I also prove exact optimality of the maximally mixed input through block lengths of order $q^{-3/2}$. The positivity threshold and exact regularized value at fixed positive low noise remain open.

## Approach

I tried to prove equality with hashing by replacing one receiver output at a time with the corresponding environment output. The desired inequality fails for general quantum side information, even on two qubits. But the gain in each replacement is exponentially small. The key is to measure how much a local Pauli conjugation moves the joint state. A recovery theorem bounds the environment’s loss from below by a quadratic function of this distance. For each flip, the receiver loses at most the entropy of a rare event whose probability is $q$ times the squared distance.

A strengthened version forces any input matching or beating hashing to have almost uniform receiver output in relative entropy. An independent comparison in the Pauli basis then excludes even a tiny improvement for a growing range of block lengths.

## Claims

Use nats in the proof, write $h$ for binary entropy in nats, and put
$$
c=2\sqrt{q(1-q)},\quad A=\frac{(1-c)^2}{8q},\quad
r=\frac{c}{(1-2q)^2},\quad
M=\frac{n(1+q)}{q^2}\exp\left(-\frac{A}{1+q}\right).
$$

1. **[proved]** For $0<q<1/2$ and every block length $n$, the maximum coherent information per use lies in $[\ln 2-2h(q),\ln 2-2h(q)+2\ln(1+e^{-A})]$. The same bounds hold in the regularized limit. In particular the limsup of $q$ times the natural log of the capacity gain is at most $-1/8$, with $\ln 0=-\infty$. The exponentially small upper bound extends with different constants to arbitrary low-noise qubit Pauli channels.
2. **[proved]** The maximally mixed input is the unique maximizer at length $n$ if
   $$2\sqrt r+\frac{\sqrt{M(1+r)^n}}{\ln 2}<1.$$
   For any fixed $0<K<1/16$, this holds simultaneously for $1\le n\le Kq^{-3/2}$ for all sufficiently small $q$. At $q=1/1000$ it holds through $n=1400$ and at $q=1/10000$ through $n=59000$. The respective regularized gains are below $10^{-47}$ and $10^{-520}$ bits per use.
3. **[proved]** The single replacement can strictly favor the environment for every $0<q<1/2$, even with a separable qubit reference. Thus dropping the exponential remainder from that local inequality is impossible.
4. **[proved]** If an input matching or beating hashing is supported on a common eigenspace of $k$ independent commuting Pauli checks, each acting on at most $w$ sites, then
   $$\frac{k}{n}\le \frac{2(1+q)}{q^2}(1-2q)^{-4w}e^{-A/(1+q)}.$$
   In particular for $w\le K/q^2$ with fixed $K<1/64$, their possible density is exponentially small in $1/q$, uniformly in block length.

## Details

### Claim 1. Replacement with an arbitrary reference

Let $B$ denote the BB84 channel and $E$ its complement from the isometry $\sum_i\sqrt{p_i}P_i\otimes|i\rangle$. Label the Hermitian Paulis $I,X,Z,Y$ by $00,10,01,11$, with addition modulo two. The probability vector $p$ is the product of two Bernoulli laws. Write $\pi=I/2$, $\tau=E(\pi)=\operatorname{diag}p$. For a state $\rho$ of one input qubit and a finite reference $R$, let $\sigma=\pi\otimes\rho_R$. Restrict $R$ to the support of $\rho_R$. Channels act trivially on $R$ unless specified. Write
$$
D_0=D(\rho\Vert\sigma),\quad D_B=D(B\rho\Vert B\sigma),\quad D_E=D(E\rho\Vert E\sigma).
$$
The diagonal of the environment marginal is always $p$. Thus $D_0-D_B=S(B\rho)-S(\rho)$, and $D_E-D_B$ is the change in entropy deficit when switching from receiver to environment, with each deficit measured against its own output on $\pi$ and the same reference.

Use root fidelity $F=\|\sqrt\rho\sqrt\omega\|_1$ and purified distance $P=\sqrt{1-F^2}$. Put
$$
d=\max_{U=X,Z} P(\rho,U\rho U).
$$
We use the standard purification characterization of fidelity. In particular $P$ contracts under channels and satisfies the triangle inequality (choose purifications optimal relative to a common middle purification and use trace distance for pure states).

**Receiver loss.** Mixing a state $\omega$ and $U\omega U$ with weights $1-u,u$ for $0\le u\le1/2$ increases entropy by at most $h(uP(\omega,U\omega U)^2)$. Indeed the gain equals the Holevo information of the binary ensemble. Purify its members to overlap $F$ and use data processing. The smaller eigenvalue $x$ of the pure-state mixture satisfies $x(1-x)=u(1-u)P^2$, so $x\le u$ and $x\le uP^2$. Apply this twice. The second conjugation commutes as a channel with the first mixture, so its distance cannot increase. With $u=q$ and then separately with $u=1/2$ (the full twirl yields $\sigma$), this gives
$$
D_0-D_B\le 2h(qd^2),\qquad
D_B\le D_0\le 2h(d^2/2)\le h(qd^2)/q .
\tag{1}
$$
The last step uses concavity from zero.

**Environment loss.** Apply Junge, Renner, Sutter, Wilde and Winter [J, Thm. 2.1] to $\rho,\sigma$ and $E\otimes\mathrm{id}_R$. The loss $D_0-D_E$ dominates the average of $-2\ln F(\rho,T_t\rho)$ over a probability measure, where $T_t$ is the complement followed by rotated Petz recovery. Writing $t$ for the rotation parameter (half the integration variable in [J]), the reference powers cancel exactly. On the qubit,
$$
T_t(H)=\tfrac12 E^*\big(\tau^{-1/2+it}E(H)\tau^{-1/2-it}\big).
$$
Here $E(H)_{ij}=\sqrt{p_i p_j}\operatorname{Tr}(P_jP_i H)$ and $E^*(|i\rangle\langle j|)=\sqrt{p_i p_j}P_iP_j$. Hence
$$
T_t(P_k)=P_k\sum_i\sqrt{p_i p_{i+k}}\,(p_i/p_{i+k})^{it}
         =P_k z^{|k|},\qquad z=c\cos(t\ln((1-q)/q)),
\tag{2}
$$
where $|k|$ counts the two label bits. Indeed only $j=i+k$ contributes and the Pauli phases cancel. Each unchanged bit sums to one and each changed bit gives $z$. Thus $T_t$ itself consists of independent $X,Z$ flips with probability $(1-z)/2$.

For either $U=X,Z$, the flip mixture $L=(1-u)\mathrm{id}+u\,\mathrm{Ad}_U$ contracts the distance between $\omega$ and $U\omega U$ by a factor at most $|1-2u|$. To see this, take optimal purifications $a,b$ and form the two mixtures of their projectors with weights $(1-u,u)$ and $(u,1-u)$. On a two-dimensional space containing their span the squared fidelity is $\operatorname{Tr}(GH)+2\sqrt{\det G\det H}$ for the two density matrices $G,H$, by summing the two singular values. Substitution gives $1-(1-2u)^2(1-|\langle a,b\rangle|^2)$. Tracing out the purifying system can only increase fidelity. The other flip in (2) also contracts distance in the weak sense and commutes with conjugation by $U$.

Choose $U$ attaining $d$. The triangle inequality along $\rho,T_t\rho,UT_t(\rho)U,U\rho U$ yields $d\le 2P(\rho,T_t\rho)+cd$. Since $-2\ln F\ge 1-F^2$, the recovery theorem gives
$$
D_0-D_E\ge (1-c)^2d^2/4=2Aqd^2.
\tag{3}
$$

**Tensor powers.** For any $s\ge0$, put $x=qd^2$. Equations (1)–(3) give
$$
D_E-D_B+2qsD_B
\le 2(1+s)h(x)-2Ax
\le 2(1+s)\ln(1+e^{-A/(1+s)}).
\tag{4}
$$
The last maximum over $[0,1]$ occurs at $x=1/(1+e^{A/(1+s)})$.

For any $n$-qubit input $\eta$, write $\beta=B^{\otimes n}\eta$, $\epsilon=E^{\otimes n}\eta$, $L_B=D(\beta\Vert\pi^{\otimes n})$ and $L_E=D(\epsilon\Vert\tau^{\otimes n})$. Its block gain over hashing is $G=L_E-L_B$, since each environment marginal has diagonal $p$. Replace outputs in order. At step $i$, use the joint state of input $i$ and $R=E_{<i}B_{>i}$ obtained by applying the indicated channels on all other inputs. The differences $D_E-D_B$ sum to $G$ by the relative entropy chain rule against product targets. Indeed the term for $R$ alone cancels at each step. Moreover the $D_B$ terms sum to at least $L_B$, since discarding $E_{<i}$ decreases them to $\ln 2-S(B_i|B_{>i})$. Therefore
$$
G+2qs L_B\le 2n(1+s)\ln(1+e^{-A/(1+s)}).
\tag{5}
$$
Taking $s=0$ proves the capacity bound, with zero gain attained by the uniform input as a baseline. Taking $s=q$ shows that $G\ge0$ implies $L_B\le M$.

**General Pauli case.** Let the nonidentity mass be $p_* >0$, and let $m=2\sqrt{p_*}+p_*<1/3$, $b=2m/(1-m)$. The same proof gives a per-use gain over $\ln 2-H(p)$ at most
$$
\ln(1+3\exp(-(1-b)^2/(4p_*))).
$$
Indeed use $d$ maximized over all three nonidentity Paulis. In (2) the first sum still applies, omitting zero probabilities by restriction to support. Each nontrivial multiplier has modulus at most $m$ by separating the two terms involving the identity and applying Cauchy–Schwarz to the others. The three multipliers are real by pairing. The Pauli mixture weights are $(1\pm\lambda_X\pm\lambda_Z\pm\lambda_Y)/4$ with an even number of minus signs, by inversion of the conjugation signs. Pair these weights under translation by the maximizing Pauli. Within each pair the absolute difference is at most $m$ and the sum at least $(1-m)/2$. Thus the normalized binary mixtures contract that orbit distance by at most $b$. Combining pairs preserves the bound by joint concavity of root fidelity (retain a common pair flag and then discard it). This proves (3) with $c$ replaced by $b$ in its first expression.

For the receiver purify all four conjugates to have optimal overlaps with the identity branch purification. The mixture on their span has largest eigenvalue at least $1-p_*d^2$ by testing that vector. Hence its entropy is at most $h(p_*d^2)+p_*d^2\ln 3$ by distributing the remaining mass uniformly over three eigenvalues. Maximizing this expression minus $(1-b)^2d^2/4$ as in (4) and telescoping proves the assertion.

### Claim 2. A second comparison near uniform receiver output

Return to BB84. For a Pauli string $P_k$ let $w(k)$ count the ones in its $2n$ label bits, and write $\beta_k=\operatorname{Tr}(\beta P_k)$. I first show
$$
L_E\le\sum_{k\ne0}r^{w(k)}\beta_k^2 .
\tag{6}
$$
For any density matrix $V$ and strictly positive state $W$,
$$
D(V\Vert W)\le\operatorname{Tr}\left[\big(W^{-1/4}(V-W)W^{-1/4}\big)^2\right]
$$
where the trace is of the square. For completeness put $J=V-W$ and $W_t=W+tJ$. The second derivative of $D(W_t\Vert W)$ for $0\le t<1$ is
$$\int_0^\infty\operatorname{Tr}\big[J(W_t+uI)^{-1}J(W_t+uI)^{-1}\big]\,du$$
by differentiating the resolvent formula for the logarithm. Since $W_t\ge(1-t)W$, replacing $W_t$ by $(1-t)W$ increases this bound (the quadratic form uses the tensor product of the inverse with its transpose). Rescaling $u$ gives at most the second derivative at zero divided by $1-t$. Integrate with weight $1-t$ using the zero initial value and slope, and continuity at the endpoint. In an eigenbasis of $W$ the initial Hessian weights $|J_{ij}|^2$ by $\int_0^\infty du/((W_i+u)(W_j+u))\le 1/\sqrt{W_iW_j}$ by Cauchy–Schwarz, as required.

Apply this with $V=\epsilon$ and $W=\tau^{\otimes n}$. Each pair of different error labels $i,j$ contributes $\sqrt{p_i p_j}|\operatorname{Tr}(\eta P_{i+j})|^2$ using product probabilities. Summing at fixed $k=i+j$ gives the factor $c^{w(k)}$ by (2) at zero rotation. Since $\beta_k=(1-2q)^{w(k)}\operatorname{Tr}(\eta P_k)$, this proves (6).

Let $N=2^n$. Clip the eigenvalues of $\beta$ at $2/N$ to obtain $C$, and put $T=\beta-C\ge0$. The elementary function $f(x)=x\ln x-x+1$ satisfies
$$
(\min(x,2)-1)^2\le 4 f(x),\qquad
(x-2)_+\ln2\le f(x)
$$
by $f''\ge1/2$ up to two and $f'\ge\ln2$ thereafter. Using $L_B=\operatorname{Tr}f(N\beta)/N$, the nonconstant coefficients of $C$ satisfy
$$
\sum_{k\ne0}r^{w(k)} C_k^2
\le rN\operatorname{Tr}[(C-I/N)^2]\le4rL_B,\qquad
\operatorname{Tr}T\le L_B/\ln2,
$$
where $r<1$ under the claim's condition and Pauli orthogonality gives the first estimate.

For a density matrix $\omega$, draw a subset $S$ retaining each site independently with probability $r$. Since label weight dominates support size,
$$
\sum_k r^{w(k)}\omega_k^2
\le \mathbb E\sum_{\operatorname{supp}k\subseteq S}\omega_k^2
=\mathbb E\,2^{|S|}\operatorname{Tr}(\omega_S^2)
\le(1+r)^n .
$$
Apply this to the normalized tail if nonzero. The triangle inequality in (6) now gives
$$
\sqrt{L_E}\le 2\sqrt{rL_B}+(1+r)^{n/2}L_B/\ln2 .
$$
If $G\ge0$, (5) gives $L_B\le M$, so Claim 2 forces $L_B=0$. All nonconstant input coefficients then vanish since $q<1/2$. For $n\le Kq^{-3/2}$ the log of $M(1+r)^n$ is bounded above by $(-1/8+2K+o(1))/q$, proving the asymptotic window.

### Claim 3. Obstruction to local dominance

Take the uniform ensemble of the two $Y$ eigenstates on the qubit, each paired with the pure reference state $\sqrt{1-t}|0\rangle\pm\sqrt t|1\rangle$ with the matching sign, $0<t<1/2$. Set $a=(1-2q)^2$. The receiver states in the two $Y$ sectors have conditional reference matrices with diagonal $(1-t,t)$ and off-diagonal $\pm a\sqrt{t(1-t)}$. Thus
$$
D_B=h(t)-h\left((1-\sqrt{1-4t(1-t)(1-a^2)})/2\right).
$$
In reference blocks the environment output is the Gram product $VV^\dagger$ with $V$ formed by vertically stacking $\sqrt{1-t}\sqrt{\tau}$ and $\sqrt t\sqrt{\tau}U$, where $U_{ij}=\operatorname{Tr}(P_jP_iY)/2$ is a Hermitian phased permutation translating both label bits. This follows by expanding the input in reference blocks with diagonal factors $I/2$ and off-diagonal factor $Y/2$. The nonzero spectrum equals that of $V^\dagger V=(1-t)\tau+tU^\dagger\tau U$. Consequently
$$
D_E=h(t)+H(p)-H((1-t)p+t p_{\rm shift}).
$$
At fixed interior $q$ the final entropy is smooth at zero, so $D_E-D_B=(1-a^2)t\ln(1/t)+O_q(t)>0$ for small enough $t$.

### Claim 4. A restriction on stabilizer checks

Measure all $k$ checks on the receiver output. Independence here means linear independence of the binary Pauli labels. The uniform state gives uniform joint outcomes, since every nonempty product has zero trace. On $\beta$ each outcome bit has absolute bias (absolute mean in the sign convention) at least $(1-2q)^{2w}$ by the receiver multiplier formula and the input eigenvalue condition. Data processing and subadditivity of classical entropy bound $L_B$ below by the sum of the individual deficits from uniform. Each is at least half the squared bias by Pinsker's inequality in nats. Hence $k(1-2q)^{4w}/2\le L_B\le M$, proving the bound. Its log right side is at most $(-1/8+8K+o(1))/q$ in the stated regime. This concerns the coherent information of a constrained input. It does not preclude codes approaching hashing with a small rate loss.

## Verification

The inequalities are analytic. The finite examples use [an exact Python checker](code/scheduled_low_noise.py). Run from the repository root with Python 3.

```
python3 -B attempts/bb84-channel-quantum-capacity/code/scheduled_low_noise.py
```

It checks 60 combinations of Pauli labels, probabilities and rotation phases using rational arithmetic. These are consistency checks on the multiplier formulas. For both stated examples, it certifies the strict scalar inequalities using upward square roots and rational log enclosures from the odd series through degree 23 with a geometric tail. It verifies $3e^{-A}<10^{-k}$ for $k=47,520$, respectively, and bounds $\sqrt{M(1+r)^n}$ by $31/100,1/3$ at the two endpoints. The left side in Claim 2 increases with $n$. No diagonalization or input search is needed. The script does not verify the general proof. The catalog has `lean_status: pending` and no paired frozen statement. This attempt has no Lean certification or independent review.

## Dead ends

I first sought an exact capacity at small positive noise via $D_E\le D_B$ with arbitrary side information. Claim 3 rules this out. The reference there need not be attainable as the other channel outputs in a replacement chain, and the sum of all replacements might still be nonpositive. The tail term $(1+r)^{n/2}$ in Claim 2 prevents taking $n\to\infty$ at fixed noise. The resulting converse stays positive at the antidegradability boundary, so it also does not settle the positivity threshold. The earlier oscillator construction addresses that end of the problem.

## References

- Prior attempts `2026-12-12-codex-new-r1-c.md` and `2026-12-12-claude-opus-5-5-gad-and-certificates.md` give positive-rate constructions through $q=0.12680$ and $0.1275$, respectively. The present argument is independent of their oscillator transfer and numerical witnesses.
- [J] M. Junge, R. Renner, D. Sutter, M. M. Wilde and A. Winter, [Universal recovery maps and approximate sufficiency of quantum relative entropy](https://arxiv.org/pdf/1509.07127), Theorem 2.1, (17)–(19). For purified distance see M. Tomamichel, R. Colbeck and R. Renner, [Duality between smooth min- and max-entropies](https://arxiv.org/pdf/0907.5238), Sec. II.
- F. Leditzky, D. Leung and G. Smith, [Quantum and private capacities of low-noise channels](https://link.aps.org/accepted/10.1103/PhysRevLett.120.160503), PRL 120, 160503 (2018), XZ discussion and [extended version](https://arxiv.org/pdf/1705.04335), (25), Theorem 17 and Corollary 18. The latter gives a quantum upper correction of $-32q^2\log_2 q+O(q^2)$ bits. Claim 1 improves the order for quantum capacity and needs no assumption on the one-use maximizer. I make no private-capacity claim.
- F. Kianvash, M. Fanizza and V. Giovannetti, [Bounding the quantum capacity with flagged extensions](https://arxiv.org/pdf/2008.02461), Sec. 5, Fig. 3 and (54). The displayed BB84 optimization compares finite-noise upper bounds. I found no exponential low-noise estimate there.
- Novelty check on 2026-12-14. I searched for BB84 and Pauli quantum capacity with “low-noise”, “hashing”, “exponentially”, “second order”, “recoverability”, “additivity” and “flagged extensions”, and checked the prior attempts and the above primary sources. I did not locate this uniform exponential remainder or growing exact block range. This is a comparison with the bounds located, without a priority claim.
