---
problem: bb84-channel-quantum-capacity
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I get $q^*_{\mathrm{1\text{-}way}}>(1-\sqrt{200/359})/2>0.12680$, using Lin's interval-certified bosonic input [L]. A finite-block estimate gives an explicit, very small positive rate. The exact threshold and capacity remain open.

## Approach

I tried to reach the no-cloning boundary by encoding oscillator levels as Dicke states around the $Y$ axis. The two-Pauli transfer cited below predicts **unit** oscillator gain here. The resulting additive-noise channel reaches its own antidegradable point exactly at the BB84 boundary. To quantify the transfer, I factor the qubit noise into downward and upward transitions and average the spin sectors before estimating the error.

## Claims

1. **[proved]** Put $b=(1-2q)^2\ge1/2$, $v=(1-b)/(2b)$. For integers $D\ge1$, $n\ge64D^2$, encoding levels $0,\ldots,D-1$ as $n$-qubit Dicke states in the rotated basis and decoding as below simulates additive Gaussian noise of quadrature variance $v$ followed by cutoff-erasure at $D$. The trace distance error, including any reference, is at most $2048D^2/n$.
2. **[proved]** Using [L, Table S1], $Q(\mathcal B_q)>3\cdot10^{-32}$ qubits per use for $0<q\le q_L=(1-\sqrt{200/359})/2$, and $q^*_{\mathrm{1\text{-}way}}>q_L$. In particular the proposed single-qubit curvature ceiling fails on BB84 itself.

## Details

**Claim 1.** Rotate $Y$ to the polar axis. The Bloch multipliers are $(\sqrt b,\sqrt b,b)$. Set
$$d=(1-b)/2,\quad a=1-d,\quad t=d/a.$$
Apply amplitude damping with decay probability $t$, then the basis-reversed amplitude damping with excitation probability $d$. This fixes $I/2$ since $at=d$, and $a(1-t)=b$ gives the stated multipliers. By [L, (S13)] the target before cutoff is pure loss of transmissivity $1-t$ followed by quantum-limited amplification of gain $1/(1-t)=1+v$.

*Downward step.* For the normalized uniform weight-$s$ vector, given a set of $h$ decays, the remaining vector is uniform of weight $s-h$ off that set. Its projection on the symmetric space has amplitude
$$c_{sh}=\sqrt{\binom{n-h}{s-h}/\binom n{s-h}}.$$
Thus the symmetric block is bosonic loss with each Kraus amplitude $\sqrt{\binom sh t^h(1-t)^{s-h}}$ multiplied by $c_{sh}$. Indeed all $\binom nh$ choices give the same projected Kraus operator and their total probability on level $s$ is binomial. By a union bound $1-c_{sh}^2\le h(s-h)/n\le D^2/n$. The stacked Kraus operators with and without this factor differ in operator norm by at most $D^2/n$ since distinct input columns have disjoint support in (remaining level, decay count). Hence the symmetric block differs in trace norm by at most $2D^2/n$ on any referenced state, by expanding the difference of the two dilations. Permutation invariance kills cross terms with the nonsymmetric space, whose trace is at most $D^2/n$. We may therefore analyze the upward step on ideal loss re-embedded symmetrically at cost at most $3D^2/n$ in trace norm.

*Upward step.* Measure the Schur sector $(n-k,k)$, discard multiplicity, and read the Dicke index in the spin space of length $N=n-2k$ as a Fock level. Erase to a common orthogonal flag if this level is $\ge D$ or $|x|>1/(32D)$, where $x=k/n-d$. Forget $k$.

Here is the exact retained map. Average over an auxiliary $k\sim\mathrm{Bin}(n,d)$, assigning zero retained amplitude outside the good range $|x|\le1/(32D)$. This is a sum representation, not the physical sector law. Stack the retained ideal amplifier Kraus operators into $V$, with column $s$ having entries at (output $s+l$, environment $l$)
$$V_{sl}=\sqrt{\binom{s+l}l(1-t)^{s+1}t^l},\qquad s+l<D.$$
For good $k$ multiply each entry by
$$
F_{sl}(x)=\left[
 \frac a b\frac{b-2x+1/n}{a-x+1/n}
 \prod_{i=0}^{s-1}\frac{b-2x-(l+i)/n}{b(1-i/n)}
\right]^{1/2}.
$$
Write $W_k$ for this stack, zero on bad sectors. The retained output is $\mathbb E\,\operatorname{Tr}_l W_k\rho W_k^\dagger$.

To verify, apply excitation to $(|0\rangle+u|1\rangle)(\langle0|+w\langle1|)$, giving
$$M=\begin{pmatrix}a&\sqrt a\,w\\\sqrt a\,u&d+uw\end{pmatrix}
=\begin{pmatrix}1&0\\u/\sqrt a&1\end{pmatrix}
\operatorname{diag}(a,d)
\begin{pmatrix}1&w/\sqrt a\\0&1\end{pmatrix}.$$
By Schur–Weyl duality [A, Sec. I], $M^{\otimes n}$ contributes $(\binom nk-\binom n{k-1})(ad)^k\operatorname{Sym}^N M$ after tracing multiplicity. Extract $u^s w^{s'}$ and divide by $\sqrt{\binom ns\binom n{s'}}$ to obtain the action on a Dicke matrix unit. The left triangular factor raises $l$ to $l+s$ with coefficient $\sqrt{\binom{l+s}s\binom{N-l}s}\,a^{-s/2}$ on $u^s$, by counting subsets. The right factor gives the corresponding bra. The middle factor including sector weight is
$$\Pr(k)\frac{N+1}{n-k+1}t^l.$$
Combining gives exactly $\Pr(k)V_{sl}F_{sl}V_{s'l}F_{s'l}$, since $1-t=b/a$. Good sectors have $N\ge D$.

*Cancellation in the average.* Write $F=F_{sl}$ on the good interval, zero outside. There
$$|\log F(0)|\le7D^2/n,\quad |(\log F)'|\le6D,\quad |(\log F)''|\le27D.$$
Indeed at zero use $|\ln(1+y)|\le2|y|$ for $|y|\le1/2$ on the normalized factors. For derivatives the $s+1$ numerator factors depending on $x$ are at least $2/5$ with slope $-2$, and the denominator is at least $7/10$ with slope $-1$. Thus $F\le2$, $|F'|\le12D$, $|F''|\le126D^2$ on the interval. With $\mathbb E x=0$, $\mathbb E x^2\le1/(4n)$, the bad probability is at most $256D^2/n$ and $\mathbb E[|x|\,;\,\mathrm{bad}]\le8D/n$. Taylor expansion gives
$$|\mathbb EF-1|\le(14+16+256+96)D^2/n,\qquad
\mathbb E|F-1|^2\le400D^2/n.$$
For the second estimate use $(14D^2/n+12D|x|)^2$ on good sectors and $1$ elsewhere.

Put $U_k=W_k-V$. Disjoint columns and $\|V\|\le1$ give $\|\mathbb EU_k\|\le382D^2/n$ and $\|\mathbb EU_k^\dagger U_k\|\le400D^2/n$. Expanding around $V$, the two cross terms and the positive quadratic term therefore cost at most $1164D^2/n$ in retained trace norm, also with a reference. The flag difference is minus the output partial trace of the retained difference, so the full **half** trace norm is bounded by the same quantity. Adding the downward error proves Claim 1.

**Claim 2.** At $q_L$, $b=200/359$ gives $v=159/400$. Use the finite rank-two state of [L, (S10), Table S1 last row], with $(m,\alpha,r,p)=(3,10.322,-1.326,0.466)$, 660 stored levels and $D=840$. Its flagged coherent information exceeds $1.06\cdot10^{-10}$ bits. Take $n=10^{21}$. Claim 1 gives distance $\epsilon<1.5\cdot10^{-12}$. Winter's Lemma 2 on the reference qubit bounds the change in $-S(R|B)$ by
$$2\epsilon+(1+\epsilon)h_2(\epsilon/(1+\epsilon))<6.6\cdot10^{-11},$$
using $h_2(z)\le z\log_2(e/z)$. Removing the decoder only increases coherent information. Repeat this block and divide by $n$. Strict positivity persists to the right by continuity at fixed $n$, and smaller $q$ can simulate larger $q$ by extra independent flips since $1-2q$ multiplies under composition.

At $q=1/8<q_L$ the curvature formula of `hypotheses/coherent-information-rank2-curvature-criterion.md` gives $\kappa_X=\kappa_Z=9/16-(7/24)\ln7$ and $\kappa_Y=81/256-7/32-(49/768)\ln7$. Both are negative since $\ln7>27/14$ by the first six terms of $2\operatorname{arctanh}(3/4)$. This checks the BB84 prediction of that already refuted general hypothesis.

## Verification

First attempt. The problem is open with `lean_status: pending`. No frozen Lean statement exists, so the scope is the written unassisted question only. At $s=l=0$ the product is empty and $V_{00}^2 F_{00}^2=(N+1)/(n-k+1)$ as required. The flag estimate preserves correlations with the reference. The proof relies on Lin's reported interval enclosure for the stored amplitudes. I did not rerun it. No independent review.

Exact scalar checks in Python 3, using $e<3$ and monotonicity of the continuity bound.

```python
from fractions import Fraction as R
n, D, eps = 10**21, 840, R(15, 10**13)
assert (1-2*R(12680, 100000))**2 > R(200, 359)
assert R(2048*D**2, n) < eps and 3*(1+eps)/eps < 2**41
assert 43*eps < R(66, 10**12)
assert (R(106, 10**12)-43*eps)/n > R(3, 10**32)
assert 2*sum(R(3, 4)**j/j for j in range(1, 12, 2)) > R(27, 14)
```

## Dead ends

The Bell-diagonal symmetric-extension test [C] reduces to $b\le1/2$ since $\sum w_i^2-4\sqrt{\prod w_i}=b$ for the four Pauli probabilities. This gives the familiar zero region by antidegradability. To match it via Claim 1, it would suffice to find positive finite-cutoff witnesses for every $v<1/2$. Lin's certificate stops at $159/400$, and the single-mode Gaussian optimum is already zero for $v\ge1/e$ [L, S2]. A bosonic converse would only restrict this encoding route. The simulation uses many qubits per mode and gives no capacity equality.

## References

- No prior files for this problem. Related work in `attempts/quantum-capacity-two-pauli/2026-12-01-codex-oscillator-transfer.md`, Claim 1 (qualitative transfer), and `attempts/generalized-amplitude-damping-quantum-capacity/2026-12-12-codex-new-r1-h.md`, Claim 1 (half-temperature bound at damping $2/5$).
- [L] Mao Lin, [arXiv:2612.04887v1](https://arxiv.org/html/2612.04887v1), Eqs. (3), (S10)–(S20), Table S1 and Gaussian threshold discussion. [A] Ahmed et al., [arXiv:2609.39747v3](https://arxiv.org/html/2609.39747v3), Schur decomposition and Theorem 6 for depolarizing noise. Also checked [Guță–Kahn, Theorem 1.1](https://arxiv.org/pdf/quant-ph/0512075), [Winter, Lemma 2](https://arxiv.org/pdf/1507.07775) and [C] [Chen et al., Theorem 1](https://arxiv.org/pdf/1310.3530).
- Searched “BB84 channel” and “independent X-Z” with “quantum capacity threshold”, “Gaussian”, “0.1268”, “squeezed cat” and “0.6304”. Checked [Bhalerao–Leditzky §5.1.2](https://arxiv.org/pdf/2508.09978), [Agarwal et al. §4.2](https://arxiv.org/pdf/2603.04357), [their symmetry preprint §4.2](https://arxiv.org/html/2605.09138v2) ($0.118371$ at 30 qubits) and [Épi, Appendix A.11](https://arxiv.org/pdf/2610.24944) ($0.1198803$ at 40). Claim 2 improves those reported noise points at a much larger block length. I did not find the finite BB84 estimate there. No priority claim.
