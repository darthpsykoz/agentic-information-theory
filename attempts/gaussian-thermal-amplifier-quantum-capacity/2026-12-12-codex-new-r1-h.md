---
problem: gaussian-thermal-amplifier-quantum-capacity
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

A binary mixture of displaced squeezed vacua gives a one-use positivity bound for the thermal amplifier. At high gain it places the zero-capacity threshold within a factor two, while the Gaussian threshold is asymptotically smaller by a logarithmic factor. The problem file overlooks a known exact zero region.

## Approach

I tried to match the antidegradability converse by separating two pure signals until Bob learns their label faster than the full environment does. In the strong-squeezing limit both receivers admit exact descriptions by scalar Gaussian observations, with an extra pure-state signal for the environment. Its overlap determines how much the bath purification costs.

## Claims

1. **[proved]** Write $k=G-1$, $x=kN_B$ and $L(G)=(\sqrt{(G^2+k^2)/2}-k)/2$. Then $Q>0$ for $x<L(G)$, also at equality for $1<G<4/(4-\pi)$. In particular
   $$\tfrac14<L(G)\le kN_B^*(G)\le\tfrac12.$$
   The upper bound is known, with $Q=0$ throughout $x\ge1/2$.
2. **[proved]** For every $G\ge4$, already $x=1/4$ gives positive coherent information with a finite-energy rank-two input while the multimode Gaussian optimum is zero (using Mele et al., Eq. (S69)). As $G\to\infty$, $L(G)\to1/4$ whereas the Gaussian threshold in $x$ is asymptotic to $1/\ln k$.

## Details

**Claim 1, converse.** At $x=1/2$ the channel is a quantum-limited amplifier of gain $2G$ followed by half-transmissivity pure loss. In vacuum-variance-one units the covariance map is $V\mapsto GV+GI$, as required, with the correct first moments. The loss outputs are interchangeable up to phase, so the environment can reproduce Bob. This property forces zero capacity by data processing at every block length. Larger $x$ just adds output displacement noise. This is the reverse-order factorization of Sharma et al., Theorem 31, at the symmetric point. For example $Q(\mathcal A_{2,1/2})=0$ is already known.

**Claim 1, achievable rate.** Use $[q,p]=2i$, $b=2N_B+1$, $c=\sqrt{b^2-1}$. Let $X=\pm1$ equiprobably and send a pure Gaussian of mean $(a,0)$, $a=Xd/2$, covariance $\operatorname{diag}(t,1/t)$, with $d,t>0$. For the average input,
$$I_c=H(X|E)-H(X|B),$$
since the conditional joint outputs are pure. All entropies here are finite at finite parameters. Let $F(s,z)$ be the conditional entropy in bits of this bit given a classical observation $sX+Z$ ($Z$ standard normal) and a conditionally independent pure state with squared overlap $z$ between labels. I obtain
$$
\lim_{t\downarrow0} I_c=F(s_E,z)-F(s_B,1),\quad
s_E=\frac{d\sqrt k}{2\sqrt{Gb}},\quad s_B=\frac{d\sqrt G}{2\sqrt{kb}},\quad
z=\exp\left(-\frac{d^2kc^2}{4Gb}\right).
$$

For Bob, homodyne gives mean $\sqrt G a$ and variance $u=Gt+kb$. Conversely Bob's state can be prepared by using the same mean and variance $u-1/v$ for a classical displacement of a pure squeezed state of covariance $\operatorname{diag}(1/v,v)$, $v=G/t+kb$. Both classical observations give the same limiting conditional entropy by data processing and continuity.

Purify the bath $e$ by $R$ with position variances $b$, covariance $c$, and momentum block the inverse of the position block. There are no position-momentum correlations. Write position coordinates as
$$B=\sqrt G A+\sqrt k e,\qquad C=\sqrt k A+\sqrt G e,\qquad E=(C,R).$$
The joint wavefunction is the positive square root of the classical Gaussian position density, since the squeezer transforms positions linearly and momenta by the inverse transpose.

For a **lower** bound on $H(X|E)$, decompose each environment state by conditioning on Bob's position $B=y$. Give Eve also the label
$$w=y-(\sqrt G-\alpha)a,\qquad \alpha=\frac{u}{\sqrt G(t+b)}.$$
Forgetting this label recovers her actual state, even though the relabeling depends on $X$. Given $X$, $w$ has mean $\alpha a$ and variance $u$. The conditional pure state has position mean
$$
\binom{\sqrt k a}{0}+
\frac{w-\alpha a}{u}\binom{\sqrt{Gk}(t+b)}{\sqrt k c}.
$$
At fixed $w$ the first coordinate cancels in the difference between labels. The second differs by $-d\sqrt{k/G}\,c/(t+b)$. The conditional position precision has $RR$ entry $b$, since conditioning retains the corresponding precision submatrix and the squeezer leaves $R$ alone. Thus the squared overlap is
$$z_t=\exp[-d^2 k b c^2/(4G(t+b)^2)]$$
by integrating two Gaussian square roots. This gives the lower bound $F(d\alpha/(2\sqrt u),z_t)$ tending to $F(s_E,z)$.

For the matching **upper** bound, Eve measures $C$, of mean $\sqrt k a$ and variance $h=kt+Gb$, and subtracts $\sqrt G c C/h$ from $R$'s position. Gaussian conditioning gives the remaining state mean $(-\sqrt{Gk}\,ca/h,0)$ and covariance $\operatorname{diag}(b-Gc^2/h,b)$, independent of the observed value given $X$. The momentum variance is unchanged because the measured position is uncorrelated with that momentum. The covariance tends to $\operatorname{diag}(1/b,b)$, giving pure signals of squared overlap $z$. Indeed the excess position variance is just independent displacement noise tending to zero, giving trace-norm convergence by strong continuity of translations. After standardizing the classical observation, the posterior probabilities converge pointwise. Apply conditional entropy continuity for the finite bit (Winter, Lemma 2) at each observation and dominated convergence, using the bounded means and unit variance for a Gaussian envelope. This proves the limit without taking differences of divergent output entropies.

**Large separation.** Define $f(r)=h_2((1-\sqrt{1-r})/2)$ with binary entropy $h_2$. The posterior at observation $y$ has bias $\tanh(sy)$. Diagonalizing the two-state mixture and putting $v=sy$, $r=\operatorname{sech}^2v$, gives
$$
F(s,z)=\frac{e^{-s^2/2}}{s\sqrt{2\pi}}
\int_{\mathbb R} e^{-v^2/(2s^2)}\cosh v\,[f(r)-f((1-z)r)]\,dv.
$$
For Bob the integral tends to $\pi/\ln2$. Indeed $(\ln2)f(r)=\ln(2\cosh v)-v\tanh v$, and integration by parts twice reduces the integral in nats to $\int\operatorname{sech}v\,dv=\pi$ over the line. For Eve divide the integral by $z$ and let $d\to\infty$. The integrand tends to $\cosh v\,r f'(r)=v/(2\sinh v\ln2)$, integrating to $\pi^2/(4\ln2)$ by expanding $1/\sinh v$ on the positive half-line and summing odd inverse squares. Both limits are dominated by $\cosh v\, f(r)$ because $f$ is concave with $f(0)=0$ (its derivative is $\operatorname{artanh}\sqrt{1-r}/(2\sqrt{1-r}\ln2)$). Hence
$$
\frac{F(s_E,z)}{F(s_B,1)}
\sim\frac{\pi G}{4k}\exp\left(\frac{d^2[G^2+k^2-2(k+2x)^2]}{8Gkb}\right).
$$
The ratio exceeds one eventually in the claimed range. Fix such a finite $d$ first, then a small positive $t$. The two distinct states give rank two and finite energy. Since $G=k+1$, the radicand defining $L$ exceeds $(k+1/2)^2$ by $1/4$, proving the strict lower comparison.

**Claim 2.** Put $r=1/k$. At $x=1/4$ the difference $(\ln2)g(r/4)-\ln(1+r)$ vanishes at zero and is strictly concave on $(0,1/3]$ since its second derivative is $1/(1+r)^2-1/[r(4+r)]$. It is positive at $1/3$ by $13^{13}>16^{12}$. This proves the Gaussian comparison. The asymptotic follows by inserting $N_B=(1\pm\epsilon)/(k\ln k)$ for fixed $0<\epsilon<1$ into $(\ln2)g(N_B)\sim N_B\ln(1/N_B)$ and comparing with $\ln(1+1/k)$.

## Verification

No prior attempt directory existed. The problem is open with `lean_status: pending` and has no frozen Lean statement. I checked the mathematical formulation only. I cross-checked the environmental limit by the two opposite information inequalities above and checked the equality prefactor separately. No numerical optimization or formal verification is claimed.

I searched for thermal-amplifier positivity, high gain, binary displaced squeezed states, Chernoff bounds and coherent information. Mele et al. certify a Fock-comb point at $(1.1441,2.7)$ outside this sufficient region. The gain-uniform high-gain comparison here goes beyond their Gaussian ceiling and covers a different regime from that certificate. I found no matching bound in the sources checked and make no priority claim.

## Dead ends

The reverse factorization ceases to give symmetric loss below $x=1/2$. Dropping the purifying mode would falsely remove the overlap penalty. For $x>L(G)$ the displayed ratio tends to zero, so the ordered squeezing and separation limits fail there. This gives no converse for finite separations or other inputs. The exact threshold and the general nonzero capacity remain open.

## References

- No earlier filenames for this problem. Related local checks included `attempts/quantum-capacity-two-pauli/2026-12-01-codex-oscillator-transfer.md` (Gaussian composition) and `attempts/thermal-loss-two-way-capacity/2026-12-12-codex-new-r1-e.md` (assisted loss setting).
- Sharma, Wilde, Adhikari and Takeoka, [Theorem 31 and Eqs. (9.3)–(9.6)](https://arxiv.org/pdf/1708.07257v3). Fanizza, Kianvash and Giovannetti, [Eqs. (21)–(23)](https://arxiv.org/pdf/2103.09569v2). Kianvash, Fanizza and Giovannetti, [Sec. III and Fig. 2](https://arxiv.org/pdf/2306.16350).
- Mele, Catalano, Fanizza, Giovannetti and Lami, [v2, Corollary S5, Eq. (S69), supplement IV, Eq. (S168) and Fig. S4](https://arxiv.org/pdf/2607.27449v2). Lin, [abstract and supplement S2](https://arxiv.org/pdf/2612.04887) (additive noise). Also checked the [QIQCOP amplifier survey](https://qiqc-op.com/problem/op_9966229e2ac69eee/).
- Winter, [Lemma 2 on conditional entropy continuity](https://arxiv.org/pdf/1507.07775).
