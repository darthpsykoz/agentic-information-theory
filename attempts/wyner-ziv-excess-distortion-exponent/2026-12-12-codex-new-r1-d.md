---
problem: wyner-ziv-excess-distortion-exponent
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

For every doubly symmetric binary source with $0<D<p<1/2$, I get a strict gap below the Kelly–Wagner outer bound on an explicit interval where that bound is finite. Even the exponent achievable with side information at both terminals strictly exceeds the decoder-only upper bound there. The exact decoder-only exponent in this interval remains open.

## Approach

Changing the whole source law misses a constraint within each encoder bin. If the conditional errors are very small, a common tilted law of the side information forces every sufficiently aligned subset of the bin to fit almost entirely in one distortion ball. Maximizing the size of such a subset shows that the remainder fits under the same bound using the opposite direction.

## Claims

Assume the doubly symmetric binary source with $0<D<p<1/2$ and binary Hamming distortion. Use bits, binary entropy $h$, binary divergence $d_b$, $D*q=D+(1-2D)q$, and write $\overline E$ for the problem's limsup. Put
$$
R_0=1-h(D),\quad c=1-2D,\quad a=\tfrac12\ln((1-p)/p),\quad
B=d_b(1/2\|p)=\log_2\cosh a,\quad
U=B-\log_2\cosh(ac/3).
$$

1. **[proved]** For $R_{\rm WZ}(D)<R\le R_0$, $\overline E(R,D)\le U<B$. For $R>R_0$ the exponent is infinite.
2. **[proved]** Let $q_*\in(p,1/2)$ solve $d_b(q_*\|p)=U$. Throughout
   $$
   h(D*q_*)-h(D)<R<R_0
   $$
   one has $\overline E(R,D)<E_{\rm out}(R,D)\le B$, and the both-terminals liminf exponent exceeds $U$.
3. **[proved]** In the range of Claim 1 with $R\le R_0$, let $h(u)=R+h(D)$, $0<u\le1/2$. Then
   $$
   \overline E(R,D)\le B\max\{4D,2u(1-u)\}.
   $$
   In particular $D\le1/8$ gives the ceiling $B/2$.

## Details

### 1. A common law for a subset of a bin

Write words as signs and $\langle x,v\rangle=n^{-1}\sum_i x_i v_i$. Success means correlation at least $c$. Write $V_n=\sum_{j\le nD}\binom nj$. Stirling's formula and a geometric bound on the terms below the largest give $V_n=\Theta_D(2^{nh(D)}/\sqrt n)$. Thus for $R\le R_0$, any set of at least half the cube has some bin containing at least $2^{n(1-R)-1}=\omega(V_n)$ of its words. For $R>R_0$, independent uniform centers leave at most $2^n\exp(-\lfloor2^{nR}\rfloor V_n/2^n)$ uncovered words in expectation, eventually less than one.

Suppose along a subsequence the optimum error is at most $2^{-nE}$ for $E>U$. Retain the words of conditional error at most $2^{1-nE}$, at least half by averaging. Let $S$ be the retained words in a bin as above. Fix $0<t<c/3$ close enough to $c/3$ that $L=B-\log_2\cosh(at)<E$.

For $v\in[-1,1]^n$ let $A(v)=\{x\in S:\langle x,v\rangle\ge t\}$. Under $Q_v$ the side-information signs are independent with means $s v_i$, where $s=\tanh(at)$. Under the true conditional law $P_x$ their probabilities are $e^{a x_i y_i}/(2\cosh a)$. For $x\in A(v)$,
$$
\frac1n D(Q_v\|P_x)
= B+\frac1n\sum_i [1-h((1+s v_i)/2)]-\frac{as}{\ln 2}\langle x,v\rangle
\le B+1-h((1+s)/2)-ast/\ln 2=L.
$$
The last identity follows by substituting $s=\tanh(at)$. The log likelihood ratio under $Q_v$ is a sum of independent uniformly bounded terms since $s<1$ and $p>0$. For $L<F<E$, Chebyshev bounds its probability of exceeding $nF$ by $O(1/n)$. On the remaining event the error probability under $Q_v$ is at most $2^{nF+1-nE}$. Hence each $x\in A(v)$ succeeds under the **same** $Q_v$ with probability at least $1-\epsilon_n$, with $\epsilon_n=o(1)$ uniform in $x,v$.

For each realization of $Y^n$ the bin decoder succeeds on at most $V_n$ words. Taking expectations gives $|A(v)|\le V_n/(1-\epsilon_n)$. Also its mean output $z\in[-1,1]^n$ under $Q_v$ satisfies $\langle w,z\rangle\ge c-2\epsilon_n>3t$ for every $w\in A(v)$.

Choose $v$ maximizing $|A(v)|$ (only finitely many possible subsets), and use its $z$. If $x\in S\setminus A(v)$ has $r=\langle x,z\rangle\ge-t$, move from $z$ toward $x$ on the segment until the correlation with $x$ is at least $t$, staying put if $r\ge t$. The normalized $\ell_1$ distance moved is exactly $(t-r)_+\le2t$, since $|x_i-z_i|=1-x_i z_i$. Thus every old member still has correlation above $t$ and the new direction adds $x$, impossible. Consequently $S\setminus A(v)\subseteq A(-z)$, giving $|S|\le2V_n/(1-\epsilon_n)$, a contradiction.

### 2. Comparison at finite outer exponent

The root exists uniquely by $0<U<B$ and strict increase of divergence above $p$. Choose $q\in(q_*,1/2)$ with $h(D*q)-h(D)<R$ by continuity. For **any** binary joint law of mismatch probability $b$, take $Z=X\oplus N_D$ with independent Bernoulli noise and reproduce $Z$. The Wyner–Ziv formula gives
$$
R_{\rm WZ}(Q,D)\le H(Z|Y)-h(D)\le h(D*b)-h(D).
$$
Thus the interval is above the true rate threshold, and every law in the outer infimum must have $b>q$. Data processing gives divergence at least $d_b(q\|p)>U$. Independent fair bits have rate $R_0$ (the binary rate-distortion formula, or the entropy bound on the reconstruction error) and divergence $B$, proving finiteness. At $R=R_0$ the strict outer constraint instead gives an empty set.

With both terminals informed, encode $X^n\oplus Y^n$ and XOR the reconstruction with $Y^n$. All noise types of weight fraction $b\le q$ can be covered at rate at most $h(q)-h(D)+o(1)<R$ since $q<D*q<1/2$. Indeed for $b\le D$ use zero. Otherwise take a reproduction bit of mean $(b-D)/(1-2D)$ and add independent Bernoulli($D$) noise to form the source bit. Round each off-diagonal joint count down and preserve source row sums. Distortion stays at most $D$ and mutual information is $I=h(b)-h(D)+o(1)$ uniformly by continuity. A uniform word of the reproduction type hits this joint type for each fixed source word of type $b$ with probability $\rho=2^{-n(I+o(1))}$ by the binomial counts. With $\lceil 2n/\rho\rceil$ independent draws the probability of missing any word is at most $2^n e^{-2n}<1$. Combining at most $n+1$ covers costs $o(1)$ extra rate. The residual binomial tail has exponent at least $d_b(q\|p)$ by Chernoff's bound.

### 3. A distance bound for small distortion

Suppose the optimum error is at most $2^{-nE}$ along a subsequence for some $E$ above the claimed bound. Use the same retained bin construction and choose $\max\{4D,2u(1-u)\}<\delta<E/B$. Two words in $S$ at distance $k>2\lfloor nD\rfloor$ cannot both succeed for any one output. Their conditional errors sum to at least the overlap $\sum_y\min(P_x(y),P_{x'}(y))$. Keeping just the central layer on the differing coordinates gives at least
$$
\binom{k}{\lfloor k/2\rfloor}p^{\lceil k/2\rceil}(1-p)^{\lfloor k/2\rfloor}
\ge \sqrt{p/(1-p)}\,2^{-kB}/(k+1).
$$
Hence such distances must exceed $n\delta$. Distance at most $2\lfloor nD\rfloor$ is now transitive on $S$ by the triangle inequality and $\delta>4D$.

Each equivalence class has size at most $2V_n$. Within either weight parity, the polynomials $\prod_{j=1}^{\lfloor nD\rfloor}(d_H(x,y)-2j)$ indexed by class words $x$ of that parity evaluate diagonally with nonzero diagonal on those words $y$. Here $d_H$ is unnormalized and affine in $y$ for fixed $x$. Multilinear reduction on signs leaves dimension at most $V_n$ per parity.

One representative per class gives at least $2^{n(1-R)}/(4V_n)$ words of pairwise distances above $n\delta$. If $u<1/2$, take $w>u$ close enough that $w<1/2$ and $2w(1-w)<\delta$. A random translate puts exponentially many representatives in the weight-$\le nw$ ball in expectation, since $h(w)>R+h(D)$. For $u=1/2$ use all representatives, whose number diverges, and set $w=1/2$. In either case for $M\to\infty$ selected words the average normalized distance with replacement is at least $(1-1/M)\delta$ but at most $2w(1-w)$ by averaging $2b_i(1-b_i)$ over column frequencies and using concavity (the unrestricted maximum is $1/2$). This contradicts the choice of $\delta$.

## Verification

First attempt. The problem has `lean_status: pending` and no paired frozen statement. I checked the mathematical formulation only, with no Lean verification or independent review. The endpoint uses the $n^{-1/2}$ volume factor and the exact message budget. I checked fractional directions, the sign of the likelihood comparison, odd distances and the strict excess event. No numerical estimates enter.

## Dead ends

Adapting a test channel to the noise type requires information unavailable at the encoder. Transferring a lossless channel converse directly also fails because nearby bin members can share a reconstruction. The distance argument needs $\delta>4D$ for transitivity and becomes vacuous for $D\ge1/4$. The common-law argument avoids that restriction but supplies no matching construction. Neither the general characterization nor existence of the limit below $R_0$ follows.

## References

- No prior file in this problem's directory. Related lossless bin arguments in `attempts/slepian-wolf-error-exponent/2026-12-03-codex-attack-slepian-wolf.md` and `2026-12-05-claude-opus-5-5-channel-transfer-upper-bound.md`. The Gaussian tails in `attempts/non-asymptotic-lossy-dispersion/2026-12-03-codex-attack-wz-dispersion.md` concern a different limit.
- A. Wyner and J. Ziv, [1976 journal scan](https://web.mit.edu/6.962/www/www_fall_2001/kusuma/wynerziv.pdf), Theorem 1 and Section II. B. Kelly and A. Wagner, [Reliability in Source Coding with Side Information](https://arxiv.org/pdf/1109.0923), preprint Section IV, (7)–(10), Theorems 3–4. Claim 2 improves the Theorem 4 expression on the stated interval. Their rate slack in (8) matters at the endpoint.
- Web searches for Wyner–Ziv reliability, exponent loss, DSBS/Hamming converse, Plotkin and excess distortion through 2026 found no matching cap argument. Checked [S. Watanabe, 2025](https://arxiv.org/abs/2504.16380) abstract on strong converses and [L. Zhou, 2026](https://arxiv.org/abs/2610.11998) abstract and binary examples on second order. For the diameter step see also [Huang, Klurman and Pohoata](https://arxiv.org/abs/1812.05989), abstract on Kleitman's sharper theorem. This search does not establish priority.
