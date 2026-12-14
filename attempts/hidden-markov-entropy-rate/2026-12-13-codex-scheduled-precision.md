---
problem: hidden-markov-entropy-rate
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The entropy rate of a stationary hidden Markov model with two hidden states, strictly positive rational transitions, and arbitrary finite rational emissions admits certified polynomial-time approximation in the requested number of bits. The proof gives an explicit error bound using only the hidden transition probabilities and alphabet size. It answers the polynomial-time part of related question (ii) and extends it to all such two-state models, including channels with zero emission probabilities. At $\alpha=p=0.1$, a rational computation certifies a decimal interval of width $1.1\times10^{-40}$. A closed form for that value remains open.

## Approach

At the benchmark pair, I first examined the real predictor maps for an elementary invariant law. Their images leave an open gap, which rules out an analytic invariant density on the predictor's enclosing interval. The complex continuation of the same maps compresses the entire unit disk into a smaller disk. Affinity of the probability of each observation word in the initial predictor then controls all powers of the complex transfer operator. Together these properties permit finite Taylor sections and stable rational rounding.

## Claims

1. **[proved]** For any fixed model as above and integer $k\ge1$, a rational interval of width at most $2^{-k}$ containing its entropy rate in bits can be computed in polynomial bit time. A dense implementation takes $O(k^3)$ exact arithmetic operations. Applying each Taylor section by two binomial convolutions gives $O(k^{1+\log_2 3})$ arithmetic operations. All constants in the error budget are explicit. The number of operations is also polynomial jointly in $k$, the input length, and $1/(1-r)$, with $r$ defined below.
2. **[proved]** Exact rational outward bounds for the benchmark in bits per symbol are
   $$
   0.76659629323174893499464920819633290213684
   \ \le\ \bar H(0.1,0.1)\ \le\
   0.76659629323174893499464920819633290213695.
   $$

## Details

**Filtering and finite history.** Write the two hidden states as $+1,-1$, with flip probabilities $u_+$ from $+1$ and $u_-$ from $-1$. Put $h=u_--u_+$, $a=1-u_+-u_-$, and $r=|h|+|a|<1$. Indeed $r=\max(|1-2u_+|,|1-2u_-|)$. For each output $y$, write the two emission probabilities as $c_y(1+b_y),c_y(1-b_y)$. Drop symbols with $c_y=0$ and let $d$ be the number of remaining symbols. Then $|b_y|\le1$, $\sum_y c_y=1$, and $\sum_y c_y b_y=0$. With predictor $z$ equal to the conditional mean of the current hidden sign, Bayes' rule and the next hidden transition give
$$
p_y(z)=c_y(1+b_yz),\qquad
\phi_y(z)=h+a\frac{z+b_y}{1+b_yz}.
$$
The stationary initial predictor is $z_*=h/(1-a)\in[-r,r]$. Define $L f(z)=\sum_y p_y(z)f(\phi_y(z))$ and $g(z)=-\sum_y p_y(z)\log p_y(z)$, with natural logarithms. Then $H(Y_{n+1}\mid Y_1^n)$ in nats is $L^n g(z_*)$.

In the coordinate $x=\operatorname{arctanh}z$, the observation with $|b_y|<1$ adds $\operatorname{arctanh} b_y$. The transition then applies $s\mapsto\operatorname{arctanh}(h+a\tanh s)$. When $|b_y|=1$ the combined update is constant. If $\nu=\tanh s$, let $B=|a|$. Concavity of $1-t^2$ at the convex combination of $\operatorname{sgn}(a)\nu$ and $h/(1-B)$ gives
$$
1-(h+a\nu)^2\ \ge\
B(1-\nu^2)+1-B-\frac{h^2}{1-B}
\ \ge\ B(1-\nu^2)+(1-r).
$$
Thus the transition derivative has absolute value at most $B/(B+1-r)=B/(1-|h|)\le r$. The derivative of $g$ on $[-r,r]$ has absolute value at most $J=d+1+(1-r)^{-1}$. This follows termwise from $|\log(1+b_yz)|\le(1-r)^{-1}$, $|b_y|\le1$, and $-\sum_y c_y\log c_y\le\log d\le d$. Since $\tanh$ is 1-Lipschitz, the same bound holds in the $x$ coordinate. Compare a filter starting at $z_*$ with any longer finite-history filter on the same last $n$ observations. The initial log-coordinate distance is at most $2\operatorname{arctanh}r$. Stationarity, conditioning, and the limit of decreasing conditional entropies give
$$
|L^n g(z_*)-\bar H_{\rm nat}|\le
\frac{2J}{1-r}\,r^n.
\tag{1}
$$

**Taylor sections.** Let $\mathbb D$ be the open unit disk and use supremum norm there. For $|b_y|<1$, the fractional map $(z+b_y)/(1+b_y z)$ is a disk automorphism, as follows by subtracting the squared moduli of numerator and denominator. For $|b_y|=1$ it is constant. Hence $\phi_y(\mathbb D)\subseteq\{|z|\le r\}$. The entropy function is bounded and holomorphic on $\mathbb D$, with $\|g\|_\infty\le K:=2d+2$. To see this, separate $\log c_y$ from $\log(1+b_yz)$ and use
$$
(1+w)\log(1+w)=w+\sum_{j\ge2}\frac{(-1)^j}{j(j-1)}w^j
$$
whose coefficients have absolute sum two. This also treats $|b_y|=1$.

For an observation word $w$, the product of branch probabilities appearing in $L^j$ is its likelihood $p_w(z)$. For real interior $z$ this is affine in the initial distribution, so on the whole disk it equals
$$
p_w(z)=\frac{1+z}{2}p_w(1)+\frac{1-z}{2}p_w(-1).
$$
The endpoint probabilities are defined by starting the hidden chain at the corresponding deterministic state. Each family over words of length $j$ sums to one. Therefore $\sum_{|w|=j}|p_w(z)|\le (|1+z|+|1-z|)/2\le2$, and $\|L^j\|\le2$ for every $j\ge0$.

Let $P_m$ keep coefficients through degree $m$, and put $S=L P_m$, $A=P_m L$. On bounded holomorphic functions, Cauchy's coefficient estimate and the image radius give
$$
\|S-L\|\le\delta:=\frac{2r^{m+1}}{1-r}.
$$
The telescoping identity $S^j=L^j+\sum_{i=0}^{j-1}L^{j-i-1}(S-L)S^i$ gives by induction $\|S^j\|\le 2(1+2\delta)^j$ and $\|S^j-L^j\|\le2((1+2\delta)^j-1)$. If $2n\delta\le 1/2$, then for $j\le n$, $\|S^j\|\le4$ and $\|S^j-L^j\|\le8j\delta$, using $e^t-1\le2t$ on $[0,1/2]$. The identity $A^n P_m g=P_m S^n g$ holds by induction. Evaluation at $|z_*|\le r$ costs at most another $4K r^{m+1}/(1-r)=2K\delta$ in discarding the final tail. Thus the finite-section error in estimating $L^n g(z_*)$ is at most
$$
(8n+2)K\delta.
\tag{2}
$$

Use the rational budget $\eta=2^{-(k+5)}/(K+1)$. Choose $n,m$ so that (1) and (2) are each at most $\eta$. The latter choice also ensures $2n\delta\le1/2$. These choices have $n,m=O(k)$ for a fixed model. More generally their sizes are polynomial in $k+\log d$ and $1/(1-r)$, using $r^j\le e^{-j(1-r)}$. If $r=0$, $n=1,m=0$ suffice.

**Bit arithmetic and faster application.** The only irrational coefficients of $P_m g$ are the terms involving $\log c_y$ in degrees zero and one. Compute logarithms by binary rescaling into $[1,2]$ and the series $2\sum_{i\ge0} v^{2i+1}/(2i+1)$, $v=(x-1)/(x+1)$. With $N$ terms on $[1,2]$ the omitted sum is at most $9^{-N}$. The rescaling increases this bound by at most $1+|e|$ when the scaling exponent is $e$. Taking enough terms to obtain error $2^{-q}$ for each $\log c_y$ and then flooring the coefficients to multiples of $2^{-q}$ gives initial error at most $2\cdot 2^{-q}$ in each coefficient. Compute each multiplication by $A$ exactly on the current dyadic vector, then floor again. A polynomial coefficient error of at most $2\cdot 2^{-q}$ has disk norm at most $2(m+1)2^{-q}$. For a polynomial $f$ of degree $\le m$,
$$
|(A^j f)(z_*)|=|(P_m S^j f)(z_*)|\le \frac{4}{1-r}\|f\|_\infty
\qquad(0\le j\le n).
$$
Consequently rounding and initial coefficient errors together cost at most $8(n+1)(m+1)2^{-q}/(1-r)$. Choose $q$ so that this is at most $\eta$. The total error in nats is at most $3\eta$. Let $\ell$ be a lower approximation to $\log 2$ from the same series, with upper bound $\ell+\eta$, and let $v$ be the rounded estimate in nats. The rational interval $[\max(0,v-3\eta)/(\ell+\eta),(v+3\eta)/\ell]$ contains the entropy rate in bits. Since $\ell\ge2/3$ and the true entropy in nats is at most $K$, its width is at most $9\eta+(9/4)(K+6\eta)\eta<2^{-k}$.

For the dense algorithm, a column for a branch $y$ consists of Taylor coefficients of $c_y(1+b_y z)\phi_y(z)^j$. Each next unweighted column is obtained by multiplying the previous one by $(h+a b_y+(a+h b_y)z)/(1+b_y z)$. Comparing coefficients after clearing $1+b_y z$ takes $O(m)$ operations per column. For rational $h=H/D,\ a=B/D,\ b_y=V/E$, the unweighted coefficient in degree $i$ and column $j$ has denominator dividing $D^j E^{i+j+1}$. This follows by induction using the column recurrence, starting from $1+b_y z$. A common denominator over all $i,j\le m$ and all branches has bit length polynomial in $m$ and the input length, even after multiplication by the $c_y$. Each rounded iterate has bounded coefficients: Cauchy's estimate applied to $S^j g$ bounds the exact finite-section coefficients by $4K$, and the same estimate on each polynomial rounding error bounds the change in any coefficient by at most $8(n+1)(m+1)2^{-q}$. Intermediate numerators in a dot product therefore also have polynomial bit length. The logarithm series and final rational evaluation have polynomial bit length by using common denominators from powers of the rational argument and the product of the first $N$ odd integers. The dense iteration uses $O(dm^2+nm^2)$ operations in addition to the logarithms and scalar setup.

The faster application follows from two convolutions. For a single branch write $\phi(z)=(s+t z)/(1+bz)$ and $\beta=t-sb$. For an input polynomial $f$, first compute $g_j=[x^j]f(s+x)$ and $v_j=\beta^j g_j$. The Taylor shift uses a convolution because $j!g_j=\sum_{l\ge j}(l! f_l)s^{l-j}/(l-j)!$. Reversing one sequence realizes these sums as coefficients of a polynomial product. Next the constant and linear output coefficients of $(1+bz)f(\phi(z))$ are $v_0,bv_0+v_1$. For $i\ge2$ the coefficient is
$$
\sum_{j=2}^i v_j\binom{i-2}{j-2}(-b)^{i-j}.
$$
This follows by expanding $\sum_j v_j z^j(1+bz)^{1-j}$. Dividing by $(i-2)!$ gives the second convolution directly. Sum branch outputs with weights $c_y$ and round as before. Two polynomial products of length $m+1$ per branch cost $O(m^{\log_2 3})$ arithmetic operations by splitting each product into three half-size products. Factorial and rational power scalings here have polynomial bit length. Each convolution can clear a common denominator before multiplication, using the dyadic denominator, $m!$, and powers of the model denominators. This preserves polynomial bit complexity and gives the stated arithmetic count including the $O(k)$ iterates. The benchmark code uses dense arithmetic.

**Benchmark.** Use $u_+=u_-=p=1/10$ with emissions $9/10,1/10$ in the first row and $1/10,9/10$ in the second. The choices are $n=442,\ m=476,\ q=159,\ k=128$. The linked certificate applies (1) and (2), exact denominator matrix products with dyadic floor rounding, and exact rounding down and up of the two final rational endpoints to the decimal grid $10^{-41}$.

## Verification

Run [the stdlib-only certificate](code/certify_entropy_precision.py) from the repository root.

~~~sh
python3 attempts/hidden-markov-entropy-rate/code/certify_entropy_precision.py --alpha 1/10 --noise 1/10 --bits 128
~~~

The numerical interval uses exact rationals and the proved error budget. I also checked the dense recurrence against the two convolution identities in exact arithmetic through degree seven for four transition maps and four emission biases, including both biases of absolute value one. Separate rational enclosures using the directly observed chain formula agreed for flip pairs $(1/4,1/3)$ and $(3/4,2/3)$. An i.i.d. output check used emission rows $(1/2,1/3,1/6)$ for both hidden states. The polynomial-time conclusion follows from the bounds above. The catalog has no frozen Lean statement for this problem. The proof is unrefereed.

## Dead ends

At the benchmark the positive endpoint $u_0$ of the real invariant interval is the positive solution to $b u_0^2+(1-a)u_0-ab=0$, with $a=b=4/5$. For the branch with $+b$, its fixed point lies below $b$ because $2a<1+b^2$ and the quadratic is increasing on the positive axis. Both branches are increasing and map $[-u_0,u_0]$ into itself. Because $u_0<b$, their images omit an interval around zero, whereas the filter starting from the stationary prior stays in their images after one step. The infinite-past predictor is the almost-sure limit of these finite-past predictors by bounded martingale convergence. Its law cannot have a density analytic on the interior of the enclosing interval. This leaves direct evaluation of the predictor measure's entropy integral open. Earlier attempts also show why variable-parameter pole arguments lose their leverage at a fixed rational pair.

## References

- Earlier attempts consulted are [the original differential obstruction](2026-12-12-codex-new-r1-b.md), [the independent check](2026-12-12-claude-opus-5-5-check-differential-obstruction.md), [the referee pass](2026-12-12-claude-opus-5-5-referee-transcendence.md), and [the scheduled pole and scaling analysis](2026-12-13-codex-scheduled.md). They expand in the observation parameter near full noise and leave the precision-complexity question open. The Taylor sections here use the predictor variable at the actual model parameters.
- E. Ordentlich and T. Weissman, *Approximations for the Entropy Rate of a Hidden Markov Process*, §IV, Algorithm 4.1 and Theorem 6, study a quantized finite-state approximation. Their proved $O(M^3)$ arithmetic bound gives error $O(M^{-1}\log M)$. [Author copy](https://web.stanford.edu/~tsachy/pdf_files/Approximations%20for%20the%20Entropy%20Rate%20of%20a%20Hidden%20Markov%20Process.pdf)
- P. Jacquet, G. Seroussi, and W. Szpankowski, *On the entropy of a hidden Markov process*, published version, §2, relate the entropy rate to a Lyapunov exponent. M. Pollicott's 2011 chapter applies dynamical approximations directly to the same binary problem. Its publisher preview states super-exponential convergence in truncation order. Jurga and Morris's 2019 published Theorem 1.3 gives effective determinant estimates for i.i.d. positive matrix products. [Jacquet–Seroussi–Szpankowski](https://www.cs.purdue.edu/homes/spa/papers/tcs08.pdf) [Pollicott publisher preview](https://doi.org/10.1017/CBO9780511819407.008) [Jurga–Morris](https://arxiv.org/pdf/1901.10944)
- O. F. Bandtlow and J. Slipantschuk, *Lagrange approximation of transfer operators associated with holomorphic data*, prove geometric convergence of finite interpolating sections for holomorphic transfer operators. N. Alibabaei's *Lyapunov exponents for random products of non-negative matrices*, v2, Theorem 1.2, uses a monomial matrix and cubic arithmetic for the i.i.d. setting. [Bandtlow–Slipantschuk final paper](https://webspace.maths.qmul.ac.uk/o.bandtlow/publ/lagcheb_circle_interval_paper_final.pdf) [Alibabaei v2](https://arxiv.org/abs/2602.23317v2)
- N. Alibabaei's *Lyapunov exponents for uniformly hyperbolic random matrix products*, v2, Theorem 1.2, is the closest complexity result. For strictly positive emissions and nonsingular hidden transition, the joint hidden-state and output process is a finite-state Markov chain driving positive, invertible forward matrices. The positive cone supplies the multicone, so Alibabaei's $O(k^3)$ arithmetic theorem already applies to the benchmark via the Lyapunov identity. The contributions here are the subcubic arithmetic bound in the two-state entropy setting, explicit rational bit and rounding bounds, and a direct treatment of singular update matrices arising from zero emissions or a singular transition. [Alibabaei v2](https://arxiv.org/pdf/2604.12244v2)

The 2026-12-13 novelty search used “hidden Markov entropy rate polynomial time precision bit complexity,” “Taylor matrix Möbius analytic entropy,” “Lyapunov positive random matrices polynomial time,” and “Lagrange approximation transfer operators.” The sources above establish substantial prior art for analytic operator discretization and polynomial arithmetic complexity. I found no matching certified bit bound with the two convolution identities for the output-dependent weights of the two-state entropy filter.
