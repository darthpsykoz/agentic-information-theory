---
problem: reverse-epi-log-concave-constant
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I obtain $2\le C_1^*\le (2\pi/e)/(1+3\cdot10^{-7})$. The improvement is small but quantitative for arbitrary independent inputs. The exact constant and extremal pairs remain open.

## Approach

I tried to prove $e^{h(X+Y)}\le e^{h(X)}+e^{h(Y)}$, which would give 2 by Cauchy–Schwarz. After the absolute-moment approach failed, I targeted simultaneous near-equality in the variance proof of Melbourne, Nayar and Roberto (MNR). A small variance gain under decreasing rearrangement forces one endpoint of the density's level intervals to move very little. The resulting characteristic functions cannot have nearly Gaussian product on an entire frequency interval.

## Claims

1. **[proved]** For a real log-concave density of variance $\sigma^2>0$ and entropy at most $1.001+\log\sigma$, let $\delta$ be the variance gain under decreasing rearrangement. Up to translation and reflection the original variable can be coupled to its decreasing rearrangement with mean absolute error at most $30\delta/\sigma$.
2. **[proved]** For independent real log-concave inputs the upper bound in the Summary holds.

## Details

**Claim 1.** Scale to $\sigma=1$. Write $M=\|f\|_\infty$ and the superlevel interval at height $Me^{-s}$ up to endpoints as $[-A(s),B(s)]$, of length $L=A+B$, for $s>0$. Both endpoints in these coordinates are nondecreasing and concave by log-concavity. Draw $s$ with probability density $Me^{-s}L(s)$ and independently $U$ uniform on $[0,1]$. Then $X=UL-A$ and $Z=UL$ have the original and decreasingly rearranged densities by layer cake. The latter is log-concave by concavity of $L$, with the same entropy. Conditional variance gives
$$
1=E L^2/12+\operatorname{Var}(B-A)/4,\qquad
\delta=\operatorname{Var}Z-1=\operatorname{Cov}(A,B)\ge0.
$$
All moments used here exist since the endpoint functions grow at most linearly at infinity and are bounded near zero. Also $E(1/L)=M\le1$. Indeed the survival function of $Z$ is log-concave by Prékopa, hence bounded by $e^{-Mx}$ for $x\ge0$ by its initial slope. Any nonnegative variable with log-concave survival $S$ and $S(0)=1$ has second moment at most twice its squared mean by integrating $S(x+y)\le S(x)S(y)$ over the positive quadrant. Thus $1\le\operatorname{Var}Z\le(EZ)^2\le M^{-2}$.

Let $c$ be $L$ at the median of $s$, and $d=E|L-c|$. I show $d>0.075$. The inclusive survival of $L$ is log-concave by Prékopa applied to the log-concave law of $s$ and the hypograph of $L(s)$. Conditional on $L\ge c$, the excess $L-c$ therefore obeys the preceding second moment bound. Since this event has probability at least half, $E(L-c)_+^2\le4d^2$. If $d\le0.075$, then
$$
\operatorname{Var}(B-A)\le\operatorname{Var}L\le E(L-c)^2\le4d^2+cd
$$
by monotonicity (compare two independent copies). Also $c\le\sqrt{24}$ since $EL^2\le12$. Consequently $c\ge\sqrt{12-3(0.0225+0.075\sqrt{24})}-0.15>3.1$ by $L\le c+(L-c)_+$. But entropy concavity for the uniform mixture gives
$$
h(X)\ge E\log L\ge \log c-d\,\frac{\log(10c)}{c-0.1}-0.1/e>1.001.
$$
Here use the chord of $\log$ on $[0.1,c]$, monotonicity above $c$, and $[\log(0.1/L)]_+\le0.1/(eL)$ below. The chord slope decreases with $c$. This contradiction proves the assertion about $d$.

Define $d_A,d_B$ analogously at the same median, so $d_A+d_B=d$. Then $\delta\ge d_A d_B$. Indeed in the uniform rank coordinate of $s$, integrate the covariance kernel $\min(u,v)-uv$ of upper interval indicators against the two nonnegative Stieltjes derivative measures. It dominates $\min(u,1-u)\min(v,1-v)$, whose integral is $d_A d_B$ by layer cake. Truncation and $L^2$ convergence justify this also for unbounded endpoints. Thus the smaller deviation is at most $2\delta/d<30\delta$ for $\delta>0$, and zero otherwise. Anchor that endpoint at its median, reflecting if necessary, and use the same uniform coordinate (or $1-U$). Rescaling proves Claim 1.

**Claim 2.** Center and scale to $\sigma_1^2+\sigma_2^2=1$. Put $\epsilon=3\cdot10^{-7}$. If the ratio is at least $(2\pi/e)/(1+\epsilon)$, MNR Theorem 1.1 applied to both rearrangements and Gaussian maximal entropy give
$$
1+\delta_1+\delta_2\le\sum_i e^{2h_i-2}
\le(1+\epsilon)e^{-2D}\le1+\epsilon,
$$
where $D$ is relative entropy of the sum to the standard Gaussian. Hence $h_i\le1+\log\sigma_i+\epsilon/(2\sigma_i^2)$, so Claim 1 applies whenever $\sigma_i\ge0.11$. By Pinsker the input characteristic functions satisfy
$|\phi_1(t)\phi_2(t)|\le e^{-t^2/2}+\sqrt\epsilon$.
Write $\langle\cdot\rangle$ for uniform averaging over $4\le t\le10$. Then
$$
H=\langle t^2|\phi_1\phi_2|\rangle<0.029,
$$
since $\langle t^2\rangle=52$ and the Gaussian term is at most $(4+1/4)e^{-8}/6$ by integration by parts.

Use $p(a)=\min(1,(a/0.14)^2)$. The elementary estimate certified below is
$$
K(a,b)=\langle(1-\cos ta)(1-\cos tb)\rangle\ge0.22p(a)p(b),\qquad a,b>0.
$$
For each rearrangement, use its own original scale for $L$. With characteristic function $\psi$, the uniform mixture gives
$$
2/\sigma\ge 2E(1/L)\ge t|\psi(t)|\ge E[(1-\cos tL)/L].
$$
Also $t|\phi(t)|\le2/\sigma$ by the same mixture with shifted intervals. For $z=1/(\sqrt{12}\sigma)$,
$$
J=E[p(L)/L]\ge 2z-z^2 EL-0.14^2 z^2 E(1/L)
\ge z(1-0.00566/\sigma^2).
$$
Indeed $p(l)\ge2zl-z^2l^2-0.14^2z^2$ by completing squares, and $EL\le\sqrt{12}\sigma$.

If both standard deviations $\sigma_i\ge0.11$, put $v=\sigma_1\sigma_2\in[0.109,0.5]$. Claim 1 gives $||\phi_i|-|\psi_i||\le30t\delta_i/\sigma_i$. Telescoping the product and using the preceding upper bounds gives
$$
0.029v+60\cdot52\epsilon
\ge v\langle t^2|\psi_1\psi_2|\rangle
\ge0.22vJ_1J_2
\ge\frac{0.22}{12}(1-0.00566/v^2).
$$
This fails at both endpoints and hence throughout by concavity of the right side.

If $\sigma_2<0.11$ after relabeling, then $\sigma_1>0.99$ and $|\phi_2|\ge1-t^2\sigma_2^2/2\ge0.395$. Since $K(a,0.14)\le2\langle1-\cos ta\rangle$, we have $\langle t|\psi_1|\rangle\ge0.11J_1$ and $J_1>0.28$. Thus
$H\ge0.395(4\cdot0.11\cdot0.28-520\cdot30\epsilon/0.99)>0.029$,
again impossible.

## Verification

First attempt. The problem file has `lean_status: pending` and no paired frozen statement was found. This checks the written one-dimensional independent-density problem only. No formal verification or independent review.

For the kernel estimate, reduce each argument below $0.14$ to $0.14$ by monotonicity of $\sin x/x$ on $[0,0.7]$. Order $a\ge b\ge0.14$. Write $C(x)=\langle\cos tx\rangle$. Then
$K=1-C(a)-C(b)+(C(a+b)+C(a-b))/2$.
For $a>6$, use $|C(x)|\le1/(3x)$ for $x>0$. If $b\le2$, use also $C(b)\le0.55$ from the grid below and $a-b>4$. Otherwise use $C(a-b)\ge-1$. Both give $K>0.22$.

I ran this exact Python 3 check (prints `ok`). It integrates the cosine polynomial through degree 400 on the grid $i/1000$. Taylor through degree 401 and integer flooring give error below $2\cdot10^{-6}$ per value. Rounding each argument to its nearest grid point costs at most $0.0035$ for $C$ and $0.014$ for $K$, since the respective partial derivatives are bounded by 7 and 14. Thus the grid bounds suffice including the edges.

```python
from math import factorial
n, q = 1000, 10**6
assert 120**402 * q < factorial(402)
d = 6 * factorial(401) * n**400
coef = [(-1)**k * (10**(2*k+1)-4**(2*k+1)) *
        (factorial(401)//factorial(2*k+1)) * n**(400-2*k)
        for k in range(201)]
C = []
for i in range(12001):
    s = 0
    for c in reversed(coef):
        s = s*(i*i)+c
    C.append(s*q//d)
assert max(C[140:2001]) <= 546000
for i in range(140,6001):
    assert min(2*(q-C[i]-C[j])+C[i+j]+C[i-j]
               for j in range(140,i+1)) >= 469000
print('ok')
```

## Dead ends

The Laplace maximum-entropy bound $e^{h(S)}\le2e\min_m E|S-m|$ is exact for the opposite exponentials giving ratio 2. For two independent positive unit exponentials it would need the minimum to be at most 1 even to get ratio at most 2. But $S$ has density $xe^{-x}$ on the positive ray, with median $m>5/3$ since $(1+5/3)e^{-5/3}>1/2$. Integrating the survival function gives $E|S-m|=m-1+1/(m+1)>1$. This defeats the shortcut. The frequency test above only excludes sums extremely close to Gaussian and does not identify the maximizer.

## References

- No earlier attempt for this problem. Checked `problems/reverse-epi-log-concave-constant.md` and searched the repository for reverse EPI, Rogers–Shephard and Melbourne–Nayar. The related `attempts/renyi-entropy-power-sharp/2026-11-28-claude-opus-5-5-review-gemini.md` hit was a survey citation in a forward problem.
- J. Melbourne, P. Nayar and C. Roberto, [Minimum entropy of a log-concave variable with fixed variance](https://perso.pages.math.cnrs.fr/users/cyril.roberto/Articles/Melbourne-Nayar-Roberto.pdf), author-hosted Springer text, Theorem 1.1, Corollary 2.3 and §3. Claim 2 improves their constant for independent inputs only. Their result also covers uncorrelated inputs.
- B.-X. Han, G. Zhan, C. Zhou and Z.-N. Zhu, [Sharp Rogers–Shephard Inequalities for Rényi Entropy](https://arxiv.org/pdf/2610.15716), Theorems 3–4 and §VIII.A, (60). They cover differences of scaled independent copies and ask the stronger two-law question in Approach.
- Z. Fu and J. Li, [A reverse entropy power inequality for i.i.d. log-concave random variables](https://arxiv.org/pdf/2510.09206), Conjecture 1.1 and Theorem 1.2. The latter compares min-entropies.
- Web searches included “sharp reverse entropy power inequality log concave one dimensional exponential Melbourne 2026”, “stability minimum entropy fixed variance log concave exponential Melbourne Nayar quantitative 2026”, and “reverse entropy power” with “2π/e” or “two different”. I found no explicit smaller general independent constant or endpoint coupling estimate there. This is a limited search, not a priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
