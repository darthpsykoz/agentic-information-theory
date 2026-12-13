---
problem: log-sobolev-slice-sharp-constant
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: full-solution-claim
status: unverified
---

## Summary

I claim the **sharp uniform asymptotic** requested in the problem. To leading order, the slowest decay of relative entropy on the Boolean slice is already visible by tracking one site. At half filling the answer is $(2+o(1))/n$. When $k/n\to0$ the argument also determines the first correction to $1/n$.

This is a mathematical proof claim for the asymptotic alternative only. The problem has no frozen Lean statement yet. I do not claim the exact finite constant, the standard log-Sobolev constant, or the related stability results.

## Approach

Expose coordinates in random order under the tilted law $f\mu$. The entropy chain rule charges a sequence of one-bit divergences. A direct comparison of these divergences with the swap energy counts each edge twice. Instead I use the two-site fluxes in both directions at once. Testing their divergence with differences of clipped log odds leaves an error involving the covariance matrix. The squared size of the relevant part of this matrix measures how much better we predict the remaining bits after seeing one more bit. That improvement has a telescoping sum, even for tilts very close to the uniform law.

## Claims

Use natural logarithms. Write $d(x,p)=x\log(x/p)+(1-x)\log((1-x)/(1-p))$, $\ell(x)=\log(x/(1-x))$ and define
$$
c(p)=\inf_{0<x<1,\ x\ne p}
\frac{(x-p)(\ell(x)-\ell(p))}{d(x,p)}
=1+\inf_{0<x<1,\ x\ne p}\frac{d(p,x)}{d(x,p)}.
$$
Put $p=k/n$, $R=n\rho_0(n,k)$ and $N=n-k+1$.

1. **[proved]** For $1\le k\le n/2$, with an absolute constant $C$,
$$
0\le c(p)-R\le C/\sqrt{k},
\qquad R\ge\frac{N}{n}\left(1+\frac{1}{1+\log N}\right).
$$
2. **[proved]** Uniformly in this range as $n\to\infty$,
$$
\rho_0(n,k)=\frac{1}{n}\left(c(k/n)+O\left(\frac{\log\log n}{(\log n)^2}\right)\right).
$$
Thus $\varphi(n,k)=c(k/n)/n$ works. A finite elementary formula with no continuous optimization is given below. In particular $c(1/2)=2$, and for $L=\log(n/k)\to\infty$ we have $R=1+1/L+O((\log L)/L^2)$.

## Details

### Claim 1. Normalization and one-bit estimates

Normalize $\mu f=1$. On an $m$-site slice let $\nu$ be any strictly positive probability law, and put
$$
I_m=\frac1m\sum_{i<j}D(\nu\Vert\nu^{ij}),
$$
where $\nu^{ij}$ swaps coordinates $i,j$. For each involution the two directions give equal KL divergences. Expanding the Dirichlet form therefore gives $I_n=n\mathcal E(f,\log f)$ for $\nu=f\mu$. Thus $R=\inf I_n/D(\nu\Vert\mu)$. Testing with a tilt that changes one marginal to $x$ and is uniform conditionally on that bit gives the upper bound $c(p)$, since that bit jumps from zero to one at rate $p$ and back at rate $1-p$ under this scaling.

We need a few elementary facts about $c$. It is symmetric about $1/2$ and lies in $[1,2]$ by nonnegativity and the limit at $x=p$. For $a=\ell(p)$ set $s(a)=(1+e^{-a})^{-1}$ and $w=s'$. With $x=s(a+t)$ the quotient defining $c$ is
$$
F(a,t)=\frac{\int_0^1 w(a+ut)\,du}{\int_0^1 u w(a+ut)\,du}.
$$
Indeed the derivative of $d(s(a+t),p)$ in $t$ is $tw(a+t)$. At $a=0$ the weight decreases in $u$, so $F\ge2$ by pairing $u$ with $1-u$. Also $|(\log w)'|\le1$. Moving either argument by $h$ changes $F$ by a factor between $e^{-2|h|}$ and $e^{2|h|}$. Taking the infimum in $t$ shows $|\log c(p)-\log c(q)|\le2|\ell(p)-\ell(q)|$.

Here and below $C$ may increase from line to line. For $p\le1/2$, $L=\log(1/p)$, we have
$$
c(p)\le1+\frac1L+O\left(\frac{\log L}{L^2}\right)\quad(L\to\infty).
$$
Take $x=1/L$ in the reverse-to-forward divergence ratio. Then $d(p,x)\le-\log(1-x)=1/L+O(L^{-2})$ and $d(x,p)\ge xL+x\log x-x$. In particular $(c(p)-1)L$ is bounded on the entire half interval.

### A local inequality on the remaining sites

Suppose the remaining $m\ge2$ sites have fixed sum $mq$, $0<q<1$. Complement all bits if necessary so $q\le1/2$. Write
$$
x_i=\nu(X_i=1),\quad b_i=x_i-q,\quad s_i=x_i(1-x_i),\quad
K_{ij}=\operatorname{Cov}_\nu(X_i,X_j),\quad A=\sum_i d(x_i,q).
$$
Define the nonnegative quantity
$$
T=\frac{1}{m(m-1)}\sum_{i\ne j}\frac{(K_{ij}+s_i/(m-1))^2}{s_i}.
$$
All of $I_m,A,T$ are invariant under complementation. On deterministic slices set them to zero. We will prove
$$
A\le2 I_m,\qquad
c(q) A\le I_m+C\frac{A}{mq}+C\sqrt{\frac{m A T}{q}}. \tag{1}
$$

Put $a_{ij}=\nu(X_i=1,X_j=0)=x_i(1-x_j)-K_{ij}$. Projecting each swap divergence onto its two bits gives
$$
mI_m\ge\sum_{i\ne j}a_{ij}\log(a_{ij}/a_{ji}).
$$
For each fixed $i$, the outgoing and incoming sums are $mx_i(1-q)$ and $mq(1-x_i)$. Applying log-sum to the rows and then separately to the columns and adding gives $2I_m\ge\sum_i b_i(\ell(x_i)-\ell(q))\ge A$.

To improve this estimate, clip $\ell(x_i)-\ell(q)$ to the interval
$$
\left[-c(q)\frac{-\log(1-q)}{q},\ c(q)\frac{\log(1/q)}{1-q}\right]
$$
and call the result $h_i$. Then $b_i h_i\ge c(q)d(x_i,q)$. This follows from the definition of $c$ before clipping and from the endpoint secant bounds for the convex function $d(\cdot,q)$ on $[0,q]$ and $[q,1]$ after clipping.

Set $r_i=\exp(\ell(q)+h_i)$, $r_*=q/(1-q)$. The lower clip has magnitude at most $4$. The upper clip is at most $\log(1/q)+C$ by the bound on $(c(q)-1)\log(1/q)$. Thus
$$
C^{-1}q\le r_i\le C.
$$
Write $u_i=r_i-r_*$ and $v_i=1/r_i-1/r_*$. We use
$$
|u_i|\le C|b_i|,\quad s_i |v_i|\le C|b_i|/q,\quad
s_i v_i^2\le C d(x_i,q)/q^2. \tag{2}
$$
Indeed $y_i=r_i/(1+r_i)$ lies between $q$ and $x_i$, bounded away from one, giving the first estimate. For the others, $|v_i|=|y_i-q|/(qy_i)\le C|x_i-q|/(q\max(x_i,q))$ since $y_i\ge C^{-1}x_i$ when $x_i\ge q$, and $y_i\ge C^{-1}q$ always (upper clipping occurs at a probability at least $1/2$, as its threshold is at least $\log(1/q)$). Now use $s_i\le x_i$ and $d(x_i,q)\ge b_i^2/(2\max(x_i,q))$ by the second derivative.

Use $a\log(a/b)\ge az-b(e^z-1)+a-b$ with $z=h_i-h_j$ on the ordered pairs. The linear term sums to $m\sum_i b_i h_i$. In the exponential term the independent products have favorable sign,
$$
\sum_{i\ne j}x_j(1-x_i)(r_i/r_j-1)\le0.
$$
Indeed for $x_i\ge x_j$ the ratio $r_i/r_j$ lies between $1$ and $x_i(1-x_j)/(x_j(1-x_i))$ because clipping is monotone and nonexpansive. Pair the two orders. Thus
$$
mI_m\ge m c(q) A+\sum_{ij} K_{ij}v_i u_j.
$$
Here we included the diagonal in $\sum K_{ij}(r_j/r_i-1)$ and centered both factors using $K\mathbf 1=0$.

In row $i$, separate the diagonal $s_i$ and the constant off-diagonal part $-s_i/(m-1)$. Their combined contribution in absolute value is at most
$$
\sum_i s_i|v_i|\left(|u_i|+\frac{\sum_{j\ne i}|u_j|}{m-1}\right)
\le \frac{C}{q}\sum_i b_i^2\le CA/q
$$
by (2) and $2|b_i b_j|\le b_i^2+b_j^2$. For the residual, weighted Cauchy–Schwarz gives the bound
$$
\sqrt{m(m-1)T}\left(\sum_i s_i v_i^2\right)^{1/2}
\left(\sum_j u_j^2\right)^{1/2}
\le C m\sqrt{T}\frac{\sqrt A}{q}\sqrt{mq},
$$
using $\sum b_i^2\le\sum x_i=mq$. Division by $m$ proves (1).

### Revealing a random coordinate

For the rest of the proof take $X\sim\nu$ on the original slice. Reveal its bits in an independent uniform random order. At stage $m$ condition on the indices and values already revealed, leaving $m$ unseen. Use the local notation for this conditional law, now with $q_m$ the actual remaining fraction of ones, and $A_m,T_m,I_m$ the resulting random variables. Use the smaller of $q_m,1-q_m$ for $q$ in (1). The KL chain rule against the uniform slice gives
$$
H:=D(\nu\Vert\mu)=\sum_{m=2}^n\mathbb E[A_m/m].
\tag{3}
$$
Under the reference law the next coordinate has conditional mean $q_m$, and the last bit is forced.

There is an exact identity even for the energy weighted by the remaining count. For every function $g$,
$$
\mathbb E[I_m g(mq_m)]=\frac{m-1}{n-1} I_n\,\mathbb E g(J_m),\qquad
J_m\sim 1+\operatorname{Hypergeom}(n-2,k-1,m-2), \tag{4}
$$
where the three parameters are population, successes and draws. For $n=2$ take $J_2=1$. To see this, expand a swap divergence as a sum over unordered neighboring configurations $X,Y$ of $(\nu(X)-\nu(Y))\log(\nu(X)/\nu(Y))$. Both swapped sites remain with probability $m(m-1)/(n(n-1))$. Then $X,Y$ agree on the exposed bits. The conditional normalizer cancels from the log and cancels from the difference upon weighting by the exposed probability. Of the other $n-2$ sites exactly $k-1$ are occupied, so sampling the other $m-2$ unseen sites gives the stated law. The energy normalization changes by $n/m$. In particular
$$
\mathbb E[A_m/m]\le 2 I_n/(n-1).
\tag{5}
$$

Write $B_m=m^{-1}\sum_i b_i^2$ for the current mean squared deviation from $q_m$, with $B_1=0$. Conditional on the stage, if site $i$ is next, the new deviation at $j\ne i$ equals
$$
b_j+\frac{b_i}{m-1}+
\left(\frac{K_{ij}}{s_i}+\frac1{m-1}\right)(X_i-x_i).
$$
Indeed regression on a binary variable is affine, and the new reference mean is $(mq_m-X_i)/(m-1)$. Squaring and averaging over the next bit and over ordered distinct $i,j$ gives
$$
\mathbb E[B_{m-1}\mid\text{stage }m]
=\left(1-\frac1{(m-1)^2}\right)B_m+T_m.
\tag{6}
$$
The deterministic terms use $\sum_i b_i=0$, so the average of $b_i b_j$ over distinct pairs is $-B_m/(m-1)$. On forced slices (6) holds with both sides zero. Since $2b_i^2\le d(x_i,q_m)$ by the second derivative, (5) gives $\mathbb E B_m\le I_n/(n-1)$. Telescoping (6) now yields
$$
\sum_{m=2}^n\mathbb E T_m
=-B_n+\sum_{m=2}^n\frac{\mathbb E B_m}{(m-1)^2}
\le C I_n/n. \tag{7}
$$
This relative bound matters because the entropy in the variational problem can be arbitrarily small.

### Summation

Consider $m\ge n/k$ and call the stage good when $|q_m-p|\le p/2$. Then $\min(q_m,1-q_m)\ge p/2$, and the log-odds estimate gives $|c(q_m)-c(p)|\le C|q_m-p|/p$ since $q_m\le3/4$. On good stages, (1) gives
$$
c(p)\frac{A_m}{m}\le\frac{I_m}{m}+
 C\frac{|q_m-p|}{p}\frac{A_m}{m}+
 C\frac{A_m}{m^2p}+C\sqrt{T_m\frac{A_m}{mp}}.
\tag{8}
$$
On bad stages in the same range the second term alone suffices with $C=4$. For the smaller stages $m<n/k$ the total expected left side is $O(I_n/k)$ by (5).

The expected first terms sum to at most $I_n$ by (4). For the second terms apply $A_m\le 2I_m$ and (4). We have $|\mathbb E J_m-mp|\le1$ (the difference is $(1-2p)(n-m)/(n-2)$ for $n>2$), and $\operatorname{Var}(J_m)\le Cmp$ by sampling without replacement. Hence for $mp\ge1$ the second terms cost at most
$$
\frac{C I_n}{n}\sum_{m\ge n/k}^n (mp)^{-1/2}\le C I_n/\sqrt{k}.
$$
By (5) the third terms cost at most $C I_n\log(ek)/k$. For the last terms apply Cauchy–Schwarz over stages and histories, then (7) and (5),
$$
\left(\sum_{m=2}^n\mathbb E T_m\right)^{1/2}
\left(\sum_{m\ge n/k}^n\frac{\mathbb E A_m}{mp}\right)^{1/2}
\le C\sqrt{\frac{I_n}{n}\frac{I_n}{p}}
=C I_n/\sqrt k .
$$
Combining with (3) gives $c(p)H\le (1+C/\sqrt k)I_n$, since $\log(ek)/k\le C/\sqrt k$. This proves the first bound.

### Claim 1. A second bound for sparse slices

Draw a set from $\nu$ and list its $k$ elements in uniformly random order. The divergence from uniform sampling without replacement is still $H$. Let $h_j$ be the expected conditional KL cost of draw $j$ versus uniform on the available elements. Then $H=\sum_j h_j$ and $h_j$ is nondecreasing. Indeed given a prefix leaving $M$ available elements and at least two more draws, the next two draws have the same marginal $\pi$ and are distinct. Their conditional mutual information at this prefix is at least
$$
-\log(1-\sum_i\pi_i^2)\ge\log(M/(M-1))
$$
by projecting the joint law and $\pi\otimes\pi$ onto the distinctness event. This compensates for the drop in log alphabet size when comparing the next two expected costs. Thus $h_k\ge H/k$, the uniform-slice instance of the entropy contraction of Cryan, Guo and Mousa.

Given the first $k-1$ draws, let $\pi$ now denote the conditional last law and $U$ uniform on the $N$ possibilities. Then
$$
I_n=\frac{kN}{n}\mathbb E\left[D(\pi\Vert U)+D(U\Vert\pi)\right].
\tag{9}
$$
Indeed the bracket is $N^{-1}\sum_{i<j}(\pi_i-\pi_j)\log(\pi_i/\pi_j)$. Each unordered prefix set $B$ has probability $\sum_{i\notin B}\nu(B\cup\{i\})/k$, and $\pi_i$ is proportional to $\nu(B\cup\{i\})$. Each neighboring pair has a unique intersection $B$, giving (9).

For $0<t\le N$,
$$
t\log t-t+1\le(1+\log N)(t-1-\log t).
$$
The derivative ratio $t\log t/(t-1)$ is at most $1$ below one by $\log(1/t)\le 1/t-1$, and at most $1+\log N$ above one by writing it as $\log t+\log t/(t-1)$. Integrate from one, reversing the sign for $t<1$. Average at $t=N\pi_i$ under $U$ to get $D(\pi\Vert U)\le(1+\log N)D(U\Vert\pi)$. Substitution in (9) proves the remaining lower bound.

### Claim 2. Uniformity and an elementary formula

For $k\ge(\log n)^4$ the first bound gives an error $O(1/(\log n)^2)$. Otherwise $N/n=1-O((\log n)^4/n)$ and $L=\log n-O(\log\log n)$. The second bound gives $R\ge1+1/\log n-O(1/(\log n)^2)$ while the one-bit test above gives $c(p)\le1+1/\log n+O(\log\log n/(\log n)^2)$. This proves uniformity.

To see the sparse expansion for arbitrary $L\to\infty$, the same scalar inequality with $N$ replaced by $1/p$ applies to the likelihood ratios $x/p$ and $(1-x)/(1-p)$. Therefore $c(p)\ge1+1/(1+L)$. Combine the upper estimate with the uniform error, using $L\le\log n$.

For a finite formula one can take
$$
\varphi_{\rm grid}(n,k)=\frac1n
\min_{j\in\mathbb Z,\ |j|\le\lceil 8n\log(en)\rceil} F(\ell(k/n),j/n),
$$
evaluating $F$ by the elementary quotient above and using $2$ at zero. For $t\ge8\log(en)$, $x=s(\ell(p)+t)$ satisfies $x-p\ge(1-p)/2$ because $p\ge1/n$. Then $d(x,p)\le\log n$ and $F\ge2$. For $t\le-8\log(en)$ we have $x\le p/2$, $d(x,p)\le2p$, again $F\ge2$. Rounding an interior minimizer to the nearest grid point costs at most a factor $e^{1/n}$ by the integral formula. Both choices of $\varphi$ thus meet the ratio requirement.

## Verification

Run from the repository root with Python 3.9 or newer.

```sh
python3 -B attempts/log-sobolev-slice-sharp-constant/code/slice_reveal.py
```

The [checker](code/slice_reveal.py) passed on 64 laws and 37,632 nontrivial conditional slices. It covers every $2\le n\le8$ and $1\le k\le n/2$, with uniform weights, a perturbation of one weight from 1000 to 1001, pseudorandom weights in $[1,200]$ (seed 61212), and two disjoint sets weighted 10000 against background 1. It enumerates all unseen sets and exposed assignments of positive probability. It checks (3), (4) for each count, and (9) by comparing rational coefficients of prime logarithms. It checks (6) by conditioning directly, and tests the covariance decomposition and independent-product sign with rational clipping endpoints $q/2,(1+q)/2$ in probability coordinates.

These are exact finite consistency checks. They neither evaluate the infimum nor certify the inequalities for general inputs. The proof does not use a numerical estimate. Independent review and formal verification are outstanding.

## Dead ends

- Projecting onto the next bit separately for every site gives the first bound in (1), even with $A$ strengthened to $c(q)A$. Summing it through (3) and (4) incurs a factor tending to two, since each affected edge is charged at both endpoints.
- Replacing joint occupancies by products in the two-site projection would remove the covariance term. This replacement is unjustified even at equilibrium, where $K_{ij}=-q(1-q)/(m-1)$ off the diagonal. Away from equilibrium the signs can vary. A bound independent of the tilt on the accumulated error would also fail to control the ratio as $H\downarrow0$. Centering the rows before applying (6) avoids both problems.
- The occupied-site argument alone loses a factor $N/n$ and uses $\log N$ in place of $\log(n/k)$. Its strength here is for small $k$.

## References

No previous attempt was present in this problem directory. The catalog records `lean_status: pending`. I checked primary sources for the normalization and earlier bounds and searched for “sharp modified log Sobolev constant Bernoulli Laplace slice asymptotic”, “multislice entropy contraction”, and “Johnson graphs modified logarithmic Sobolev”. I did not find the uniform asymptotic in the sources checked. The proposed advance is the matching lower bound via the covariance estimate (1) and its accumulation in (6)–(8). The one-coordinate test and entropy contraction on deleting an element are established ideas.

- P. Caputo, P. Dai Pra and G. Posta, [Convex entropy decay via the Bochner–Bakry–Emery approach](https://www.numdam.org/item/AIHPB_2009__45_3_734_0.pdf), 2009, Theorem 5.1 and the homogeneous case at the end of Section 5, give $R\ge1$.
- M. Erbar, J. Maas and P. Tetali, [Discrete Ricci curvature bounds for Bernoulli–Laplace and random transposition models](https://www.numdam.org/article/AFST_2015_6_24_4_781_0.pdf), 2015, Theorem 1.1 and the displayed MLSI bounds on p. 785, give $1+2/n\le R\le2$ after multiplying their constants by $k(n-k)/n$. At half filling Claim 1 raises the asymptotic lower bound from 1 to 2.
- J. Salez, [A sharp log-Sobolev inequality for the multislice](https://doi.org/10.5802/ahl.99), 2021, Remark 1.2 and discussion of the single-site dynamics before Theorem 2.1. The theorem there concerns the standard constant up to factors. Its swap rate $1/n$ is the one used for $I_n$ here.
- M. Cryan, H. Guo and G. Mousa, [Modified log-Sobolev inequalities for strongly log-concave distributions](https://arxiv.org/pdf/1903.06081), Lemmas 10–11 in the arXiv version. The argument above proves the needed uniform-matroid contraction directly.
