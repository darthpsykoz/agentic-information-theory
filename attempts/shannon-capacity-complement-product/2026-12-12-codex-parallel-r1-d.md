---
problem: shannon-capacity-complement-product
date: 2026-12-12
attempter: codex-parallel-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I tried to obtain polylogarithmic products by allowing an arbitrary set of
distances in Alon's graphs and using Lovász theta on one side. There is a
sharp obstruction to this approach for **every** generalized Johnson graph
and every Hamming distance graph, at every alphabet or ground-set scale.
It also determines the largest possible Lovász–Shannon gap in these two
classes to leading order in the logarithm of the loss from the vertex count.

## Approach

Write $D\subseteq\{1,\ldots,k\}$ for the edge distances. The graphs are
either all words in $[q]^k$, $q\ge2$, with Hamming distance, or all
$k$-subsets of $[r]$, $r\ge 2k$, with distance $k-|U\cap V|$.
Ground-set complementation reduces larger layers to this range.
Set $N=|V(G)|$, $S=\ln N$ and $T=S^{2/3}(\ln S)^{1/3}$ for $N\ge3$.

The earlier modular-layer obstruction for actual capacities relies on
finding many mutually compatible distances. Arbitrary $D$ need not
contain the multiples of any small integer. Instead, long intervals missing
from $D$ give independent codes. If all the intervals are short, I use
**every distance in $D$** in one positive semidefinite matrix supported
on the diagonal and edges of $G$. The product of binomial coefficients
in this construction supplies the third term needed for the sharp constant.

## Claims

1. **[proved]** Uniformly in both classes and in $D$, as $N\to\infty$,
   $$
   \ln\!\big(\alpha(G)\vartheta(\bar G)\big)
     \ \ge\ (3^{2/3}-o(1))T.
   $$
   This holds also with $\Theta(G)$ in place of $\alpha(G)$. Consequently
   $\vartheta(G)/\Theta(G)\le N\exp(-(3^{2/3}-o(1))T)$, since these graphs
   are vertex-transitive.
2. **[proved]** In each class there is a sequence of full graphs with
   $$
   \ln\!\big(\Theta(G)\vartheta(\bar G)\big)
     \ \le\ (3^{2/3}+o(1))T.
   $$
   Thus both versions in Claim 1 are sharp. Along these sequences one can
   use scalar fitting rank in place of $\Theta(G)$ in the upper estimate.

## Details

### Claim 1. Reduction and a bound from two letters

For a Johnson layer set $q=\lfloor r/k\rfloor$. Choosing one point from
each of $k$ disjoint groups of size $q$ embeds the word graph isometrically.
Thus it suffices to lower-bound the two factors on the word graph $H$,
using monotonicity on induced subgraphs. In both settings
$$
 k\ln q\le S\le k\ln(2eq).
$$
For theta I use Lovász's Theorem 4, maximizing the sum of entries of a
positive semidefinite matrix of trace one that vanishes on edges of the
input graph. Here the input is $\bar H$.

First I show that $\ln(\alpha(H)\vartheta(\bar H))\ge c k$ for an
absolute $c>0$ and all large $k$. Restrict to two letters. If $D$ contains
no even distance in $[k/16,k/8]$, take random binary words of length
$b=\lfloor 3k/32\rfloor$, duplicate each coordinate and pad with zeros.
Each pair has distance distributed as $2\,\mathrm{Bin}(b,1/2)$, outside
that interval with probability $\exp(-\Omega(k))$ by the binomial tail
bound. A union bound allows exponentially many words with all distances
inside the interval, giving an independent set.

Otherwise take such an even $d\in D$. Let $A_d$ be the binary distance-$d$
matrix divided by $\binom kd$. On a parity character of weight $t$ its
eigenvalue is
$$
 P_d(t)=\left(\binom kd\right)^{-1}[z^d](1+z)^{k-t}(1-z)^t,
$$
by summing the sign over the changed coordinates. For $t\le k/32$ this is
positive. Indeed $P_0=1$, $P_1=1-2t/k$, and differentiating the generating
polynomial gives
$$
 (k-i)P_{i+1}=(k-2t)P_i-iP_{i-1}.
$$
Induction gives $P_{i+1}\ge P_i/2>0$ for $i<d$, since
$k-2t-2i\ge k/2$. Evenness of $d$ handles $t\ge31k/32$ by symmetry.
For the remaining $t$, pair $a=\min(t,k-t)$ opposite factors to get
$(1-z^2)^a$. With $x=d/(k-d)$ the absolute coefficient estimate gives
$$
 |P_d(t)|\le
 \frac{(1+x)^k}{x^d\binom kd}
 \left(\frac{1+x^2}{(1+x)^2}\right)^a
 \le(k+1)\left(1-2(d/k)(1-d/k)\right)^{k/32}.
$$
The prefactor bound follows because $d$ is a mode for
$\mathrm{Bin}(k,d/k)$. Hence every eigenvalue is at least $-e^{-c'k}$
for some $c'>0$ and large $k$. The matrix
$2^{-k}(I+e^{c'k}A_d)$ is feasible on the binary restriction for the
complement, with objective $1+e^{c'k}$. This proves the two-letter bound.

### Claim 1. A simultaneous certificate for arbitrary distances

Put $Q=q-1$. For this step take $k\ge3$ and $Q\ge k^4$. Write
$D=\{d_1<\cdots<d_m\}$ and $d_0=0$. Define
$$
 F_d(s)=[z^d](1+z)^s(1-z/Q)^{k-s},\qquad
 b_0=1,\qquad b_i=b_{i-1}\frac{Q}{k^4}\binom{d_i}{d_{i-1}}.
$$
Then
$$
 \vartheta(\bar H)\ \ge\ \sum_{i=0}^m b_i\binom k{d_i}\ \ge\ b_m. \tag{1}
$$
Indeed, let $B_d$ be the word distance-$d$ matrix divided by $Q^d$.
The generating matrix $\sum_d z^d B_d$ is the tensor product of $k$
copies of $I+z(J-I)/Q$, where $J$ is the all-ones matrix. On tensors constant in $s$ factors and
orthogonal to constants in the rest, $B_d$ acts by $F_d(s)$. These
spaces span the whole space. We need the following estimates:
$$
 \tfrac12\binom sd\le F_d(s)\le 2\binom sd\quad(d\le s),\qquad
 |F_d(s)|\le 2(k/Q)^{d-s}\quad(d>s).                         \tag{2}
$$
In the coefficient sum the absolute terms are
$\binom{s}{d-u}\binom{k-s}{u}Q^{-u}$, starting at $u=\max(0,d-s)$.
The ratio to the preceding term is at most $k^2/Q$. This proves (2)
by summing a geometric series. It also shows that
$-F_{s+1}(s)\in[1/(2Q),2k/Q]$ for $s<k$, since its first term is
$-(k-s)/Q$.

For each $s$, take the last $j$ with $d_j\le s$. All terms through
$j$ in $\sum_i b_i F_{d_i}(s)$ are positive. For $i>j$ set $h=d_i-s$,
so $h\ge i-j$. We have
$$
 \prod_{\ell=j+1}^i\binom{d_\ell}{d_{\ell-1}}
   \le \binom{s}{d_j} k^h .
$$
For the first factor increase the upper argument from $s$ to $d_{j+1}$
one unit at a time, at cost at most $k$ each. Bound each later factor
by $k^{d_\ell-d_{\ell-1}}$. Thus
$$
 \frac{|b_i F_{d_i}(s)|}{b_j\binom{s}{d_j}}
 \le 2(Q/k^4)^{i-j}(k^2/Q)^h
 \le 2 k^{-2(i-j)} .
$$
The sum of these bounds is at most $2/(k^2-1)<1/2$. By (2) the total
eigenvalue stays positive. Consequently $q^{-k}\sum_i b_i B_{d_i}$
is feasible, with trace one and the objective in (1), since each $B_d$ has row sum $\binom kd$.

### Claim 1. Optimizing the lower bound

Consider any sequence on which $S\to\infty$ and
$\ln(\alpha(H)\vartheta(\bar H))=O(T)$. A failure of the uniform
claim would give such a sequence. The two-letter bound implies $k=O(T)$,
so $X=\ln Q\ge S/k-O(1)\gg\ln S$ with $X/\ln S\to\infty$,
and $kX\sim S$. Also $k\to\infty$ since varying one coordinate gives
either an independent set or a clique of size $q$, so $\ln q=O(T)$.
In particular (1) applies eventually.

Let $g$ be the longest interval in $[1,k]$ missing from $D$, with $g=0$
if none. An interval $[a,b]$ of length $g>0$ gives
$\alpha(H)\ge(q/2)^g$. Take a field of order the largest power of two
at most $q$, evaluate polynomials of degree below $g$ at $b$ distinct
points, and pad to length $k$. Two distinct polynomials agree at most
$g-1$ times among the evaluations, so the distance belongs to $[a,b]$.
The field is large enough since $Q\ge k^4$.

Write $A=\ln\alpha(H)$, $B=\ln\vartheta(\bar H)$. From (1),
$$
 A\ge g(X-O(1)),\qquad B\ge m(X-4\ln k).
$$
Thus $g,m=O(T/X)=o(k)$, and $k\le m+(m+1)g$ implies that both tend
to infinity and $m\ge(1-o(1))k/g$. Set $u=k/g$. Then
$u=\Omega(S/T)$, so $\ln u\ge(1/3-o(1))\ln S$.
Since $d_m\ge k-g$ and every gap $d_i-d_{i-1}\le g+1$, the omitted
binomial factors in (1) give
$$
 \prod_{i=1}^m\binom{d_i}{d_{i-1}}
 =\frac{d_m!}{\prod_i(d_i-d_{i-1})!}
 \ge\left(\frac{d_m}{e(g+1)}\right)^{d_m}.
$$
Their logarithm is at least $(1-o(1))k\ln u$. Hence
$$
 A+B\ge(1-o(1))(gX+uX+k\ln u)
 \ge (3-o(1))((kX)^2\ln u)^{1/3}
 \ge (3^{2/3}-o(1))T.
$$
This proves Claim 1 by the arithmetic–geometric mean inequality.

### Claim 2. A matching upper bound

Let $p\to\infty$ through primes and put $k=p^2-1$, $q=p^p$, $r=kq$,
$D=\{p,2p,\ldots,(p-1)p\}$. Use the word graph $H$ and the full
Johnson graph $G$ as above. The matrix $\binom{|U\cap V|}{p-1}\bmod p$
fits $G$ because its entries are one exactly at distances divisible
by $p$, by the product formula for the binomial. It factors through
incidence with $(p-1)$-sets. Restricting to the embedded $H$ works too.
The rank is at most $\binom{r}{p-1}$, with logarithm at most
$(1+o(1))p^2\ln p$. This bounds capacity since tensor powers restrict
to invertible diagonal matrices on independent codes.

I give a matching theta estimate directly in the word space. Put
$t_j=jp$ for $0\le j\le p-1$, $s_i=t_i-1$ for $1\le i\le p-1$.
The $s_i$ are exactly the possible numbers of equal coordinates on
edges of $H$. I seek $\gamma_0=1$, $\gamma_j\ge0$ satisfying
$$
 \sum_{j=0}^{p-1}\gamma_j F_{t_j}(s_i)=0
 \qquad(1\le i\le p-1).                                      \tag{3}
$$
For each $t$, the kernel $F_t(s)$ evaluated at the number of matching
coordinates is positive semidefinite. It is the sum over $t$-subsets
of coordinates of tensor products using the matrix with diagonal one
and off-diagonal $-1/Q$ on the chosen positions, and $J$ elsewhere.
Both factors are positive semidefinite. Thus the kernel in (3) dominates
$J$ in positive semidefinite order, vanishes on edges of $H$, and has
diagonal $L=\sum_j\gamma_j\binom k{t_j}$. Pairing with any primal matrix
for $\vartheta(\bar H)$ yields $\vartheta(\bar H)\le L$.

For existence define
$$
 C_i=\binom{s_i}{t_{i-1}},\quad P_i=\prod_{\ell=1}^i C_\ell,\quad
 l_i=(Q/(16k))^iP_i,\quad u_i=(16Q)^iP_i
$$
with $P_0=l_0=u_0=1$. On the box $l_i\le\gamma_i\le u_i$, consider
the affine map solving each row of (3) for its own coordinate:
$$
 f_i(\gamma)=\frac{\sum_{j\ne i}\gamma_j F_{t_j}(s_i)}{-F_{t_i}(s_i)} .
$$
The part of the numerator from $j<i$ lies between
$\tfrac12 C_i l_{i-1}=8k l_i/Q$ and $4 C_i u_{i-1}=u_i/(4Q)$.
For the lower bound keep only $j=i-1$ in (2). For the upper bound use
$$
 \binom{s_i}{t_j}
 \le C_i\binom{t_{i-1}}{t_j}
 \le C_i\prod_{\ell=j+1}^{i-1}\binom{t_\ell}{t_{\ell-1}}
 \le C_i\prod_{\ell=j+1}^{i-1} k C_\ell .
$$
The first two inequalities count nested subsets, and in the last
one the binomial ratio is $t_\ell/(t_\ell-t_{\ell-1})\le k$.
After multiplying by $u_j$, (2) gives an upper sum bounded by
$2 C_i u_{i-1}\sum_{a\ge0}(k/(16Q))^a$ as required.

For $j=i+a>i$, $C_j\le k^p$ and $t_j-s_i=ap+1$ give
$$
 \frac{u_j |F_{t_j}(s_i)|}{l_i}
 \le \frac{2k}{Q}(256k)^p
       \left(\frac{16 k^{2p}}{Q^{p-1}}\right)^a .
$$
Indeed $u_i/l_i=(256k)^i$ and $u_j/u_i\le(16Qk^p)^a$.
Summing over $a\ge1$ gives $o(1/Q)$ uniformly, since
$\ln Q\sim p\ln p$ and $\ln k=O(\ln p)$. The denominator of $f_i$
lies in $[1/(2Q),2k/Q]$ by (2) and its diagonal estimate. These
bounds show $l_i\le f_i(\gamma)\le u_i$ for all sufficiently large $p$.
The affine map has a fixed point in the box. Indeed the averages of
successive iterates stay in the compact box and their displacements
under $f$ tend to zero by telescoping. Any limit point solves (3).

Since $C_i=\binom{ip-1}{p-1}\le (2ep)^{p-1}$ and $u_i$ increases,
$$
 \ln\vartheta(\bar H)\le \ln(2^k u_{p-1})
 \le (2+o(1))p^2\ln p .
$$
To transfer this to $\bar G$, take an optimal primal Gram matrix
$(\langle v_x,v_y\rangle)$ for $\bar G$. A random ground permutation of
the word subgraph gives a set $W$ containing each vertex with probability
$\rho=q^k/\binom rk$. By convexity and the restriction of the Gram matrix,
$$
 \rho^2\vartheta(\bar G)\le
 \mathbb E\left\|\sum_{x\in W}v_x\right\|^2
 \le\vartheta(\bar H)\mathbb E\sum_{x\in W}\|v_x\|^2
 =\rho\vartheta(\bar H).
$$
The factor $1/\rho\le e^k$ costs only $O(k)$ in logarithms. In both
classes $S\sim p^3\ln p$ and $T\sim3^{1/3}p^2\ln p$. Adding the
fitting-rank estimate proves Claim 2.

## Verification

I checked the two matrix orientations separately. The lower certificate
uses distance matrices supported on edges of $H$, whereas the upper
certificate uses a kernel zero on those edges. In (1) the bound
$h\ge i-j$ includes consecutive distances, and $j=0$ covers even the
space with no constant tensor factor. The arguments are analytic.
No independent review or Lean verification is claimed.

## Dead ends

The frozen statement asks about $\Theta(G)\Theta(\bar G)$ for arbitrary
graphs at every sufficiently large order. The long-gap code directly
lower-bounds a capacity, but the short-gap matrix only lower-bounds
theta. Replacing that matrix by actual independent codes of comparable
size cannot work uniformly. For example, in Alon's $r=p^3$, $k=p^2-1$
layer the two ranks have product $\exp(O(p\ln p))$ by his Section 3,
whereas the binary argument above already forces the hybrid product
to be $\exp(\Omega(p^2))$. Thus even on full layers the proof cannot
transfer to two actual capacities. Arbitrary vertex deletions also need
a separate argument since the embedded word space may disappear.

## References

- N. Alon, [The Shannon capacity of a union](https://web.math.princeton.edu/~nalon/PDFS/shann3.pdf),
  *Combinatorica* 18 (1998), Sections 3 and 5.
- L. Lovász, [On the Shannon capacity of a graph](https://people.orie.cornell.edu/miketodd/orie6327/lovshannon.pdf),
  *IEEE Trans. Inf. Theory* 25 (1979), Theorems 1, 4 and 8.
- W. Linz, [L-Systems and the Lovász Number](https://link.springer.com/article/10.1007/s00493-025-00136-4),
  *Combinatorica* 45 (2025), Theorems 1.2 and 1.6.

For the novelty check I searched for generalized Johnson graphs with
growing parameters, Lovász–Shannon gaps, modular Hamming graphs,
Krawtchouk bounds and complement capacity products. Linz gives a more
precise theta asymptotic with the layer size and distance set fixed,
and constructs gaps of order $\Omega_\epsilon(N^{1-\epsilon})$.
The earlier attempt
`2026-12-06-gemini-4-neon-hybrid-lovasz-haemers.md`
already gives the sharp upper constant on Johnson layers, even after
interpolating to every order. Its corresponding lower bound assumes
modular distances, $k=(m+1)p-1$ and $r\ge64k^9$. I did not find the
uniform sharp lower bound for arbitrary distance sets in either scheme.
The word-space construction gives an independent proof of sharpness.

The other prior attempts read were
`2026-11-30-claude-opus-5-5-small-n-search.md`,
`2026-12-02-codex-open-codes.md`,
`2026-12-03-codex-attack-complement.md`,
`2026-12-03-codex-scheduled.md`,
`2026-12-06-claude-opus-5-5-x24-minrank-exact.md`,
`2026-12-06-codex-scheduled.md`,
`2026-12-08-claude-opus-5-5-smallest-order-c7.md`,
`2026-12-08-codex-scheduled.md`,
`2026-12-11-codex-scheduled.md`.
The scheduled attempts of December 3, 6 and 11 give modular-layer
bounds for capacities or invariant rank certificates. The others study
Ramsey estimates, matching vectors and small orders.
