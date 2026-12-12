---
problem: witsenhausen-counterexample
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I obtain $J^*(0.2,5)>0.1432$ by a finite integer certificate, improving the problem file's $0.03708$. The exact nonlinear optimum and an attaining policy remain open.

## Approach

Write $f(x)=x+U_1(x)$ for the transmitted state. For a fixed law of $f(X_0)$ the MMSE is fixed and increasing rearrangement minimizes the quadratic transport cost (Wu–Verdú). Thus we can restrict to nondecreasing $f$ for finite-cost policies. I tried to optimize the full posterior variance on ordered inputs. Its dependence on all levels obstructs a nearest-neighbor recursion, but projecting the decoder separately onto each consecutive interval gives an additive lower bound. The same displacement must serve both adjacent intervals.

## Claims

1. **[proved]** On any finite ordered chain of transmitted levels the unnormalized estimation risk dominates the sum of the binary Bayes risks of all consecutive pairs, with their original weights.
2. **[proved]** For the scalar Gaussian problem without policy restrictions, $J^*(1/5,5)\ge 898340957203/6273140750000>0.1432$ (finite computation below).
3. **[proved]** At these parameters even the optimized equal-probability binary mixture bound of Wu–Verdú, Theorem 4, is at most $0.1156$. Grover–Wagner–Sahai's Corollary 1 alone gives a cost lower bound of at most $0.04$.

## Details

**Claim 1.** Fix observation $y$, decoder output $v$, ordered levels $s_i$, and weights $w_i>0$. For edge $i$ project $v$ onto $[s_i,s_{i+1}]$. At each interior vertex only one of the two projections can differ from $s_i$, and its distance is at most $|v-s_i|$. Hence summing projected endpoint losses with factors $w_i\phi(y-s_i)$ does not overcharge any vertex ($\phi$ is standard normal density). Minimize separately on each edge and integrate. Ties cost zero on that edge.

For weights $a,b$ and gap $t\ge0$, the edge cost is $\int t^2 AB/(A+B)\,dy$ with $A=a\phi(y+t/2), B=b\phi(y-t/2)$ after centering. Thus
$$
L(a,b,t)=\sqrt{ab}\,\frac{t^2}{2} e^{-t^2/8}
 E\,\operatorname{sech}(tZ/2+\lambda),\qquad \lambda=\tfrac12\log(b/a).
$$
This is increasing in each weight (weakly), homogeneous and concave in the weights by minimization of linear losses.

**Claim 2.** Set $d=4.08$. Integrate over $r\in[-d/2,d/2]$ and sum over $x_i=r+id$, $-5\le i\le5$, ignoring the nonnegative tails. Use $w_i=e^{-x_i^2/50}$ and divide the integral by $5\sqrt{2\pi}$. For each $r$, write $u_i=f(x_i)-x_i$. Claim 1 bounds the unnormalized cost below by
$$
T(w,u)=\sum_i w_i u_i^2/25+\sum_i L(w_i,w_{i+1},d+u_{i+1}-u_i).
$$

*Rounding.* With $h=1/100$ replace all $u_i$ by $h\lfloor u_i/h+V\rfloor$ using the same uniform $V\in[0,1)$. Each displacement and each gap rounds unbiasedly to its two surrounding grid points with variance at most $h^2/4$, preserving order since $d/h$ is integral. Uniformly in $\lambda$,
$$
L_{tt}/\sqrt{ab}\le e^{-t^2/8}(1+t+t^4/16+t^2/4)<6 .
$$
Indeed for $g=e^{-t^2/8}\operatorname{sech}(tZ/2+\lambda)$, $g'\le g|Z|/2$ and $g''\le g(t/4+|Z|/2)^2$. Differentiate $t^2g/2$ under the expectation (locally dominated by a quadratic in $Z$), use $(p+q)^2\le2(p^2+q^2)$ and bound the four terms by $1,2/\sqrt e,16/e^2,2/e$ respectively. Taylor's inequality and $\sum\sqrt{w_iw_{i+1}}\le\sum w_i$ therefore charge at most $(1/100+6/8)h^2\sum w_i$ in expected excess. After integration the deduction is at most $0.76h^2$.

*Residues.* For mesh $q=0.06$, let $R$ randomly round $r$ to the surrounding mesh endpoints with mean $r$. Then
$$
E w_i(R)\le w_i(r) E e^{-x_i(R-r)/25}\le (1+q^2/4) w_i(r)
$$
by $|x_i|<25$, $e^z\le1+z+z^2$ for $|z|\le1$ and the variance bound. For each fixed rounded displacement vector, monotonicity, homogeneity and concavity give $T(w(r),u)\ge E T(w(R),u)/(1+q^2/4)$. Minimize independently at endpoints. Integration now gives trapezoid weights exactly. Reflection reverses the chain and negates displacements, so only half the mesh is needed.

*Edge table.* Average the two signs of $Z$ in $L$. Writing $x=t|Z|/2$ and $\rho=(a-b)/(a+b)$ replaces $\sqrt{ab}\operatorname{sech}(tZ/2+\lambda)$ in expectation by
$$
\frac{2ab}{a+b}\frac{\operatorname{sech} x}{1-\rho^2\tanh^2 x}.
$$
Keep geometric terms $m=0,1,2$ and use $\tanh^2 x\ge x^2/(1+x^2)$ since $\sinh x\ge x$. On $|Z|\in[0,5]$ use right endpoints for the decreasing Gaussian and sech factors and left endpoints for the increasing powers. Drop the tail and gaps above 10 from the edge cost. Use $\sqrt{2\pi}<2.507$ throughout ($\pi<3.142$).

*Recursion.* Units are $1/S$ for weights and costs. Round weights down before evaluating $L$. Each step minimizes previous cost plus edge over predecessors and adds the new vertex cost. The last state merges all $|u|>5.5$, charges only $5.5^2$ before weighting and drops incident edges and order constraints. This relaxes every overflow path. Negative ordinary gaps receive 100, which cannot affect a valid path's cost. All fixed-point divisions round down. The exponential routine uses $(1-z/2^{30})^{2^{30}}\le e^{-z}$ with nonnegative base. For $r'=e^{-x}$, $2r'/(1+r'^2)$ increases on $[0,1]$, justifying downward rounding in the sech recurrence.

Let $z_j$ be the integer minimum returned at residue $jq$. By symmetry $A=2z_0+4\sum_{j=1}^{33}z_j+2z_{34}$ is twice the full trapezoid sum before scaling. Combining the bounds gives
$$
J^*\ge\frac{qA}{2S\cdot5\cdot2.507(1+q^2/4)}-0.76h^2.
$$

~~~python
import numpy as np

S, F, N, D, M, B = 10**8, 10**18, 100, 408, 550, 1000
def decay(p,q):
    a = F - (p*F + (q<<30)-1)//(q<<30)
    for _ in range(30):
        a = a*a//F
    return a

g = [decay(j*j,2*B*B) for j in range(1,5*B+1)]
def kernel(i):
    if i > 10*N:
        return [0]*3
    a = decay(i,2*N*B)
    r, total = F, [0,0,0]
    for j,v in enumerate(g,1):
        X = (i*(j-1))**2
        r = r*a//F
        val = 2*r*v*F//(F*F+r*r)
        # tanh(x)^2 lower via sinh(x)>=x
        for m in range(3):
            total[m] += val
            val = val*X//(X+(2*N*B)**2)
    return [(S*i*i*decay(i*i,8*N*N)*s*1000
            // (N*N*F*F*B*2507)) for s in total]

h = np.array([kernel(i) for i in range(D+2*M+1)], dtype=np.int64)
u = np.arange(-M,M+1, dtype=np.int64)
t = D+u[None,:]-u[:,None]
H = np.zeros((len(u)+1,len(u)+1,3), dtype=np.int64)
H[:-1,:-1] = h[t.clip(0)]
sq = np.append(u*u,M*M)

def chain(j):
    w = [S*decay((D*i+j)**2,50*N*N)//F for i in range(-5,6)]
    v = w[0]*sq//(25*N*N)
    for a,b in zip(w,w[1:]):
        c = 2*a*b//(a+b)
        coef = []
        for _ in range(3):
            coef.append(c)
            c = c*(a-b)**2//(a+b)**2
        edge = H@np.array(coef)//S
        edge[:-1,:-1][t<0] = 100*S
        v = (v[:,None]+edge).min(axis=0) + b*sq//(25*N*N)
    return int(v.min())

C = 68
z = [chain(j*D//C) for j in range(C//2+1)]
A = sum(z)*4-2*z[0]-2*z[-1]
from fractions import Fraction as R
q = R(D,N*C)
lower = q*A/(2*S*5*R(2507,1000)*(1+q*q/4))-R(76,100*N*N)
assert lower > R(1432,10000)
print(A,lower)
~~~

**Claim 3.** For a binary source of separation $s$, map symmetrically about its midpoint to separation $t$. The cost is $(s-t)^2/100+L(1/2,1/2,t)$. For $s\le3.4$ choose $t=0$. Otherwise choose $t=\max(6,s)$. Bounding the Gaussian density by its maximum and using $\int_{\mathbb R}\operatorname{sech} z\,dz=\pi$ gives $L\le t\sqrt{2\pi}e^{-t^2/8}/4$, decreasing as a bound for $t\ge6$. Thus the latter cost is at most $2.6^2/100+6(2.507)/(4\cdot89)<0.1156$ ($e^{4.5}>89$ by Taylor expansion). Averaging cannot exceed this uniform cap of $0.1156$. In Grover–Wagner–Sahai (3), take power $P=1$ and covariance zero. For every $\gamma$, $25(1-\gamma)^2+\gamma^2\ge25/26>25/27$, so the positive part vanishes and the outer cost infimum is at most $1/25$.

## Verification

First attempt. The problem is open with **lean_status pending**. There is no frozen statement for this problem, so I checked the written scalar model only. No Lean verification or independent review.

Python 3 with NumPy 2.4.4 returned $A=5992118106$ and the fraction in Claim 2. The kernel and coefficients use Python integers. Each kernel entry is at most $2S$ by $t^2 e^{-t^2/8}/2\le4/e$ and the Gaussian integral, and each coefficient at most $S$. Thus the signed 64-bit dot products are at most $6S^2$, vertex products at most $SM^2$, and even 11 stages of penalties fit. I checked the shared-vertex inequality on both sides of a level, the common rounding at zero gaps, and opposite endpoint choices for the decreasing and increasing integrand factors. The certificate establishes only a lower bound.

## Dead ends

The full posterior sum of squares contains nonadjacent interactions. For example, three equal likelihood weights at levels $0,1,2$ give minimum sum $2$ while the two adjacent minima sum to $1$. The edge relaxation loses this difference and also lets different residues choose incompatible policies. Refining arithmetic alone cannot restore these terms. Claim 3 explains why optimizing a single binary coupling also stalls.

## References

- No prior filenames in this problem directory. The cross-reference in `attempts/dirty-paper-wiretap-channel/2026-12-12-codex-new-r1-f.md` concerns estimation after input modification. The Lean Witsenhausen rate files address zero-error coding.
- Wu and Verdú, [CDC 2011](https://skoge.folk.ntnu.no/prost/proceedings/cdc-ecc-2011/data/papers/1145.pdf), transport formulation and (40)–(42), the closest binary comparison.
- Grover, Wagner and Sahai, [Information embedding and the triple role of control](https://arxiv.org/pdf/1306.5018), Corollary 1, (3). Grover, Park and Sahai, [finite-dimensional preprint](https://arxiv.org/pdf/1003.0514), Theorem 3, (7). I did not optimize the latter bound.
- Karlsson et al., [ACC 2011](https://skoge.folk.ntnu.no/prost/proceedings/acc11/data/papers/0167.pdf), Tables I–II report $0.16692462$. I did not verify the slightly smaller figure in the problem file.
- Recent checks included Zhu's [transport preprint](https://arxiv.org/pdf/2609.18992), (1.9) and finite-support convergence, and Lu and Li's [v2](https://arxiv.org/pdf/2610.25853v2), linear optimality and §3.4. Web searches combined “Witsenhausen” with “scalar lower bound”, “2026 benchmark”, “binary genie”, “Ziv Zakai”, “dynamic programming” and “0.1669”. I found no matching overlapping-chain certificate in the material checked. I claim improvement over the stated benchmark and the specific comparisons above, without claiming priority.
