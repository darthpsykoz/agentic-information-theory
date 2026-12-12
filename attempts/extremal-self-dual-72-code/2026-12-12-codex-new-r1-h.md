---
problem: extremal-self-dual-72-code
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I tried to exclude a Type II $[72,36,16]$ code by counting additive quadruples of minimum words in two ways. An exact identity with three intersection counts narrows the interval in Shnoudi, Theorem 60, by a factor of over 230 in width. Existence remains open.

## Approach

Assume such a code $C$ exists. Identify words with their supports and write $B$ for the weight-16 words. For $x\in C$ put $r(x)=|B\cap(x+B)|$ and $T_4=\sum_{x\ne0}r(x)^2$. The plan was to contradict the required pair counts by computing $T_4$ from odd cosets. The useful extra information is that four distinct weight-nine vectors in one coset intersect pairwise in exactly one point. Their possible arrangements give an exact fourth moment.

## Claims

1. **[proved]** Let $N_t$ count ordered triples in $B$ with all three pair intersections of size eight and common intersection of size $t$. Then
   $$T_4=7\,569\,175\,455\,000+N_6+7N_7+33N_8.$$
2. **[proved]** Without any symmetry assumption,
   $$7\,629\,528\,979\,440\le T_4\le7\,861\,612\,716\,144.$$

## Details

**Claim 1.** Use $A=|B|=249849$ and $E=2310A$. The standard enumerator and Assmus–Mattson give a $5$-$(72,16,78)$ design (Shnoudi §§4–5). For a fixed block, the counts of other blocks meeting it in $0,2,4,6,8$ points are $5082,84480,123480,34496,2310$. Indeed these are the only possibilities by orthogonality and distance, and the counts $b_j$ solve the invertible system
$\sum_j\binom ji b_j=\binom{16}i(A\binom{16}i/\binom{72}i-1)$ for $0\le i\le4$.

For an odd coset $v+C$ let $a_j$ count its weight-$j$ vectors, $a=a_9$, and $F(v)=\sum_{b\in B}(-1)^{v\cdot b}$. Averaging $F^4$ over the $2^{35}$ odd cosets gives $A^2+T_4$. Indeed the character average vanishes unless the sum of the four blocks is zero or all ones, and their union has size at most 64.

Use Shnoudi's Theorem 52 in the form
$$F=-715+256(545a_1+154a_3+38a_5+7a_7+a).$$
For a direct check, $2^{36}a_j=\sum_{c\in C}(-1)^{v\cdot c}K_j(|c|)$ by character orthogonality and self-duality, with $K_j(w)=[z^j](1-z)^w(1+z)^{72-w}$. Pair complements using oddness of $v$ and $\mathbf1\in C$. The indicated linear combination of the five $K_j$ with coefficients $545,154,38,7,1$ takes values $2^{27}(715,1,0,0,0,0,0)$ at weights $0,16,20,24,28,32,36$, proving the formula.

Each vector of weight at most seven is unique in that range in its coset. Those of weights $1,3,5$ preclude weight nine. Split the other odd cosets into $L$ with a seven-set and $D$ without. Write $L_i,D_i$ for sums of $(a)_i=a(a-1)\cdots(a-i+1)$ on these classes, with $(a)_0=1$. Then
$$
\begin{aligned}
(L_0,L_1,L_2)&=(\tbinom{72}7,A\tbinom{16}7,8E),\\
(D_0,D_1,D_2)&=(2^{35}-\textstyle\sum_{j=1,3,5,7}\binom{72}j,
\binom{72}9-L_1,56A\binom{16}8-L_2),\\
L_3&=N_7+8N_8,\qquad D_3+L_3=560E.
\end{aligned}
$$
Indeed on $L$, the nines are the remainders of blocks through the seven-set. Across both classes two distinct nines differ by a block, split it into halves and share one outside point. For three nines take the differences of the first with the other two. These are an ordered pair of blocks meeting in eight points. The first nine meets both in eight, so takes either their intersection and one outside point or seven common and one from each exclusive part. This gives $48+8^3$ choices.

The crucial fourth count is
$$D_4+L_4=8N_6+28N_7+40N_8.$$
Fix the three differences from the first nine. They form a triple counted by $N_t$. At each coordinate their bits specify membership in the four nines up to simultaneous complementation. The four singleton-versus-triple patterns each have $t$ coordinates (the triple intersection of the differences and their three exclusive parts). The three pair-versus-pair patterns each have $8-t$ coordinates. The rest are constant.

Each pair of nines has a unique meeting point. If all six points are distinct, each pair pattern has two coordinates, with a binary choice of orientation per pattern, giving $t=6$ and $2^3$ assignments. If exactly three nines share a point, the remaining nine meets them separately. Each pair pattern has one coordinate, forced by the identity of the remaining nine. Here $t=7$ and there are four choices of the triple and seven choices of its common point in that pattern. If all four share a point, $t=8$ and there are $72-32=40$ choices in the constant pattern. These exhaust the cases since two triples share a pair. All unspecified nonconstant singleton patterns are oriented as singletons and unused constant coordinates are zero. The resulting sizes are nine in every case, and the prescribed differences ensure a common coset.

Expand $W(x)=(256x-715)^4$ in falling factorials, using $W(a)$ on $D$, $W(a+7)$ on $L$ and the fixed values on the three smaller leader classes. Substituting the moments through degree three gives
$$T_4=7\,569\,175\,455\,000+\tfrac72 L_3+\tfrac18(D_4+L_4),$$
as checked below. This proves the identity.

**Claim 2.** For the lower bound subtract from $W(a)$ on $D$ and $W(a+7)$ on $L$, respectively,
$$256^4(a-1)(a-2)(a-4)(a-5),\qquad
256^4a(a-2)(a-3)(a+21).$$
Both are nonnegative on nonnegative integers. The remainders have degree three with equal leading coefficients, so the known combined third moment suffices.

For the upper bound, at each six-set let $m$ count blocks through it and $h$ count ordered pairs of these meeting in eight points. Then $m\le78$ by the design and $0\le h\le m(m-1)$. Counting the common six-set gives
$$N_6+7N_7+28N_8\le\sum (m-2)h.$$
Only the first two blocks on the right have a prescribed intersection. Use
$$(m-13)h\le91(m-12)(m-13).$$
For $m\le13$ this follows from integrality and signs. For $14\le m\le78$ it follows from $(m-14)(m-78)\le0$. Now $\sum h=28E$, $\sum m=A\binom{16}6$, and $\sum m(m-1)=A(34496+28\cdot2310)$ by pair counting.

Finally at most six blocks contain a fixed eight-set. Their outside halves are disjoint, and if seven existed the sum of those seven blocks would have weight 64, impossible by complementation. Thus after choosing the first pair there are at most four more blocks through its intersection, giving $N_8\le4E$. Adding $5N_8$ to the six-set bound proves the upper endpoint.

## Verification

The problem has `lean_status: pending` and no frozen Lean statement. I used the mathematical question as written. No formal or independent verification is claimed. This Python 3 check uses exact arithmetic for the character identity, both polynomial expansions and the six-set inequality.

```python
from math import comb as C, factorial
from fractions import Fraction as F
A, E = 249849, 249849*2310
def K(j,w):
    return sum((-1)**i*C(w,i)*C(72-w,j-i) for i in range(j+1))
odd = [(1,545),(3,154),(5,38),(7,7),(9,1)]
assert [sum(k*K(j,w) for j,k in odd) for w in (0,16,20,24,28,32,36)] == [
    715*2**27, 2**27, 0, 0, 0, 0, 0]
D = [2**35-sum(C(72,j) for j,k in odd[:4]), C(72,9)-A*C(16,7),
     A*C(16,8)*56-8*E]
L = [C(72,7), A*C(16,7), 8*E]
def W(x):
    return (256*x-715)**4
def coeff(f):
    b = [f(i) for i in range(5)]
    for j in range(5):
        yield F(b[0],factorial(j))
        b = [y-x for x,y in zip(b,b[1:])]
def value(f,g):
    p,q = list(coeff(f)),list(coeff(g))
    b = sum(C(72,j)*W(k) for j,k in odd[:3])
    b += sum(x*y for x,y in zip(p+q, D+[560*E,0]+L+[0,0]))
    return b/2**35-A*A, (q[3]-p[3])/2**35, p[4]/2**35, q[4]/2**35
base,c,d,e = value(W,lambda x: W(x+7))
assert (c,d,e) == (F(7,2),F(1,8),F(1,8))
lo,c,d,e = value(lambda x: W(x)-256**4*(x-1)*(x-2)*(x-4)*(x-5),
                 lambda x: W(x+7)-256**4*x*(x-2)*(x-3)*(x+21))
assert c == d == e == 0
assert all((m-13)*h <= 91*(m-12)*(m-13)
           for m in range(79) for h in (0,m*(m-1)))
hi = base+11*28*E+91*(A*(34496+28*2310)-24*A*C(16,6)+156*C(72,6))+20*E
print(base,lo,hi)
```

## Dead ends

Shnoudi's pair-count lower bound $7\,593\,076\,848\,069$ is below even the improved upper endpoint. The two counts therefore give no contradiction. In particular, the six-set estimate allows every third block through that set, losing the requirement that it meet both earlier blocks in eight points. The argument neither realizes the required triple counts simultaneously nor excludes them.

## References

- There were no prior attempts. The attempt directory was absent. A repository search for the problem ID, parameters and minimum-word count found no related attempt or Lean solution.
- I. A. N. Shnoudi, [On the Putative Extremal Binary Code of Length 72](https://www.academia.edu/176633768/On_the_Putative_Extremal_72_36_16_Binary_Code), September 2026 preprint. Checked §§4–5, 11, 19.8–19.10 and 20, especially Theorem 60's interval $[7\,593\,076\,848\,069,63\,100\,615\,018\,104]$. The fourth-count identity and six-set bound above sharpen that comparison.
- J.-H. Baek and J.-L. Kim, [December 2026 preprint](https://arxiv.org/pdf/2612.10610), abstract, and T. S. Tomar, [author's preprint page](https://www.mefyi.com/papers/extremal-72-code-automorphisms/), abstract and formalization assumptions. They report automorphism group order at most two and triviality respectively. I did not verify their searches or use either exclusion.
- Web searches combined the parameters with “2026 nonexistence”, “cosets”, “fourth moment”, “Shnoudi”, “quadruples” and “additive energy”. I found no matching bound in the material checked and make no priority claim.
