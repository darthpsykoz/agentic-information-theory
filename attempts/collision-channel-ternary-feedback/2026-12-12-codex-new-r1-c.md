---
problem: collision-channel-ternary-feedback
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain a 0.4879 ceiling for degenerate intersection algorithms, compared with 0.5 in Panwar–Towsley–Wolf, and a penalty bound for arbitrary protocols in terms of the frequency of crossing queries. The unrestricted capacity and both catalog endpoints remain unresolved.

## Approach

Represent arrivals and their independent private random tapes by a marked Poisson process. A query is the measurable set of types that would transmit given the public history if still pending. Use intensity as volume, remove cleared regions, and ignore null sets. Two sets cross if they overlap and neither contains the other, all modulo null sets.

I tried to bound expected successes plus the change in a nonnegative potential by a constant per query. Arbitrary intersections spoil the simple posterior description. For noncrossing queries one extra state suffices even when a known nonempty set is enlarged repeatedly. To handle exceptions I charge for exposing at most two packets, irrespective of how many sets a query crosses.

## Claims

1. **[proved]** From empty start, expected successes through slot $n$ are at most $rn$, $r=0.4879$, for the component rules below. These include the Poisson degenerate intersection rule of Panwar–Towsley–Wolf (a query cannot cross a busy set), including nonnested enlargements.
2. **[proved]** For any CRA, let $M_n$ count slots through $n$ whose query crosses at least one past collision set, comparing both after deleting all earlier idle and success regions. Then expected successes are at most $rn+2.2177\,\mathbb E M_n$. Thus a stable rate $\lambda>r$ requires $\liminf_n\mathbb E M_n/n\ge(\lambda-r)/2.2177$. This public count can include obsolete constraints.

## Details

**Claim 1.** Write $p=1-e^{-x}$ for the nonempty probability at volume $x$, $u=1-p$, $v(p)=xe^{-x}$, and $w=p+u q$ for the union of independent regions with parameters $p,q$. Set $d=0.0007$, $K=1-r+d$. Use independent components with the following conditioning and potential numerators. Divide each numerator by the event probability in its row and add across components. Fresh Poisson space has zero potential.

| State | Conditioning | Probability | Numerator |
|---|---|---|---|
| $S(A)$ | at least one in $A$ | $p$ | $s(p)$ |
| $C(A)$ | at least two in $A$ | $p-v(p)$ | $c(p)$ |
| $D(A,B)$ | at least one in $A$, at least two in disjoint union $A\cup B$ | $p-v(p)+v(p)q$ | $c(p)+v(p)(Kq+s(q))$ |

Only positive-probability states are used. The nonnegative polynomials $c,s$ are given in Verification. With arguments indicated by subscripts, they satisfy on the unit square
$$
\begin{aligned}
v_p+c_p&\le r,\\
c_p+v_p+u s_q&\le s_w+rw,\\
c_p+u c_q+v_p(q+s_q)&\le c_w+r(w-v_w),\\
c_p+(1+d)v_p-rp&\le s_p\le c_p+K v_p,\\
s_p&\le rp+du,\\
s_w&\le s_p+u s_q\le s_w+rp+duq.
\end{aligned}
$$

Require the query to be disjoint from, contained in, or contain each of the displayed component supports (both $A$ and $A\cup B$ for $D$). They are all busy given the actual history. A query containing two full components or a guaranteed collision just wastes a slot. The other possibilities follow. In each case the charge is expected success plus expected change in potential.

- Query fresh space, or a subset with parameter $p$ of an $S$ or $C$ with remainder parameter $q$. Collision leaves $C$ on the tested part and frees the rest. Idle retains the prior requirement on the remainder. Success frees the remainder except for $C$, where it leaves $S$. Poisson independence gives exactly the first three inequalities for charge at most $r$.
- Query all of $S(A)$ plus fresh $B$. Success clears both, collision creates $D(A,B)$. The unnormalized success plus future potential is $v_p(1-q)+c_p+v_p(Kq+s_q)\le c_p+(1+d)v_p$ by the fifth inequality. The fourth now pays for the slot.
- For $D$, analyze the two disjoint cases $C(A)$ with fresh $B$, and exactly one in $A$ with $S(B)$. The latter singleton has virtual value $K$. This decomposition gives exactly the table numerator. No case information is passed to the protocol.
  - Testing within $A$ costs at most $r$ in either case, since hitting the singleton costs $1-K$ and missing it leaves its value unchanged. Idle shrinks $A$ and preserves the decomposition. Collision leaves just $C$ on the tested part. Success leaves $S$ on the untested union. For remaining $A$ parameter $z$, merging costs no extra by $s_{z+(1-z)q}\le s_z+(1-z)s_q$ (the two cases are remainder nonempty, or empty with $B$ nonempty).
  - Testing within $B$ is a fresh or $S$ test respectively. Idle shrinks $B$. Either positive result leaves $S(A)$ independent of any new collision component on the test. Merging costs no extra by $s_p\le c_p+Kv_p$.
  - Testing all $A$ plus part of $B$ always collides in the first case, leaving that case unchanged. In the singleton case write $a,b$ for tested and remaining parameters in $B$. A positive test there keeps the singleton and $S$ on the tested part, freeing the rest. An empty test delivers the singleton and leaves $S$ on the remainder. The charge bound is precisely $s_a+(1-a)s_b\le s_{a+(1-a)b}+ra+d(1-a)b$. On collision the two cases recombine as $D$ with the smaller tested part as second region.

These updates also prove posterior closure by induction, with unused fresh space pooled freely. Empty second regions reduce $D$ to $C$. Thus the rule needs only supports actually retained by these updates. Telescoping proves the bound.

**Claim 2.** Use a private simulation for the analysis. Once a packet's location is exposed, credit one delivery immediately and simulate its future transmissions until real departure. Query only the remaining unknown process, combining its capped count with known transmissions to generate the original feedback. On ordinary slots use Claim 1, exposing the location on an unknown singleton result even if a known transmission blocks delivery. This adds no information about the remainder. Every actual departure has been credited by its departure slot.

Each retained support is a previous collision query restricted to the still unexplored domain, by the updates above (a successful test in $A$ of $D$ retains the outer support). This domain excludes all public idle and success regions. Restriction preserves noncrossing. Hence only slots counted by $M_n$ can require the following exception.

Scan the unknown query one component part at a time, separating $A,B$ in $D$, in volume order within each part. Stop at two points or exhaustion. Remove the scanned portion and credit each found point. Independent increments give the remaining conditioning by subtracting the found point from each requirement containing it. Thus $C$ becomes $S$, $S$ becomes fresh, and $D$ becomes $S$ on the remaining union for an $A$ hit or on $A$ for a $B$ hit. Empty scans just shrink supports. This preserves the collision-witness property.

Here is the cost of scanning up to the first hit in a part. For numerator $f$ let $Hf=f+(1-p)f'$ in that part's parameter. Verification gives
$$
Hc\ge s,\qquad Hs\ge0,\qquad Hs+K(1-p)\ge0.16.
$$
After scanning empty volume $t$, the unnormalized surviving potential is $e^{-t}f$ evaluated at the remaining volume, with derivative $-e^{-t}Hf$. The first-point density times residual potential is $e^{-t}$ times the new numerator, by the exponential waiting law, all before division by the initial conditioning probability. For $C,S$, the new numerators are $s,0$, respectively. Fresh space contributes zero. For $D$ scanning $A$, the negative derivative coefficient is $Hc_p+u(Kq+s_q)\ge s_w$ by subadditivity. For $D$ scanning $B$ it is
$$
c_p+v_p(K(1-q)+Hs_q)\ge c_p+0.16v_p\ge s_p-0.3528p.
$$
Here the hit density before normalization is $e^{-t}p$ since $A$ must be nonempty. Integrating, expected potential increase is at most $0.3528$ times hit probability. Summing conditionally over scans gives charge at most $2(1+0.3528)$ per exceptional slot. Subtracting the ordinary allowance gives Claim 2. The rate consequence uses expected departures $\lambda n-o(n)$ under finite mean delay (bounded mean backlog suffices).

## Verification

The problem has `lean_status: pending` and no frozen Lean statement. This is a paper argument for the stated Poisson model. I checked the zero-volume limits, both possible locations of a hit in $D$, and the certificate below. No independent review.

Run with Python 3 and NumPy, assertions enabled. Arrays A and B are Bernstein coefficients of $c,s$ divided by $10^9$ when used. The code uses Python integers with common scale $D$. For $v$ use the upper polynomial $V=p-\sum_{i=2}^N p^i/[i(i-1)]$ and lower $V-p^{N+1}/N$ by the telescoping tail. For $v_w$ use $(1-q)v_p+u v_q$. All substitutions weaken the inequalities. `bern` converts powers to Bernstein coefficients up to positive scale, and `half` bisects by de Casteljau subdivision. Nonnegative coefficients certify the entire box. For the third inequality split into $(p,q)=(t,tz)$ and its transpose and cancel $t^2$. Output was `OK`.

```python
from math import comb, lcm
import numpy as np
A=[0,0,5968488,18082285,36711217,60348236,95326867,117436762,186608905,159579628,168835794]
B=[0,51280000,97410444,137502650,168266466,186593609,223835469,130759575,149337031,167888866,168822983]
N=22
D=lcm(10**9,*range(1,N+1))
r,d=D*487900//1000000,D*700//1000000
def power(a):
 n=len(a)-1
 return [D//10**9*comb(n,j)*sum((-1)**(j-i)*comb(j,i)*a[i]
         for i in range(j+1)) for j in range(n+1)]
def vec(a):
 return np.array(a+[0]*(N+1-len(a)),dtype=object)
def join(a):
 z=np.zeros((N+1,N+1),dtype=object)
 for k,v in enumerate(power(a)):
  for i in range(k+1):
   for j in range(k-i,k+1):
    z[i,j]+=v*comb(k,i)*comb(i,k-j)*(-1)**(i+j-k)
 return z
def bern(n):
 L=lcm(*(comb(n,i) for i in range(n+1)))
 return np.array([[comb(j,i)*L//comb(n,i) for i in range(n+1)]
                  for j in range(n+1)],dtype=object)
def half(a):
 return np.array([[comb(j,i)<<(len(a)-1-j) for i in range(len(a))]
                  for j in range(len(a))],dtype=object)@a
def check(a,h=0):
 if a.min()>=0:return
 assert h<32 and min(a[0,0],a[-1,0],a[0,-1],a[-1,-1])>=0
 if a.shape[0]==1:a=a.T
 check(half(a).T,h+1)
 check(half(a[::-1])[::-1].T,h+1)
def test(a):
 a=np.asarray(a,dtype=object).reshape(-1,N+1)
 check(bern(len(a)-1)@a@bern(N).T)
c,s=vec(power(A)),vec(power(B))
v=vec([0,D]+[-(D//(i*(i-1))) for i in range(2,N+1)])
e,p,u=vec([1]),vec([0,1]),vec([1,-1])
o=np.outer
w=o(p,e)+o(u,p)
test(r*e-v-c)
test(o(s,e)+o(u,s)-join(B))
low=list(D*(c-s)+(D-r+d)*v)+[-(D-r+d)*(D//N)]
check((bern(N+1)@low)[:,None])
test(D*(s-c+r*p)-(D+d)*v)
test(r*p+d*u-s)
test(join(B)-o(c+v,e)-o(u,s)+r*w)
test(join(B)-o(s,e)-o(u,s)+r*o(p,e)+d*o(u,p))
f=D*(join(A)-o(c,e)-o(u,c)+r*w)-o(v,D*p+s)-r*(o(v,u)+o(u,v))
for g in [f,f.T]:
 a=np.zeros((2*N+1,N+1),dtype=object)
 for j in range(N+1):a[j:j+N+1,j]=g[:,j]
 assert not a[:2].any()
 test(a[2:])
def H(z):
 return z+np.r_[np.arange(1,N+1)*z[1:],0]-np.arange(N+1)*z
test(H(c)-s)
test(H(s))
test(H(s)+(D-r+d)*u-(D*16//100)*e)
print("OK")
```

## Dead ends

After a collision on $A\cup B$, testing a proper part of $A$ together with fresh space creates two crossing count constraints. A success need not identify which region supplied it. The independent-component recursion cannot simply drop one constraint. The scan bound pays too much on frequent crossings to improve 0.5683. Also, permanently revealing which case of $D$ occurred would leave a hidden busy subset after a success, invalidating the noncrossing argument. The merge inequalities avoid that step.

## References

- No prior attempt filenames. Repository searches for ternary feedback, degenerate intersection and 0.48776 found no related proof in attempts, hypotheses or Lean.
- [Panwar, Towsley and Wolf (1985)](https://catt.nyu.edu/wp-content/themes/catt/publications/On%20the%20throughput%20of%20degenerate%20intersection%20and%20first-come%20first-served%20collision%20resolution%20algorithms.pdf), §§II, IV–V, definition, 0.5 DIA converse and mixing example.
- [Vvedenskaya and Pinsker (1990)](https://www.mathnet.ru/eng/ppi593), Russian original §§1–2 and pp. 65–67, strong and weak FCFS and repeated enlargements. Weak FCFS can cross an earlier enlargement, so Claim 1 alone does not cover it.
- [Burkov, Pastushok and Turlikov (2025)](https://journals.rcsi.science/0555-2923/article/view/363545), abstract only, centralized splitting and the rounded 0.4877 benchmark. [Goldberg et al.](https://www.cs.ox.ac.uk/people/leslieann.goldberg/papers/gjkp.pdf), introduction and references for Loher's separate FCFS bound.
- Web searches included “0.48776 multiple access collision 2025 2026”, “degenerate intersection algorithms throughput upper bound”, “0.4906 Loher FCFS” and MathNet FCFS searches. I found no matching DIA certificate. I did not verify Loher's thesis or establish priority.
