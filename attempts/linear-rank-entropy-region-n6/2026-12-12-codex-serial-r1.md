---
problem: linear-rank-entropy-region-n6
date: 2026-12-12
attempter: codex-serial-r1
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Three independent axes, two graphs and a split subspace give a six-label face with 14 extreme rays over every field. Conditional Ingleton is exact there. For the earlier ten-label construction I obtain the sharp joint trade-off for two defects over every field, including the previously unresolved odd-characteristic boundary.

## Approach

The frozen proposition asks for finitely many real halfspaces for the closed conic hull over all finite fields. I tried to disprove it by compressing Sun's matrix construction to six labels. I used two full graphs on three axes so their relative maps could store two operators, and imposed maximal separation on the split subspace. The resulting ranks admit a small finite description. I then retained the ten-label encoding of `2026-12-12-codex-scheduled.md` to see how much of the growth obstruction survives when the seed need only be approximately invariant.

## Claims

1. **[proved]** The six-label face defined below is six-dimensional with 14 extreme rays for every nonempty collection of fields, including the Lean choice and $\{\mathbb Q\}$. Its Shannon relaxation has 17 rays. Three conditional Ingletons suffice to pass from the relaxation to the exact cone.
2. **[proved]** On the ten-label format face of `2026-12-12-codex-scheduled.md` with $r_1=\cdots=r_4=c=e=0$, the image in $(D,P,S,a,v)$ for every such collection is exactly
   $$
   D\ge2P,\qquad 0\le v\le P,\qquad 0\le a\le S,\qquad
   P\ge 2^l(S-la)-[2^l(l-1)+1]v\quad(l=0,1,\ldots).
   $$
   In particular the minimum $D$ at $a=0,v=1,S=m$ for positive integers $m$ is $2^{m+1}-2$, attained by actual arrangements in every characteristic.

## Details

**Claim 1.** Write $h$ in entropy notation, with juxtaposition denoting union. The labels are $E_0,E_1,E_2,G,H,Z$. Write $E$ for all axes and $E_{-i}$ for all except $E_i$. Make the axes independent, require $h(GHZ\mid E)=0$, and for $B=G,H$ require
$$
I(B;E_{-i})=h(E_i\mid B E_{-i})=0\quad\text{for each }i.
$$
Thus all axes and both graphs have equal rank $2p$. Set $p_i=I(Z;E_i)$ and impose $h(Z)=\sum_i p_i$. Independence and the chain rule give $I(Z;E_J)\ge\sum_{i\in J}p_i$ for every index set $J$, with equality throughout once equality holds for all axes together (order $J$ first). Finally impose for each $i$
$$
h(G\mid ZE_i)=h(G\mid ZE_{-j})\quad(j\ne i),\qquad
h(H\mid ZE_i)=h(H),\qquad h(E\mid HZE_i)=0.
$$
These are successive face conditions by Shannon inequalities. Since $h(E\mid ZE_i)=2p$, we get $\sum_{j\ne i}p_j=2p$, so $p_i=p$. Modulo $ZE_{-j}$ either graph adds $p$ by the projection condition. Hence $G$ adds $p$ modulo $ZE_i$ and also modulo $Z$, by submodularity on $GZE_0,GZE_1$ and independence of the axes conditional on $Z$. The latter follows from $h(E_J\mid Z)=|J|p$.

Define $k=I(G;H)$, $t_i=I(G;H\mid E_i)$ and $j=I(G;H\mid Z)$. All ranks follow. For a selected axis set leaving $n$ axes absent, start at $6p-2np$ without $Z$ or $6p-np$ with $Z$. Add the following increments, capped at the remaining rank to $6p$:

| graphs | without $Z$ | with $Z$ |
|---|---:|---:|
| none | 0 | 0 |
| $G$ | $2p$ | $p$ |
| $H$ | $2p$ | $2p$ |
| both | $4p-k$ if $n=3$, $4p-t_i$ if only $E_i$ selected, otherwise $4p$ | $3p-j$ |

Indeed each graph alone fills the last axis, and $H$ fills the remainder given $ZE_i$. The other entries follow directly from the definitions.

The Shannon constraints give $0\le k\le j,t_i\le p$ (both $j$ and every $t_i$ lie in $[k,p]$). Conditioning on $Z$ or $E_i$ preserves the rank of $H$, hence only increases its information with $G$. Also $j\le h(G\mid Z)=p$ and $t_i=h(Z\mid GHE_i)\le h(Z\mid GE_i)=p$. Conversely at $p=1$ these bounds give a pyramid with apex $k=j=t_i=1$ and base $k=0$ a four-cube. The apex is realized below and the 16 base vertices pass Shannon by the inline check.

For distinct $i,b$, Ingleton on $H,Z;E_i,E_b$ conditioned on $G$ reads
$$
j-k=I(H;Z\mid G)\le(p-t_i)+(p-t_b)+0.
$$
Here $I(E_i;E_b\mid G)=0$ by the graph conditions. To enumerate the resulting cone first split off $k$ times the apex, subtracting $k$ from all six parameters. Now $k=0$. Split off a part with $p'=p-j,j'=0,t_i'=\min(t_i,p-j)$. The remainder has $p''=j''=j$ and nonnegative $t_i''$ with pair sums at most $j$ by the three inequalities. Thus at unit $p$ the base consists of the convex hull of the eight cube vertices at $j=0$ and five points at $j=1$, namely $t=0$, the three unit vectors and $(1/2,1/2,1/2)$. Indeed a zero coordinate leaves a triangle, and a positive vertex requires all three pair bounds tight. Both layers are faces, giving 14 rays including the apex. These span six dimensions.

For witnesses take axes $W=F^{2p}$, $G$ diagonal, $Z$ the sum of the first $p$ coordinates on each axis and $H$ the joint graph of three invertible maps $R_i=(A_i,L_i):W\to F^p\oplus F^p$. Choose the bottom maps $L_i$ pairwise jointly invertible. Then the required conditions hold, $j$ counts the dimension where all three bottom outputs agree, $k$ where all full outputs agree, and $t_i$ where the other two full outputs agree. One may add the same arbitrary top map to all $A_i$ to make every $R_i$ invertible. Each determinant is a nonzero polynomial in this map since each $L_i$ is surjective. Work over an infinite field or a sufficiently large finite extension, restricting scalars back in the latter case, which multiplies every rank by the same degree.

- For $j=0,p=1$ take $L_0=x,L_1=y,L_2=x+y$. The three difference kernels are distinct lines. To make all three $t_i=1$ take equal tops. For precisely two agreements, call their common index 0 and take $A_0=A_1=0,A_2=L_2-L_0$. For one agreement take the corresponding two tops equal and the third generic. For none take generic tops. Each unwanted equality excludes a proper linear subspace.
- For $j=p$ take $L_0=x,L_1=y,L_2=\lambda x+(1-\lambda)y$ with $\lambda\ne0,1$ and $x,y\in F^p$. All agreements are tested on $x=y$. At $p=1$ take the tops there to be three distinct multiples of $x$, precisely two equal, or all equal for the apex. At $p=2$ use tops $0,(x_1,0),(x_2,0)$. Each difference has nullity one on the diagonal and their common kernel there is zero. This yields the half vertex.

**Claim 2.** Use the earlier ten-label array, rank forms and repair argument cited above. In its notation $\mathcal S,\mathcal P$ have dimensions $S,P$ inside dimension $D$, $T,M$ are invertible, and on exact configurations
$$
MT=T^2M,\quad \mathcal S\subseteq\mathcal P,\quad \mathcal P\cap T\mathcal P=0,\quad
a=\dim(\mathcal S+M\mathcal S)-S,\quad v=\dim(\mathcal P+T^2\mathcal P)-P.
$$
For clarity on closure let $b=\operatorname{rank}(MT-T^2M)$ and $d=\dim(\mathcal P+T^2\mathcal P)-P$ before exactness. The earlier array bounds $b\le j_0+k_0,d\le v+k_0$ for linear error forms $j_0,k_0$ vanishing with the four comparisons (called $j,k$ there). Write $K_q=\sum_{i<q}T^i\mathcal S$, $U_q=\sum_{i<q}T^{2i}\mathcal S$ starting at zero, and $s_q=\dim K_q$. The copy and leakage estimates of `2026-12-08-codex-scheduled.md`, Claim 1, give
$$
s_q\le\dim U_q+qa+(q-1)b,\qquad
\dim U_q\le P+qc+(q-1)d,
$$
$$
s_{2q}\ge2s_q-2q(a+c)-2(q-1)(b+d)-e.
$$
Crucially $U_1=K_1$, so the first doubling loses **no** $a$ and $s_2\ge2S-2c-e$. Iterate at powers of two and apply the first two bounds at $q=2^l$. This gives linear inequalities on the format face after substituting the upper bounds on $b,d$. They pass to its closure by the earlier uniform repair estimate (for each fixed $l$, the rank error times the coefficient norm bounds the change). Only then set the comparisons and $c,e$ to zero. The intermediate lower bound for $l\ge1$ is $2^l[S-(l-1)a] - [2^l(l-2)+2]v$ for $s_{2^l}$, giving the claimed bound on $P$. At $l=0$ use $S\le P+c$. The other bounds follow from dimensions, using $2P\le D+e$.

For sufficiency take $D=2P$ initially. The following constructions give the two sequences of corners.

- **Parity defect only.** Put $N=2^m-1$, $m\ge1$. In the permutation space on residues modulo $2N+1$ take the coordinate-sum-zero subspace, of dimension $2N$. Let $T$ translate by $N+1$ and $M$ double indices. For $\mathcal P$ take the sum-zero vectors supported on $[1,N+1]$, and for $\mathcal S$ those supported on $\{1,2,4,\ldots,2^m\}$. Doubling permutes this last set. The interval and its $T$-translate share only one position, supporting no nonzero sum-zero vector. Its $T^2$-translate shifts by one, so the intersection loses one dimension. Thus $(P,S,a,v)=(2^m-1,m,0,1)$. No division by the cycle length is used.
- **Seed defect only.** For fixed $m\ge2$ take all positions modulo $2^n-1$ with $n>2m$, $T$ translation by $2^{n-1}$ and $M$ doubling. Use the coordinate space on positions $1,\ldots,2^{n-1}-1$ for $\mathcal P$. In cyclic $n$-bit words these start with zero, excluding the all-zero word. Take the positions whose first bit belongs to a zero run of length at least $m-1$ for $\mathcal S$. Doubling rotates the word. The fraction of all words selected tends to $m/2^m$: if the first bit is the $i$th zero of its run for $1\le i<m-1$, the preceding one and $m-1$ zeros cost probability $2^{-m}$ each case. At least $m-1$ trailing zeros up through that bit costs $2^{-(m-1)}$. A selected bit followed by a one costs $2^{-m}$, counting the exits and hence $a$ after normalization. Here $e=0,v=1$ before scaling. Scaling by $2^{m-n}$ gives the limit $(2^{m-1},m,1,0)$.

In both constructions $MT=T^2M$, and one uses $U=T^2,X=U^{-1}M,Y=U^{-1}X$ in the ten-label array. All limits of projected points here lift by taking a subsequence of the full scaled ranks, bounded by $4D$ in scaled units.

Write $B_l$ for the lower bound on $P$. Then $B_{l+1}-B_l=2^l[S-(l+2)a-(l+1)v]$. At $S=(l+2)a+(l+1)v$ the minimum $P$ is achieved by adding $a$ times the seed construction at $m=l+2$ and $v$ times the parity construction at $m=l+1$. Interpolation at fixed $a,v$ fills successive intervals.

For $S\le2a+v$ only $P\ge\max(S,v)$ remains besides the elementary bounds. At $P=1$ the vertices have $S=0,a=0,v=0,1$ or $S=1$ and $(a,v)=(0,1),(1,1),(1/2,0),(1,0)$. Indeed for fixed $S$ the lower edge in $v$ is $\max(0,S-2a)$ and the upper edge is 1, with corners affine in $S$. Empty seeds give the first two by the preceding examples. For $S=1$ the first and third are already constructed. The second uses the three-position sum-zero example with both spaces supported on $\{0,1\}$, moved by both permutations.

For $(1,0)$ use dimension $4n+1$, $T$ translation by one, $\mathcal S=\mathcal P$ supported on $0,2,\ldots,4n-2$. Compose doubling on the left with $I+T$ to obtain $M_0$. It still intertwines $T,T^2$ and has nullity at most one by cyclic recurrence. Correct it to an invertible $M$ by a rank-at-most-one change, so $b\le2$. Modulo $\mathcal P$ the images of the even basis vectors under $M_0$ have at least $2n-1$ independent odd projections: the doubled positions $0,4,\ldots,4n-4$ give $1,5,\ldots,4n-3$, and the wrapped positions $3,7,\ldots,4n-5$ give themselves. Hence $a\ge2n-2$, while $v=1,e=0$. With the same array choices $r_3=r_4=0$ and $r_1,r_2\le b$ by substitution using $U=T^2$. Scale by $1/(2n)$ and pass to a subsequence. This gives the last vertex. Finally $P=0$ forces all variables except $D$ zero, and identity operators with empty spaces supply arbitrary excess $D$. If $a=v=0$ the infinite bounds force $S=0$.

## Verification

The exact Python check below tests only the Shannon base vertices in Claim 1, in bit order $E_0,E_1,E_2,G,H,Z$. I ran it with assertions enabled. I also checked the coincident-bottom-map case on the diagonal, the three-position boundary case, and the possible singularity of $I+T$ in characteristic two. No Lean verification or independent review is claimed.

```python
from itertools import product
for j,t0,t1,t2 in product(range(2),repeat=4):
    def h(x):
        n=3-(x&7).bit_count()
        g,b,z=[(x>>i)&1 for i in (3,4,5)]
        if z:
            return 6-n+min(n,g+2*b-j*g*b)
        t={1:t0,2:t1,4:t2}.get(x&7,0)
        return 6-2*n+min(2*n,2*(g+b)-t*g*b)
    for x in range(64):
        for y in range(64):
            assert h(x|y)>=h(x)
            assert h(x)+h(y)>=h(x|y)+h(x&y)
```

## Dead ends

In the six-label format, comparing two graph rows sees only an agreement dimension. Even after the split subspace measures all three pair separations, freely changing the top maps realizes every remaining Ingleton-feasible vertex. Thus no nonpolyhedral section by linear constraints inside this face can encode the growth curve. The ten-label proof still uses four separate comparisons to obtain the conjugacy and square identities. Neither result decides six-label polyhedrality.

## References

I searched on December 12 for six-variable linear rank cone polyhedrality, nine and ten subspaces with Sun's identifier, three-axis graph faces, and parity with augmentation and odd characteristic. I found no matching characterization in the sources checked. This is a limited comparison, with no priority claim.

- Hua Sun, [Linear Rank Cones Are Not Polyhedral](https://arxiv.org/html/2612.07556v1), v1, Lemma 2 and Appendix B, especially Theorem 3 and the packed graphs. The chain estimate there uses a single total violation and the closed-cone threshold is eleven.
- R. Dougherty, C. Freiling and K. Zeger, [Linear rank inequalities on five or more variables](https://arxiv.org/pdf/0910.0284), v3, abstract and introduction on the partial six-variable list and rank-information notation.
- Earlier files read: `2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-attack-linear-rank-six.md`, `2026-12-05-claude-opus-5-5-symmetric-slices.md`, `2026-12-06-gemini-4-neon-symmetric-phase-transition.md`, `2026-12-08-claude-opus-5-5-pyritohedral-slice.md`, `2026-12-08-codex-scheduled.md`, `2026-12-12-codex-scheduled.md`. The last two provide the doubling estimates and ten-label format respectively. Claim 2 keeps the parity dimension and seed defect and removes the characteristic restriction on sharpness.
