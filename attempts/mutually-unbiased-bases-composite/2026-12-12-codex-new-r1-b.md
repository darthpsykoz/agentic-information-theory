---
problem: mutually-unbiased-bases-composite
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Every dimension-ten MUB triple simultaneously representable by the coordinate basis and two quaternary Hadamards is strongly unextendible. A finite covering argument excludes even a single additional complex unit vector and gives a uniform error margin. The unrestricted value of $N(10)$ remains open.

## Approach

Take one basis to $I$. Write the other measurement maps as $A/\sqrt{10}$, so their basis vectors are the conjugate transposes of the normalized rows. The quartet problem asks for three phase matrices with $AA^*=10I$ and all cross products $AB^*$ of entry modulus $\sqrt{10}$. I tried using the distance of a prospective fourth vector from the three sets of vectors giving uniform outcomes. A positive minimum for every triple would suffice, but the search must also cover the two variable matrices. I restricted their entries simultaneously to $\{1,i,-1,-i\}$ and kept the test vector unrestricted.

## Claims

1. **[proved]** Up to common unitary, ray phases and permutations, every such ordered triple with the coordinate basis distinguished is the Best–Kharaghani triple below, possibly swapping the other bases.
2. **[proved]** For $u=(1,\ldots,1)/\sqrt{10}$ put $d_U(x)=\||Ux|-u\|_2$ (entrywise modulus). If $d_I(x)=0$, then $\max(d_{H/\sqrt{10}}(x),d_{K/\sqrt{10}}(x))>1/100$. For every unit $x$, at least one of the three distances exceeds $1/200$.

## Details

**Claim 1.** Lampio–Szöllősi–Östergård, Theorem 5.1, gives ten classes under row and column permutations and quaternary rephasings. For each representative $A$, enumerate the $4^9$ quaternary rows with last entry 1, keeping those with $|vA^*|=\sqrt{10}$ entrywise. Their count is invariant under the equivalences. Mates up to row phases and order are precisely ten-cliques under orthogonality.

For the six auxiliary matrices below and $H,K$ respectively, the (row, clique) counts are
$(152,0),(132,0),(80,0),(176,0),(304,0),(232,0),(432,36),(112,1)$.
The conjugates of the 304 and 232 examples give two more classes with unchanged counts. To distinguish each from its conjugate, `maps` tries every row and column to become all ones, then every column permutation preserving the required multiset of partial rows. This is exhaustive since once the first row and column are chosen the dephasing is forced. Thus all ten classes are covered.

Column operations apply to both matrices, preserving $I$ as rays. For $H$, the 720 column actions preserving its row rays take $K$ to all 36 mates. For $K$ the only mate is $H$. The code uses only the modulus condition throughout.

**Claim 2.** Write $x=z/\sqrt{10}$ with unimodular $z$. For $A=H,K$ let
$$R_A(q)=\big\||Aq|-\sqrt{10}\,\mathbf 1\big\|_2.$$
Then $R_A(z)=10d_{A/\sqrt{10}}(x)$ and $R_A$ is $\sqrt{10}$-Lipschitz by unitarity after scaling. Suppose both residuals are at most $0.1$.

Rotate $z$ by one common random phase and round each entry to the nearest eighth root, giving $q$. The expected sum of squared angular errors is $10\pi^2/(3\cdot8^2)$, so choose a rotation attaining at most that average. Rotate both by an eighth root to make $q_9=1$ (zero-based). Chord length is bounded by angular error. Hence
$$R_A(q)^2\le (0.1+10\pi/(8\sqrt3))^2<5.62.$$
We may minimize the base-eight index of this center under the 20 simultaneous symmetries. Indeed if $A[:,J]\operatorname{diag}(v)$ preserves the rows up to phases and order for both matrices, replace both vectors by their permuted entries times $\bar v$, then restore the last center coordinate to 1. This preserves errors and residuals.

Bisect each of the ten arcs of half-width $\pi/8$, retaining both halves at ties. Child centers have exponents $4k\pm1$ modulo 32 for old exponent $k$, then $2k\pm1$ modulo 64 on a second bisection. The true vector lies in a child at each stage, including its last coordinate. The respective residual squares are at most $(0.1+10\pi/16)^2<4.27$ and $(0.1+10\pi/32)^2<1.18$. No final center passes both tests.

For arbitrary $x$ replace its amplitudes by $u$, choosing any phase at zeros. This changes $x$ by $d_I(x)$ and each remaining distance by at most that amount. Three distances at most $1/200$ would contradict the flat case.

## Verification

The problem is open with `lean_status: pending`. There is no frozen Lean statement. I checked the mathematical question in `problems/mutually-unbiased-bases-composite.md` only. This is a computer-assisted partial result, pending independent review. The displayed matrices also witness $N(10)\ge3$.

I ran the following Python 3 / NumPy 2.4.4 check. The grid counts before and after symmetry reduction, then after the two refinements, are 13890, 703, 49595, 0. Each scaled root uses rational Taylor evaluation on $[0,\pi]$ up to the indicated approximation to $\pi$. The angle error is below $10^{-11}$ and the remainder at most $3.142^{28}/28!<10^{-14}$. After rounding, each complex error is below one scaled unit. Ten summands, flooring the modulus and rounding $10^5\sqrt{10}$ cost less than 13 units in total. Subtracting 13 before squaring therefore gives lower bounds. Complex products and sums here use exactly representable Gaussian integers (binary64, small integer operands, sums below $2^{22}$ per component). Squared norms and accumulated bounds fit signed 64-bit integers. Each proposed integer square root is checked by squaring.

```python
import numpy as np
def mat(s):
    return np.array([[1j**"1i-j".index(a) for a in b] for b in s.split()])
H=mat("""1111111111 11---ij1-1 1-1--j-i11 1--1-j11i- 1---1i1-1j 1jiij-ijji 1i-11j---1 11j1-i--1- 1-1j1i-1-- 111-ij1---""")
K=mat("""j--1111ji1 j111i-j1ij 1jij1-1i1i 1ij1jj-11i i1-iji111j i1ij11-1-1 1i111ii-jj -j11-1ii11 11j-i1j-11 -11i1j1jji""")
def check(H,K):
    for A in H,K: assert np.array_equal(A@A.conj().T,10*np.eye(10))
    S=H@K.conj().T
    assert np.all(S.real**2+S.imag**2==10)
check(H,K)
extra="""1111111111 j-ii-1-1j1 -1ij1i--j1 1ij-i1j--1 1i-jj-i1-1 -1ji--1ij1 ---1j11-i1 1j11----i1 --1-1-j1i1 ij--ijij11
1111111111 --11--1ij1 j-1-ji-1i1 i1jijj-i-1 i1i---jj11 -j-ji1-i11 1i-jjii-j1 jii1ij-j-1 -j-i1i1j-1 1-j-ij1-i1
1111111111 -iij1ij-j1 iij1-jj-i1 -j11--iij1 1-1--i-j11 1ji-ij1--1 j1-i-ij1-1 j--jj1iii1 i--i1j-1j1 -1j-1-iji1
1111111111 ijj1i1---1 j-iiij1-j1 j1-1---i11 -i1j-jiji1 i-ijjij-11 -1--j11i-1 j-j-iij1i1 11i-1--j-1 i-jij-i1j1
1111111111 jiji1-ij-1 iijj-j1i-1 jjj--iii11 ij1i-ijj-1 -jijijiji1 i--1j--111 jiii-jj-11 i1--11--j1 j-ij1iji-1
1111111111 j-ij-jii11 11ji---ij1 1iij1--j-1 -i-1ji1-j1 -jiij-j1i1 i-j-j1i1-1 -1--i1-j11 j-1ii1j--1 ijjji-1-i1"""
E=list(map(mat,extra.splitlines()))
def key(A):
    return sorted(map(tuple,(A*A[:,:1].conj()).copy().view(float)))
def maps(A,B): # B dephased
    def canon(X):
        return sorted(map(tuple,X.copy().view(float)))
    def rec(C,J):
        if len(J)==10:
            yield J
            return
        for j in set(range(10))-set(J):
            T=J+[j]
            if canon(C[:,T])==canon(B[:,:len(T)]): yield from rec(C,T)
    for v in A:
        for i in range(10):
            C=A*v.conj()
            C=C*C[:,i:i+1].conj()
            for J in rec(C,[i]):
                yield J,v[J].conj()
def deph(A):
    C=A*A[0].conj()
    return C*C[:,:1].conj()
W=1j**((np.arange(4**9)[:,None]//(4**np.arange(10)))%4)
def mates(H):
    S=W@H.conj().T
    V=W[(S.real**2+S.imag**2==10).all(axis=1)]
    G=V@V.conj().T==0
    def rec(I,J):
        if len(I)==10: yield V[I]
        while len(J)+len(I)>=10 and J:
            j=J.pop()
            yield from rec(I+[j],[k for k in J if G[j,k]])
    return len(V),list(rec([],list(range(len(V)))))
for A in E+[H,K]:
    assert np.array_equal(A@A.conj().T,10*np.eye(10))
    n,L=mates(A)
    print(n,len(L))
for A in E[-2:]:
    assert next(maps(A.conj(),deph(A)),None) is None
assert len(L)==1 and key(L[0])==key(H)
M=list(maps(H,H))
O=[key(K[:,J]*v) for J,v in M]
assert all(key(B) in O for B in mates(H)[1])
T=[(J,v) for (J,v),k in zip(M,O) if k==key(K)]
print(len(M),len(T),flush=True)
from fractions import Fraction as F
from math import factorial
D=100000
def co(k):
    x=F(314159265359,10**11)*min(k%64,64-k%64)/32
    return round(D*sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(14)))
w=np.array([complex(co(k),co(k-16)) for k in range(64)])
def test(G,A,m,b):
    S=w[::64//m][G]@A.T
    r=S.real.astype(np.int64)**2+S.imag.astype(np.int64)**2
    t=np.sqrt(r).astype(np.int64)
    assert ((t*t<=r)&(r<(t+1)**2)).all()
    return G[(np.maximum(abs(t-316228)-13,0)**2).sum(1)<=b*10**8]
def both(a,m,b):
    return test(test(a,H,m,b),K,m,b)
def net():
    G=[]
    for X in range(0,8**9,65536):
        a=np.arange(X,X+65536)[:,None]//8**np.arange(10)%8
        G.append(both(a,8,562))
    G=np.vstack(G)
    print(len(G),flush=True)
    # act on input by inverse phases
    keep=np.ones(len(G),bool)
    for J,v in T:
        c=np.array([next(k for k in range(4) if 1j**k==z) for z in v])
        a=G[:,J]-2*c
        keep &= ((a-a[:,9:])%8-G)@8**np.arange(10)>=0
    G=G[keep]
    print(len(G),flush=True)
    J=2*(np.arange(1024)[:,None]//2**np.arange(10)%2)-1
    for m,f,b in [(32,4,427),(64,2,118)]:
        R=[]
        for i in range(0,len(G),64):
            a=(f*G[i:i+64,None,:]+J).reshape(-1,10)%m
            R.append(both(a,m,b))
        G=np.vstack(R)
        print(m,len(G),flush=True)
    assert not len(G)
net()
```

## Dead ends

The traceless diagonal spaces from four bases would occupy only $4(10-1)=36$ of 99 real Hermitian dimensions. Even with the two matrices fixed, restricting the fourth vector to quaternary phases would miss the main difficulty. The coarse grid alone leaves thousands of candidates. I have no reduction from arbitrary triples to simultaneous quaternary form. Even separately dephasing two transitions may require incompatible coordinate phases.

The Fourier and product exclusions of Yang et al. do not cover this triple. Every transition here has all cross ratios $a_{ij}a_{kl}/(a_{il}a_{kj})$ in $\mathbb Q(i)$, including $HK^*/10$. This property survives rephasing, permutations, reversal and conjugation. The Fourier matrix has a primitive fifth root among its ratios. So does a transition in each product normal form of their §2.1. Normalize a pair of distinct five-dimensional factors to $I_5,F_5$ as in that section, and restrict to their $5\times5$ block, whose qubit scalar cancels. A primitive fifth root has degree four over $\mathbb Q$.

## References

- No prior attempt in `attempts/mutually-unbiased-bases-composite/`. The repository search for mutually unbiased bases and MUBs found no parallel obstruction. `attempts/hadamard-conjecture/2026-12-12-codex-new-r1-b.md` concerns real Hadamards.
- Lampio, Szöllősi and Östergård, https://arxiv.org/pdf/1204.5164, equivalence definition and Theorem 5.1. I used their class count without rerunning the classification.
- Best and Kharaghani, https://arxiv.org/pdf/1209.4315, Theorem 3 and Table 1 (the matrices $H,K$). Their quaternary bound restricts the added matrix.
- Kharaghani, Tayfeh-Rezaie and Zaitsev, https://doi.org/10.1002/jcd.70006 and https://www.cs.uleth.ca/~hadi/research/regular-quat-2025-f-1.pdf, §§5–6 and Table 4. The clique counts agree. I recomputed them since Definition 2 specifies a common scalar times a quaternary matrix, stronger than entrywise constant modulus.
- Yang, Liu, Li and Deng, https://arxiv.org/html/2611.21188v2, Theorems A–B, §§2.1, 3.4–3.5 and 4. I also checked the abstract of Sun, https://arxiv.org/html/2610.12180v1, on completion and clock symmetry.
- Web searches included “dimension ten” with “four MUBs”, “Butson” with “dimension 10”, and “quaternary” with “strongly unextendible” and “Best Kharaghani”. I found no arbitrary-vector exclusion for this triple in the material checked. No priority claim.
