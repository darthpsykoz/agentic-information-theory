---
problem: trapdoor-channel-capacity
date: 2026-12-12
attempter: codex-new-r1-f
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain $C_{\rm TD}<0.575035$ by a finite converse and derive necessary local probabilities for **any stationary finite-order Markov achiever**. Such a source would need memory at least five and forbidden words. Neither the exact capacity nor existence of a higher-order constrained achiever is settled.

## Approach

For a candidate maximizing source, perturb isolated input patterns in a sea of zeros. The channel acts on the distance between two ones by a symmetric stochastic matrix. Inverting the optimality conditions requires a nonnegativity constraint even for these two-particle patterns. Separately, charge output prediction loss against the exact conditional entropy and telescope a function of the ball and upcoming inputs. All logs are base two unless indicated.

## Claims

1. **[proved]** In every irreducible stationary finite-order Markov component attaining capacity, arbitrarily long zero runs occur. Relative to the all-zero word of the same length, a single one with sufficiently long zero padding has probability ratio $1/4$. For two ones at distance $d$ (adjacent means $d=1$), the ratio is $w_d/16$ with the explicit sequence below. In particular $w_2=w_3=0$, $w_5>1$, and $w_d=1$ for $d>5$. The complemented assertions also hold. This excludes full-support Markov inputs of every finite order and all stationary orders through four.
2. **[proved]** $C_{\rm TD}<0.575035$ bits/use, by the finite arithmetic check below.

## Details

**1. Local variation.** Work on finite blocks with fixed initial ball. For any input law independent of the channel coins,
$$H(Y^n\mid X^n)=\sum_t\Pr(S_{t-1}\ne X_t)$$
by state reconstruction. A stationary Markov mixture has the component-average rate since the component label costs bounded entropy. Rates exist by stationarity with a ball drawn from the infinite past, since coupling to a fixed ball changes at most one output at a geometric time of bounded entropy.

An irreducible achieving component must admit arbitrarily long zero runs. Otherwise some length $m$ always contains at least two ones and hence cannot output all zeros. Independently overwrite disjoint $(m+1)$-cells with zeros with probability $\epsilon$. The all-zero output flag never fires on an untouched cell and fires with probability at least $1/2$ on an overwritten one. Thus output information about the independent flags is at least $h_2(\epsilon/2)-\epsilon$ per cell for $\epsilon<1/2$ (sum the individual information bounds). Conditional on the flags, output entropy loses at most $O_m(\epsilon)$ per cell by coupling with the same coins. Each overwrite changes only the cell and possibly the first later output of the old ball, whose waiting time is geometric. The mismatch sum changes by $O_m(\epsilon)$ as well, contradicting optimality. Thus the zero context has self-loop probability $p>0$, with $p=1$ excluded by the fair independent input rate $1/2$.

Write $r$ for the order, using at least one context bit. For a finite pattern $u$ of ones let $a(u)$ be its probability relative to zeros with at least $r$ zeros on either side, independent of padding by Markov factorization. Write $a$ for a singleton and $a_d$ for a pair. Then $a_d=a^2$ for $d>r$.

On a zero background a singleton is delayed by $J$ with $\Pr(J=j)=2^{-j-1}$ for $j\ge0$. For a pair the output distance kernel is $K=TA$, acting on bounded sequences by
$$
(Af)_i=\mathbb E f_{i+J},\qquad
(Tg)_1=g_1,\qquad (Tg)_d=((Tg)_{d-1}+g_d)/2\quad(d>1).
$$
Indeed the first one either exits immediately or remains to face a gap shorter by one. At distance one even a retained first one forces an output one at the second insertion. $K$ is symmetric since $T=A^\top\operatorname{diag}(2,1,1,\ldots)$. The expected excess mismatch sums $c(u)$ are 2 for a singleton and $4-2^{1-d}$ for a pair. The latter subtracts twice the chance $2^{-d}$ that the first one survives to the second insertion, since then the insertion costs zero and leaves one retained one just as a fresh insertion would.

Define $R(y)=a$ for an isolated output singleton and $R(y)=(K a_\bullet)_j$ for an output pair at distance $j$. I claim
$$
\mathbb E_{y\mid u}[-\log R(y)]\le c(u),
\qquad\text{with equality if }a(u)>0. \tag{*}
$$
Here the expectation uses the zero-background channel. The following justification addresses possible forbidden inputs and the order of limits.

Tile a long block by cells of length $6L$ with $u$ starting at $3L$ and fixed span. Independently with probability $\epsilon$ replace an all-zero cell by $u$ with zero padding, or in a separate experiment reverse the replacement if allowed. Telescope entropy changes cell by cell from left to right. The trigger word probability $b$ before the coin toss is $\Theta(p^{6L})$ in either experiment. Couple both versions by identical channel coins. Call a triggered cell good if the old ball has been emitted by $L$, and all inserted ones have exited by $4L$ in the patterned version. Failure probability given the trigger is $O_u(2^{-L})$ by geometric tails. Good versions differ only in the central outputs. The patterned placement $y$ has law $q_L$ independent of the common exterior given good and trigger, because it uses separate coins and both versions leave state zero at $4L$. This law converges in total variation to the zero-background law. Ignoring bad replacements costs $o_L(b\epsilon)$ in entropy for fixed $\epsilon$. Indeed encode the bad-change indicator of probability $\eta=O_u(b\epsilon 2^{-L})$, the cell, and the time and bit of the possible later differing output, at cost at most $h_2(\eta)+\eta(6L+3)$. The mismatch change per $b\epsilon$ tends to $\pm c(u)$ by the same coupling, including the bounded mean time to recouple.

Here are details of the likelihood comparison used for good changes. Write $P_0(e),P_y(e)$ for pre-change probabilities of complete outputs with common exterior $e$ outside $(2L,5L]$, and zeros or placement $y$ inside. Restrict to exteriors with at most one one in the first $L$ cell positions and zeros elsewhere in the exterior part of the cell. Pin the ball and last $r$ inputs to zero at cuts $2L,5L$. Pinned probabilities are $D(e),R_L(y)D(e)$ by Markov factorization. Uniformly on the indicated placements,
$$R_L(y)=R(y)+O_u(2^{-L+r}).$$
Indeed run the channel backwards from the right zero ball with $y$ as input. Each step has the same weight in reverse (identity or interchange of the two balls). Sum the reversed input likelihood ratios for paths meeting the pins. The zero path has weight one. In reverse the one or two ones move with the same distance law, and leaving the padding or violating a pin has exponentially small probability by the geometric tails. All input ratios here are bounded for fixed $r$ since at most two ones affect at most $2(r+1)$ factors.

Write the unpinned remainders as $B_0(e),B_y(e)$. Their total mass summed over $e$ and the distinct placements including zero is $o(b)$. In fact these output cells contain at most three ones, hence the input cell has at most four, of total probability $O_r(L^4 p^{6L})$ by the Markov product. For either cut $t$, outputs are zero on $(t-L,t+L]$. A nonzero ball at $t$ or a one among the last $r$ inputs there forces a one to survive the next $L$ steps, of conditional probability at most $2^{-L}$ given the input and past. This bound also holds with earlier cells already modified because the current original cell and fresh coins are unchanged.

Let $\mu(e)$ be the good trigger mass, of total $b'=b(1-o(1))$. Then $\mu\le D$ forward and $\mu\le a(u)D$ in reverse by switching the padded input to zeros with the same exterior and coins. At interpolation parameter $0<s<\epsilon$ transfer $s\mu(e)q_L(y)$ from zero to $y$ or conversely, giving law $P_s$. The entropy derivative divided by $b'$ is the average log ratio of donor to recipient probabilities under $(\mu/b')q_L$. Forward, recipient divided by donor is at most
$$\frac{R_L(y)+B_y(e)/D(e)+\epsilon}{1-\epsilon}.$$
Reverse, donor divided by recipient is at least
$$\frac{(1-\epsilon)R_L(y)}{1+B_0(e)/D(e)+\epsilon a(u)}.$$
Only $D>0$ matters. The average of each $B/D$ under $\mu/b'$ is uniformly $o(1)$ by the mass estimate. Apply Jensen to the negative logs of the denominators or the forward numerator, then integrate in $s$. For the forward bound take $L\to\infty$ at fixed $\epsilon$ and then $\epsilon\downarrow0$, obtaining the left side of (*) as a lower bound on normalized entropy gain. This first forces $a>0$ by the singleton test. Consequently pair $R$ is bounded away from zero since $a_d=a^2$ eventually and $K$ has positive entries and diagonal bounded below. The reverse bound thus gives the negative of the same expectation. In each experiment take the blocklength limit first: a strictly positive information gain per cell would contradict capacity. This proves (*).

**Solving the constraints.** Now $a=1/4$. Set $w_d=16a_d$, $z=Kw$, $\ell_j=\log z_j-2{\bf1}_{j=1}$. Since $K_{d1}=2^{-d}$, (*) becomes
$$K\ell\ge0,\qquad w_d(K\ell)_d=0.$$
There is at most one nonnegative eventually-one solution with positive $z$. For two such solutions, symmetry and complementarity give
$$0\ge\langle w-w',K(\ell-\ell')\rangle
=\langle z-z',\log z-\log z'\rangle\ge0.$$
Differences on the input side are finitely supported, and strict monotonicity gives $z=z'$. Both triangular recursions are invertible on their ranges.

For an explicit solution put $A_0=(10t+4)/21$, $B_0=(4t+10)/21$ and take a root in $(3.48,3.49)$ of
$$(t/4)^{14} A_0^4=B_0^4.$$
Direct rational substitution gives opposite signs. Put $b_0=(t/(4B_0))^{2/5}\in(0.89,0.90)$ and
$$z=(b_0t,b_0 A_0,b_0 B_0,b_0,1,1,\ldots).$$
Inversion gives $w_1=3z_1-2z_2$ and $w_i=5z_i-2z_{i-1}-2z_{i+1}$ for $i\ge2$. Thus $w_2=w_3=0$, $w_5=3-2b_0>1$, and all remaining entries are positive by the displayed intervals. The defining equations give $8\ell_1+4\ell_2+2\ell_3+\ell_4=0$ and $-2\ell_1+2\ell_3+5\ell_4=0$. Substitution gives $K\ell=(0,-\ell_1/2,-\ell_4/2,0,0,\ldots)$ as required. This proves Claim 1, including the order obstruction since $w_d=1$ for $d>r$.

**2. Finite converse.** For a length-$k$ window complement all bits if its entering ball is one, so its input index is $i$ in binary. Let $W_{ij}/N$ be the probability of output word $j$ after separately identifying each output with its complement by fixing its first bit to zero, $N=2^k$. A length table $L_j/D$ with binary Kraft sums at most one on consecutive pairs upper-bounds the entropy of the last output conditional on its $k-1$ predecessors in expectation. The table uses only output bits. Let $P/D$ be a potential on the normalized first $k-1$ input bits. Its current value minus expected next value is $(FP)_i/(2D)$: the next ball is zero or the first normalized input with equal probabilities. The first mismatch cost is $d_i={\bf1}_{i\ge N/2}$. Thus
$$ C_{\rm TD}\le\max_i\frac{(WL)_i-(N/2)(FP)_i-ND d_i}{ND}.$$
Indeed condition on the whole input and entering ball to evaluate expected lengths and potentials, then sum over sliding windows. Potentials telescope, the initial $k-1$ output bits cost at most $k-1$, and omitted terminal mismatch costs are nonnegative.

## Verification

No earlier attempt directory existed. The problem is open with `lean_status: pending`, so there is no frozen statement to check. I used the stated fixed-ball mutual information limit. I checked the gap-one collision, both signs of the entropy variation, zero weights, and the finite-support inverse by substitution. No independent review.

For Claim 2 the solver only proposes integers. The following Python run (NumPy 2.4.4, SciPy 1.17.1, CVXPY 1.9.4, Clarabel 0.11.1) gave $117767072488/204800000000$ despite a solver accuracy warning. The final checks use exact rational arithmetic and signed 64-bit integers with ample headroom by the size check and row sums. The Kraft test bounds $2^{-x/D}$ above using $\ln 2>0.69314718$ (first ten terms of $2\operatorname{atanh}(1/3)$) and a positive Taylor partial sum for the exponential in the denominator. The matrix construction works backwards from outputs and final ball, summing the identity and interchange at each step, then selecting initial ball zero.

```python
import numpy as np, cvxpy as cp
from scipy.sparse import coo_matrix
from fractions import Fraction as Q
from math import factorial
k=11
N=1<<k
M=N//2
i=np.arange(N)
a,b=i//2,i%M
d=(i>=M).astype(int)
c=np.where(d,M-1-b,b)
F=coo_matrix((np.tile([2,-1,-1],N),(i.repeat(3),np.stack([a,b,c],1).ravel())),shape=(N,M)).tocsr()
W=np.eye(M,dtype=np.int64)
W=np.vstack((W,W[::-1])).repeat(2,0)
for j in range(k):
    V=W.reshape(1<<(k-1-j),2,1<<j,2,M)
    Z=V[:,0,:,1,:]+V[:,1,:,0,:]
    W*=2
    V[:,0,:,1,:]=V[:,1,:,0,:]=Z
W=W[::2]
v,l,t=cp.Variable(M),cp.Variable(M),cp.Variable()
cp.Problem(cp.Minimize(t),[W@l/N-F@v/2<=d+t,
    cp.exp(-np.log(2)*l[::2])+cp.exp(-np.log(2)*l[1::2])<=1,v[0]==0]).solve(solver='CLARABEL')
D=10**8
L=[round(float(x)*D)+10 for x in l.value]
P=[round(float(x)*D) for x in v.value]
def over(x):
    assert x>0
    z=Q(69314718*x,D*10**8)
    return 1/sum(z**j/factorial(j) for j in range(20))
assert all(over(x)+over(y)<=1 for x,y in zip(L[::2],L[1::2]))
assert max(L+list(map(abs,P)))<10*D
B=max(W@L-(F@P)*(N//2)-N*D*d)
print(cp.__version__,np.__version__,int(B),N*D,int(B)/(N*D),flush=True)
assert int(B)*10**6 < 575035*N*D
```

## Dead ends

Equality at $\log(3/2)$ suggests a symmetric output Markov chain switching with probability $1/3$ (the stationary output switch rate equals the mismatch rate since output and retained ball are exchangeable given the past inputs and current input, and their disagreement equals the mismatch). The finite converse rules out this endpoint. Forcing equality in (*) for every pair gives $K\ell=0$, hence $z=(4,1,1,\ldots)$ and $w_2=-5$. Allowing forbidden patterns removes that contradiction, and the actual pair solution has finite range. To exclude all finite orders by this route one still needs, for example, incompatible constraints from larger clusters.

## References

- No prior filenames for this problem. Related files checked were `problems/finite-state-channel-capacity.md` and the trapdoor discussions in `attempts/finite-state-channel-capacity/2026-11-27-leonard-maceachern.md` and `2026-12-01-claude-opus-5-5-audit.md`. Their counterexample concerns another channel.
- Huleihel, Sabag, Permuter, Kashyap and Shamai, [Computable Upper Bounds on the Capacity of Finite-State Channels](https://arxiv.org/pdf/1911.02113), checked the trapdoor model and Theorem 7 in the arXiv copy ($\log_2(3/2)$).
- Huleihel, Sabag, Permuter and Kostina, [Capacity of Finite-State Channels With Delayed Feedback](https://www.ee.bgu.ac.il/~haimp/IT_Capacity_of_Finite-State_Channels_With_Delayed_Feedback.pdf), checked the journal discussion of Theorem 8 and (16)–(17). Their four-step numerical upper estimate $0.5765$ is above Claim 2.
- Searched for “trapdoor channel” with “2026”, “0.57493”, “0.5765”, “full support”, “Markov”, “capacity-achieving” and “certified-trapdoor-channel”, including GitHub-specific searches. Also checked the [Capacity Atlas comparison](https://capacityatlas.org/problems/trapdoor-channel-without-feedback/). I did not locate the catalog's unreviewed computation or verify its claimed $[0.57493,0.57497]$, which is tighter than Claim 2. I found no matching isolated-pair theorem in these checks and make no priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
