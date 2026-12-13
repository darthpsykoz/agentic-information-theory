---
problem: information-velocity-bsc-tandem
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain an exact infimum over finite protocols for the excess time per hop and a deterministic polynomial-time construction with exponentially small error at every strictly suboptimal velocity. The low-noise slope exists and lies in $[4,59)$, but I cannot evaluate the infimum. Ling and Scarlett already proved both endpoint orders, including linear loss at low noise.

## Approach

Subtract the mandatory propagation time. A finite chain then acts as one channel whose successive uses cost only its remaining width. To amplify reliability with little additional delay, group many such channels in series, then recursively relay an integer confidence score. A short binary label appended to a unary code pays for rounding the score at each relay.

## Claims

1. **[proved]** Write $H(p)=1/v_1(\mathrm{BSC}(p))-1$. For each deterministic finite protocol on $n\ge1$ hops taking $n+w-1$ steps ($w\ge1$), let $q$ be its uniform-bit error. Then
   $$
   H(p)=\inf_{\,\text{finite protocols},\ L\ge1:\ 2Lq\le 2^{-32}}
   \frac wn\left(1+\frac{42}{L}\right),
   $$
   with integer $L$. Every $0<v<v_1$ admits deterministic polynomial-time schemes with maximum error $\exp(-\Omega(k))$ or smaller.
2. **[proved]** For $x(p)=-\tfrac12\log(1-2p)$ (natural log),
   $$
   \lim_{p\downarrow0}\frac{1-v_1}{p}
   =\inf_{0<r<1/2}\frac{H(r)}{x(r)}\in[4,59).
   $$
   Also $\liminf_{p\uparrow1/2}v_1/(1-2p)^2\ge28/275$.

## Details

**1. Finite composition.** First establish an auxiliary protocol on $d$ independent memoryless binary links, each with conditional error at most $2^{-32}$ for either input. It takes at most $42d$ ordinary time steps and has exponentially small maximum error. The links may differ.

Start with $D_0=W_0=1$, $B_0=32$. At level $j\ge1$ put
$$
b=2^j,\quad m_j=b+4(j+1),\quad t_j=4m_j,\quad
D_j=t_jD_{j-1},\quad W_j=m_jW_{j-1},\quad B_j=bB_{j-1}.
$$
A level-$j$ segment of length at most $D_j$ accepts successive bits every $W_j$ steps. For input $u$ it delivers a score $S\in[0,B_j]$ satisfying
$$
\mathbb E[2^{|S-uB_j|}\mid u]\le2.
$$
At level zero take 32 times the received bit. Different invocations use disjoint noise and reset all data-dependent state.

Split a segment into consecutive level-$(j-1)$ pieces of length $D_{j-1}$ with possibly a shorter last piece. Start an index $z=bu$. Across each piece send $m_j$ successive lower-level bits encoding $z$ by $1^z0^{b-z}$ followed by four copies of its $(j+1)$-bit binary expansion. Distinct codewords have distance at least $|z-z'|+4$. Given the resulting score vector $s$, let $B=B_{j-1}$ and $d_z=\|s-Bc(z)\|_1$ for codeword $c(z)$. Choose the smallest integer $y\in[0,b]$ satisfying for **every** candidate $z$
$$
|y-z|\le r_z=\max(0,\lfloor d_z/B\rfloor-1).
$$
Such an integer exists. For distinct candidates, $d_z+d_{z'}\ge B(|z-z'|+4)$, so $r_z+r_{z'}\ge |z-z'|$. The integer intervals intersect pairwise, including with $[0,b]$, hence jointly.

Replace $z$ by $y$ and continue. For the actual index, any nonzero move costs $d_z\ge B(|y-z|+1)$. Conditional on the past up to this piece, the lower-level invocations use fresh independent noise, so $\mathbb E2^{d_z}\le2^{m_j}$ and
$$
\mathbb E2^{B|y-z|}\le 1+2^{m_j-B}.
$$
Return $S=B$ times the final index. By the triangle inequality and iterated conditioning the required moment is at most $(1+2^{m_j-B})^{t_j}\le2$, since $m_j\le5b$, $B\ge16b$ and $20b\,2^{-11b}<\log 2$. This also covers a single short piece.

For timing, each piece can start its first lower-level symbol one step after the preceding piece's last score arrives. Consecutive batches pipeline with period $W_j$ because each occupies exactly $m_j$ lower-level launch slots. Each piece incurs its first-symbol latency plus $(m_j-1)W_{j-1}$ to collect the remaining scores. Thus for latency $F_i(h)$ on $h$ links,
$$
F_j(h)=\sum_{\text{pieces }a}\big(F_{j-1}(|a|)+(m_j-1)W_{j-1}\big),\qquad F_0(1)=1.
$$
Choose the least $j$ with $D_j\ge d$. Aligned subdivision gives $\lceil d/D_{i-1}\rceil$ pieces of level $i-1$ throughout the chain. Consequently
$$
F_j(d)\le d+\sum_{i=1}^j\lceil d/D_{i-1}\rceil W_i
\le 21d+2W_j\le41d,
$$
using $D_i=4^i W_i$, $\sum_{i\ge1}5\cdot2^i/4^{i-1}=20$, and $W_j\le10d$ by minimality (also true for $j=0$). Send $R=\lceil d/W_j\rceil$ copies and threshold their score sum at $RB_j/2$. Extra latency is below $d$ and error is at most $2^{R-RB_j/2}$ by the moment bound. This is exponentially small in $d$ since $B_j/W_j=32/\prod_{i=1}^j(1+4(i+1)/2^i)$ is bounded away from zero. Enumerating candidates and computing the integer intervals takes polynomial time since $W_j=O(d)$ and $B_j\le32W_j$.

Now index transmissions of node $i$ by $s=t-i$. Incoming symbols through the same $s$ are available, since the incoming transmission occurred one physical step earlier. A width-$w$ protocol needs only columns $1,\ldots,w$. All earlier noise is independent of the message and can be fixed jointly to make average error no larger, hardwiring each relay's initial history. Later columns cannot affect the decision. The resulting binary channel has maximum error at most $2q$.

On $k$ physical links use $N=\lceil k/n\rceil$ such segments, shortening the first if necessary by simulating its missing prefix at the source. For each input separately fix that prefix to a realization with conditional error no larger than the original average for that input. Group the segments into $d=\lceil N/L\rceil$ successive groups of at most $L$. A group passes a bit through its segments, decoding and re-encoding, with error at most $2Lq$ by a union bound. Each segment occupies $w$ columns. If group $i$ (indexed from zero) begins after $a_i$ segments, launch its auxiliary round $r\ge1$ at column $1+w(a_i+r-1)$. The preceding group's round $r$ finishes just before this column, so the required earlier rounds are available. Distinct group uses occupy disjoint link-column pairs and reset their internal state. Total physical time is at most $k-1+w(N+42d)$. This proves the achievable direction with exponential reliability for any strict slack. Fixed finite code tables cost a constant independent of $k$.

Conversely, take any achievable velocity and its sequence of protocols. Then $w/n\le1/v-1+O(1/n)$ and $q\to0$, so admissible $L$ can tend to infinity. Taking the supremum of velocities proves equality. The set is nonempty by one-hop repetition. In particular, even a subsequence of finite protocols with vanishing error suffices to bound $H$ from above.

**2. Endpoint constants.** Replace each link at noise $r$ by $s=\lfloor x(r)/x(p)\rfloor$ uncoded hops at $p<r$. Their parity crossover is at most $r$. Add independent flips to match $r$ and then fix all added randomness by averaging. Width is unchanged in the shifted columns. Applying the subsequence observation gives $H(p)\le H(r)/s$. Divide by $x(p)$ and take a limsup for each fixed $r$. The reverse liminf follows from the infimum itself. Since $x(p)\sim p$ and $H(p)\to0$, this gives the stated limit. Ling–Scarlett Proposition 1 gives $v_1\le(1-2p)^2$ and hence the lower endpoint 4.

For explicit bounds let $a=6/625$, $r=13/125$, $g(z)=z^3(10-15z+6z^2)$ (majority of five), $f(z)=(1-(1-2z)^{12})/2$. At noise $a$ recursively pass each bit along 12 successive previous-level segments with hard decisions, doing this five times independently and taking majority at the end. Level zero is one link. Errors remain symmetric and iterate $g\circ f$. They tend to zero since $g(f(a))<a$ and $g(f(z))/z$ increases on $(0,a]$. Indeed $zf'(z)/f(z)\ge(1-2a)^{11}>3/4$ by $f(z)\le12z$, and $ug'(u)/g(u)\ge2$ for $0<u\le12a$ by expansion.

The launch period is $5^j$ and first-decision time satisfies $T_j=12T_{j-1}+4\cdot5^{j-1}$ by pipelining, with $T_0=1$. Thus $H(a)\le\sum_{j\ge1}4\cdot5^{j-1}/12^j=4/7$. At noise $r$, first use five repetitions per physical link since $g(r)<a$. This multiplies ordinary time by five, so $H(r)\le48/7$ and $H(r)/x(r)<59$. Exact checks, using a lower Taylor bound for the logarithm, are

~~~python
from fractions import Fraction as F
q, a = F(13,125), F(6,625)
g = lambda x: x**3*(10-15*x+6*x*x)
assert g(q)<a and g((1-(1-2*a)**12)/2)<a
assert (1-2*a)**11 > F(3,4)
assert 59*sum((2*q)**i/i for i in range(1,6)) > F(96,7)
~~~

Finally take odd repetition length $l\sim(5/2)^2/(1-2p)^2$ as $p\uparrow1/2$. Majority error tends by the bounded-summand triangular-array CLT to $\Phi(-5/2)\le e^{-25/8}/((5/2)\sqrt{2\pi})<a$. Simulating each round at cost $l$ gives the lower coefficient $(7/11)(4/25)$.

## Verification

The problem was open with `lean_status: pending` and no paired Lean statement. I checked the written vanishing-error definition, including arbitrary chain lengths, one-step causality, asymmetric effective errors and rounding of the deadline under strict slack. I ran the rational checks above. No formal or independent verification. Ling–Scarlett use fixed error in (1) and discuss variants in footnotes 1–2. The argument here does not prove a fixed-error strong converse.

## Dead ends

The information recursion in Ling–Scarlett (10) bounds velocity but supplies no relay attaining equality. Hard majority alone loses a factor in the error exponent at every level. The interval decoder avoids that loss, but the finite infimum supplies no matching sequence of converse certificates or stopping rule. The exact velocity, numerical low-noise slope and sharp high-noise constant remain unresolved.

## References

- No prior attempt directory existed. Searches of attempts, hypotheses and Lean for information velocity, many-hop relaying and binary tandems found no related proof.
- Y. H. Ling and J. Scarlett, [Simple Coding Techniques for Many-Hop Relaying](https://arxiv.org/pdf/2112.07120), v4, §§I–III and Appendix B. Theorems 2–3 already give both orders. The bounds here improve the coefficients 144 from (3) and about $1/31$ in §II-C. Appendix B obtains stretched exponential error with simple codes and credits Rajagopalan–Schulman for exponential error at positive speed. The distinction here is polynomial decoding at every strict subvelocity.
- Checked the scope of Ling and Scarlett's [two-hop](https://arxiv.org/pdf/2208.02003) and [maxflow](https://arxiv.org/pdf/2304.02226) papers in their abstracts and introductions. Fixed-network exponents do not furnish uniform growing-chain bounds.
- K.-C. Chen and I.-H. Wang, [On the Information Velocity over a Tandem of Erasure Channels](https://arxiv.org/pdf/2604.13588), v1, abstract and introduction. Their main results concern erasures. Web searches for BSC information velocity, low-noise scaling limits, efficient exponential reliability, tree codes and many-hop relaying through 2026 found no equivalent characterization. No priority claim.
