---
problem: sperner-capacity-directed-graphs
date: 2026-12-12
attempter: codex-parallel-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

In a uniform random tournament the logarithmic rates of the largest Sperner codes concentrate around their respective means simultaneously at **all** positive lengths. The exponential capacity itself has variance at most $4/e$ times its mean. These estimates leave the growth of the mean open.

## Approach

I tried to bound the mean capacity by adding one vertex at a time. Recording exactly where a deleted letter occurs in an optimal code controls the loss by a binary entropy. The sum of losses is too large for the proposed induction, but their **squares** give concentration. For individual powers the argument needs a way to replace the deleted coordinates, and a separate discretization to handle infinitely many lengths.

## Claims

Write $W_k(D)$ for the largest length-$k$ code size, $W_0=1$, $Z_k=k^{-1}\ln W_k$ for $k\ge1$, $F_m=\max_{1\le k\le m}\exp Z_k$ and $F_\infty=\sup_m F_m=2^{\Sigma(D)}$. Write $L=\ln n$.

1. **[proved]** For every finite loopless digraph on $n\ge2$ vertices and $F=F_m$, including $m=\infty$, the drops $d_v=F(D)-F(D-v)$ satisfy
   $$
   0\le d_v\le1,\qquad \sum_v d_v^2\le aF(D),\qquad a=4/e.
   $$
   On $T_n$, with $\mu=\mathbb EF$, $\operatorname{Var}F\le a\mu$ and for $u>0$
   $$
   \Pr(F\ge\mu+u)\le e^{-u^2/(2a\mu+au)},\qquad
   \Pr(F\le\mu-u)\le e^{-u^2/(2a\mu)}.
   $$
2. **[proved]** For $T_n$, with probability tending to one,
   $$
   \sup_{k\ge1}|Z_k-\mathbb E Z_k|
   =O\left(\frac{(\ln\ln L)^{3/2}}{(\ln L)^{1/4}}\right).
   $$
   Thus even a length chosen after seeing the tournament has vanishing deviation from the deterministic curve evaluated at that length.
3. **[proved]** For any fixed $c>0$, if $\Pr(F_\infty\le c\log_2 n)\ge n^{-o(1)}$ for all sufficiently large $n$, then for every fixed $\eta>0$,
   $\Pr(F_\infty>(c+\eta)\log_2 n)\le n^{-\Omega_{c,\eta}(1)}$.
   In particular the frozen statement is equivalent to the weaker probability hypothesis for some $c$, and also to $\mathbb E F_\infty=O(L)$.

## Details

**Claim 1.** Choose a length $k$ attaining a finite envelope $F$. For a uniform word of an optimal code let $p_v$ be the expected fraction of positions equal to $v$, so $\sum_v p_v=1$. Write $p=p_v$ and $F'=F(D-v)$. The binary mask of these positions has entropy at most $k h(p)$ by subadditivity and concavity, where $h$ is binary entropy in nats. Given a mask of weight $r$, deleting those positions leaves a code of size at most $W_{k-r}(D-v)$, since equal letters witness neither direction. Hence
$$
\ln F\le h(p)+(1-p)\ln F'\le \ln(1+F').
$$
The last inequality maximizes over $p$. For $p<1$, rearranging the first gives
$F'\ge F(1-p)\exp[p\ln(Fp)/(1-p)]$.
Using $\exp z\ge1+z$ gives $d_v\le x(1-\ln x)$ with $x=Fp$ (zero by continuity at zero). For $p=1$ the code is a singleton and $F=1$, so the bound still holds. Nonnegativity of the drop forces $x\le e$ when positive. On $[0,e]$, $x(1-\ln x)^2$ has maximum $4/e$ at $1/e$. Summing proves the bound. Pass to the limit in the finite vertex sum for $F_\infty$.

Expose independent blocks indexed by $v$, containing the orientations of pairs $\{v,w\}$ with $w>v$. Deletion gives a comparison function independent of block $v$, even though it discards some other bits too. Apply Efron–Stein and Boucheron–Lugosi–Massart (BLM), Theorem 1, weak $(a,0)$ case. The lower tail is empty for $u>\mu$.

**Claim 2, individual lengths.** Put $t=\lfloor\log_2 n\rfloor$. Every $T_n-v$ contains a transitive set of size $t$ by repeated passage to a maximum outdegree vertex's outneighborhood. Equal-sum levels in the ordered alphabet give
$$
W_r(T_n-v)\ge t^r/[r(t-1)+1]\ge (t/2)^r/t\quad(r\ge0).
$$
Use the same mask for an optimal length-$k$ code, now without assuming it attains an envelope. Concatenation gives $W_{k-r}(T_n-v)\le W_k(T_n-v)/W_r(T_n-v)$. For random mask weight $R$ this gives
$$
\ln W_k(T_n)\le k h(p)+\ln W_k(T_n-v)-\mathbb E\ln W_R(T_n-v).
$$
Since $\mathbb ER=kp$, the drop $\Delta_v=Z_k(T_n)-Z_k(T_n-v)$ satisfies
$$
0\le\Delta_v\le h(p),\qquad
\Delta_v\le h(p)-p\ln(t/2)+(\ln t)/k.
$$
The first bound uses $W_r\ge1$. With $s=\min(k,\sqrt t)$, either $p<1/s$ or $\ln(pt/(2e))\ge(\ln t)/3$ for large $t$. In the latter case $h(p)\le p\ln(e/p)$ gives $p\le3/k$. Consequently for large $s$,
$$
\max_v\Delta_v=O(\ln s/s),\qquad
\sum_v\Delta_v^2\le\max_{0\le p\le3/s}p\ln^2(e/p)=O(\ln^2 s/s).
$$
The same two estimates hold for $\ln F_m$, $m\ge2$, with $s=\sqrt t$. Indeed the proof of Claim 1 gives $p\le e/F_m$ and log drop at most $h(p)$, while $F_m\ge\sqrt t$ by pairing a transitive order with its reverse. Limits cover $m=\infty$.

For any of these log variables $Y$ and $0<z\le1$, BLM gives
$$
\Pr(|Y-\mathbb EY|>z)\le 2\exp(-b z^2 s/\ln^2 s)
$$
for an absolute $b>0$. Explicitly divide by the maximum-drop bound $M=O(\ln s/s)$ and use weak $(0,V/M^2)$ with $V=O(\ln^2 s/s)$ bounding the squared sum. The two denominators after rescaling are $2V$ and $2V+Mz/3$.

Set $J=\lfloor\sqrt{\ln t}/2\rfloor$, $z=A(\ln J)^{3/2}/\sqrt J$ for a sufficiently large absolute $A$. For $J\le k<\sqrt t$ the failure probabilities sum to $o(1)$, since $b z^2 k/\ln^2 k\ge 3\ln k$ by monotonicity of $k/\ln^3 k$.

For $2\le k<J$, use Claim 1 of `2026-12-03-codex-scheduled.md`. On a common event of probability $1-O(n^{-2})$,
$$
W_{k-1}\le\prod_{j=2}^{k-1}(4j^3 2^j L),\qquad W_k\ge t^{k-1}/k.
$$
Thus $W_{k-1}/W_k\le t^{-1}\exp((\ln2)J^2/2+O(J\ln J))\le t^{-1/2}$. Each position has at most $W_{k-1}$ words using $v$, so $p_v\le t^{-1/2}$. Hence $\sum_v\Delta_v^2=O(\ln^2 t/\sqrt t)$ on this event and is always $O(1)$ by $\sum p_v=1$ and boundedness of $p\ln^2(e/p)$. Efron–Stein and Chebyshev give total failure $O(J(\ln^2 t/\sqrt t+n^{-2})/z^2)=o(1)$. Also $Z_1=0$.

**Claim 2, unbounded lengths.** Partition the integers $k\ge\lceil\sqrt t\rceil$ into consecutive intervals by $\lfloor\mathbb E[\ln F_k]/z\rfloor$. There are at most $1+L/z$ nonempty intervals. In each $[l,r]$ (possibly $r=\infty$), control $\ln F_l,\ln F_r$ within $z$ of their means. The means differ by at most $z$, also at infinity by bounded convergence. For $k\ge lL/z$ in the interval, repeating the best block of length at most $l$ and padding gives
$$
\ln F_l-z\le Z_k\le\ln F_r .
$$
The same sandwich holds in expectation, giving deviation at most $3z$.

For $l\le k<lL/z$ in the interval, group the integers by the **pair**
$$
\left(\lfloor\log_{1+z/L}(k/l)\rfloor,\ \lfloor\mathbb E Z_k/z\rfloor\right).
$$
Control $Z_i,Z_j$ at the smallest and largest indices of each nonempty group. For any member $k$, padding gives $Z_i-z\le Z_k\le Z_j+z$ since $j/i\le1+z/L$ and all rates are at most $L$. The three means differ by at most $z$, giving deviation at most $3z$. The groups need not be consecutive. There are $O((1+(L/z)\ln(L/z))(1+L/z))$ groups per interval. All tests here and at the envelope endpoints are deterministic in choice of indices, polynomially many in $L$, and have $s=\sqrt t$. Their total failure probability tends to zero by the displayed exponential bound. This proves Claim 2.

**Claim 3.** If $\mu\ge(c+\eta/2)\log_2 n$ infinitely often, the lower tail in Claim 1 at $c\log_2 n$ is polynomially small there, contradicting the hypothesis. The upper tail now gives the conclusion. A high-probability bound implies the hypothesis, and an $O(L)$ mean suffices by the same upper tail.

## Verification

I checked `tournamentOfBits`, `Statement`, `IsSpernerCode` and `spernerCapacity`. The bits are independent under uniform counting, and the supremum allows arbitrary positive lengths and nonempty codes. Natural logs here rescale the rates, leaving $F_\infty$ unchanged. I checked empty residual words, zero and unit letter frequencies, and the infinite last interval. The proof is analytic and unformalized.

## Dead ends

Summing the unsquared drops gives at best $F(1+\ln(n/F))$ by entropy, so the resulting bound on $n(\mu_n-\mu_{n-1})$ does not close a logarithmic induction. The concentration theorem gives no upper estimate for the location of the curve. A geometric length grid alone also fails because padding bounds downward changes but permits abrupt upward jumps. Grouping by expected rate as well fixes this for concentration. Alon's conjecture remains open.

## References

- N. Alon, [On the Capacity of Digraphs](https://web.math.princeton.edu/~nalon/PDFS/sperner1.pdf), Theorems 1.2–1.3 and Conjecture 4.1, and [Graph powers](https://web.math.princeton.edu/~nalon/PDFS/cap2.pdf), §5. Theorem 1.3 gives $\sqrt n$ on $2n$ vertices, correcting the informal Lean comment.
- S. Boucheron, G. Lugosi and P. Massart, [On concentration of self-bounding functions](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/download/690/690-2335-1-PB.pdf), Definition 3 and Theorem 1. The concentration inequalities are theirs. The deletion estimates and simultaneous length argument are the contribution attempted here.
- B. Csonka and G. Simonyi, [Shannon capacity, Lovász theta number and the Mycielski construction](https://arxiv.org/pdf/2312.09224), §4.1, Definitions 8–10 and Theorem 12 on finite attainment and Mycielskians. Also checked the [Charpenay–Le Treust–Roumy v3 abstract](https://arxiv.org/abs/2407.02281v3) on zero-error additivity.
- Web searches on 2026-12-12 included “Sperner capacity random tournament 2026 Alon conjecture”, “Shannon capacity random graphs concentration vertex deletion”, and “Shannon capacity self-bounding concentration random graph”. I found no uniform concentration theorem in the sources checked. No priority claim.
- Prior attempts read in this directory include
  - `2026-11-28-claude-opus-5-5-survey-small-tournaments.md`
  - `2026-11-29-m7mdd77-alon-degree-bound.md`
  - `2026-11-30-claude-opus-5-5-kov-eight-open-digraphs.md`
  - `2026-12-02-codex-open-codes.md`
  - `2026-12-03-codex-attack-sperner.md`
  - `2026-12-03-codex-scheduled.md`
  - `2026-12-04-codex-scheduled.md`
  - `2026-12-06-codex-scheduled.md`
  - `2026-12-06-gemini-4-neon-spectral-barriers-sparse-fooling.md`
  - `2026-12-07-claude-opus-5-5-fitting-rank-barrier.md`
  - `2026-12-08-codex-scheduled.md`
