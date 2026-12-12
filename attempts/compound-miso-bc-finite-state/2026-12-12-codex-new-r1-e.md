---
problem: compound-miso-bc-finite-state
date: 2026-12-12
attempter: codex-new-r1-e
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain a computable finite-SNR approximation for two antennas and two states per user, uniform over angles and power for bounded gain ratios. It extends to arbitrarily many states in two noise-scale clusters per user. Exact capacity and unrestricted state sets remain open.

## Approach

Split each message according to which subset of the opposite pair should see only noise-level power. The difficult converse constraint comes from the part of each pair's observations that both members can estimate. Account for it locally within each pair and again after revealing a coarser observation to everyone.

## Claims

1. **[proved]** Let $M=2$, all channel norms lie in $[g,G]$ with $g>0$, $\kappa=G/g$, $S=PG^2$. Use unit channel rows and $\delta(i,j)=\sqrt{1-|ij^*|^2}$. Choose two actual representatives per user (repetition allowed) such that every direction has a same-user representative with $S\delta^2\le1$. The polygon below approximates capacity in both directions to within $200+4\log_2\kappa^2$ per coordinate in normalized units. Multiply rates and gap by $1/2$ for real channels or $1$ for proper complex channels to get bits/use. The covering condition is automatic for two states each, even for SNR-dependent angles.

## Details

**1. Polygon.** Write $A=\{a,a'\}, B=\{b,b'\}$ for the labelled representatives, choosing $a,b$ as a closest cross pair. Put
$$
 L=\log_2(1+S),\quad l_{ij}=\log_2(1+S\delta(i,j)^2),\quad
 u=l_{aa'},\ v=l_{bb'},\ w=l_{ab},\ D=\max(u,v,w).
$$
Define $d_A=\max(w,v)$, $q_A=d_A-v$, $m_A=\max(u,q_A)$, and interchange $A,B$ and $u,v$ for the other definitions. For $0\le x,y\le L$ let
$$
 e=(x+y-L)^+,\quad r=\max(0,e-q_A,2e-m_A-q_B),\quad
 s=\max(0,e-q_B,2e-m_B-q_A).
$$
Keep exactly the points satisfying
$$
 e\le w,\quad 2e\le m_A+m_B,\quad
 2e\le d_i+q_i\ (i=A,B),\quad
 x\ge e+r,\quad y\ge e+s,\quad e+r+s\le D. \tag{1}
$$
Approximation means subtracting the gap from each coordinate of any point of either region and clipping at zero gives a point of the other.

**Converse.** Restrict to representatives and enhance their norms to $G$ by degradation, equivalently using unit rows and power $S$. Couple outputs with independent noises. Use block variables and divide information quantities by blocklength and the real/complex factor above. Suppress vanishing Fano terms. Write $Y_i=iX+Z_i$ and $W_i(t)=iX+2^{t/2}Z$ with fresh independent standard noise at each introduction.

Upper bound conditional information about $X$ by linear prediction, Gaussian maximum entropy and Jensen (the average second moment matrix is bounded by $SI$). Extra conditioning independent of the fresh noise given $X$ only lowers these bounds. For unit-noise rows $H$, the prediction error variance bound for $Y_i$ is
$$
 1+iK_H i^*=\frac{F(H+i)}{F(H)},\qquad
 K_H=S(I+S\textstyle\sum_{j\in H}j^*j)^{-1},\quad
 F(H)=1+|H|S+S^2\textstyle\sum_{j<k\in H}\delta(j,k)^2.
$$
This follows by least squares for covariance $SI$ and the two-dimensional determinant expansion, appending a labelled row. For $W_i(t)$ divide the signal term by $2^t$ when computing information. Since $\delta$ is the operator distance between rank-one projectors, $\delta(a,b')\le\delta(a,b)+\delta(b,b')$. Thus $F(B+a)\le12(1+S)2^{d_A}$ and $F(B)\ge(1+S)2^v/2$. Consequently
$$
 I(X;Y_a\mid Y_B)\le q_A+5,\qquad
 I(X;W_a(u)\mid Y_B)\le (q_A-u)^++6.
$$
Here $Y_B$ denotes both outputs. Also for $j=a,a'$,
$$
 I(X;W_a(u)\mid Y_j)\le2,\qquad I(X;Y_j\mid W_a(u))\le u+2.
$$
Indeed projecting one row onto the other gives error variance at most $1+2^u+S\delta(a,j)^2$ before noise normalization. All estimates have swapped versions.

Use either no genie ($T=L$ and $W$ constant), or $W=W_a(D)$ ($T=D$). Set
$$
 p=H(M_1\mid W),\quad h=H(M_2\mid W),\quad c=I(M_1;M_2\mid W),\quad E=p+h-c-T.
$$
For $x+y>L$, $E\ge e-1$ since $I(X;W)\le L-T+1$. Each $I(X;Y_j\mid W)\le T+5$ by projection along a path of at most three edges with $l\le T$. Write
$$
 i_A=\tfrac12\sum_{j\in A}I(X;Y_j\mid M_1,W),\quad
 U_A=W_a(u),\quad z_A=I(X;U_A\mid M_1,W)
$$
and define $i_B,U_B,z_B$ symmetrically. The following inequalities and their swaps each allow 12 units of slack.
$$
 \begin{aligned}
 p+i_A&\le T+12,\\
 2i_A&\ge h-c-q_B+z_A-12,\\
 p+i_A&\le m_A+2i_B+z_A-z_B+c+12.
 \end{aligned}\tag{2}
$$
For the first use Fano. For the second, the two terms in $2i_A$ equal the joint observation information plus $I(Y_a;Y_{a'}\mid M_1,W)$ by noise independence. The latter is at least $z_A-4$ by the chain rule. Indeed with $C=(M_1,W)$, $I(Y_a;Y_{a'}\mid C)\ge I(U_A;Y_{a'}\mid C)-I(U_A;Y_{a'}\mid Y_a,C)\ge z_A-2-2$ by the two prediction bounds and data processing. The joint term is at least $h-c-q_B-5$ by appending $Y_b$ and decoding $M_2$.

For the third, Fano and prediction from $U_A$ give $p+i_A\le u+2+I(X;U_A\mid W)$. The last information is at most $I(X;U_A\mid M_2,W)+z_A+c$ since $I(M_2;U_A\mid W)\le c+I(M_2;U_A\mid M_1,W)$. Appending $Y_B$ bounds the first conditional term by $2i_B-z_B+4+(q_A-u)^++6$ using the same shared-information estimate for pair $B$. This proves (2), including the dependence induced by the genie.

Substitution gives
$$
 p\ge E+c-12,\quad p\ge2E+c-q_A-36,\quad
 p\ge3E+c-m_A-q_B-60.
$$
Use $i_B\le T-h+12$ in the swapped second inequality. For the last bound eliminate $z_A$ from the third using the second, discard $-z_B$, then upper bound $2i_B+i_A$. Adding the two third inequalities gives $2E\le m_A+m_B+48$. Thus $p\ge e+r+c-63$ and similarly for $h$. Without the genie this yields the individual lower constraints up to 63. With $T=D$, adding the bounds in terms of $E$ gives $E+r(E)+s(E)\le D+120$, hence $e+r+s\le D+125$ by the slopes of the maxima.

For $2e\le d_A+q_A$ use only $a,b,b'$ and $W_a(d_A)$ with $T=d_A$. The first bounds and swapped second bound apply, using only $p\le T+12$ for the singleton. They give $2E\le T+q_A+48$. Swap for the other triple. Finally $x,y\le L$ and cooperation of $a,b$ gives $x+y\le\log_2 F(\{a,b\})\le L+w+1$. If the sum exceeds $L$ by at most 140, lower it to $L$ at cost at most 140 per coordinate. Otherwise subtract 70 from each coordinate (both exceed 140), decreasing $e$ by 140 and enforcing all of (1). This proves the outer approximation.

**Achievability.** For $x+y>L$, split message one into independent parts as follows, with the indicated opposing receivers excluded from decoding.
$$
 \begin{array}{c|cccc}
 \text{excluded set}&\varnothing&B&\{b\}&\{b'\}\\\hline
 \text{rate}&x-e-r&e-r&r&r
 \end{array}
$$
Swap for message two with $y,s$. For sums at most $L$ use only the two public parts. A state follows its representative's decoder.

First verify the ideal multiple-access inequalities at either member $j$ of $A$. Assign public parts level $L$, the part excluding $B$ level $q_A$, the two single exclusions levels $l_{jb},l_{jb'}$, and the one decoded nonpublic opposite part level $u$. The sum of any nonempty decoded subset is at most its largest level plus 2. Indeed all decoded rates sum to at most $L$. Without public parts, grouping by how many single exclusions of message one are included, it suffices to check
$$
 0\le r\le e,\quad s\le u,\quad e-r\le q_A,\quad e-r+s\le m_A,
 \quad e\le w,\quad e+s\le d_B,\quad e+r\le d_A,\quad e+r+s\le D.
$$
Here $\max(l_{jb},l_{jb'})\ge d_A-2$ by the triangle inequality, and each is at least $w$. To check the algebra, $m_A+q_B\ge w$ gives $r\le e$. Also $e-q_A\le v$ and $2e-m_A-q_B\le m_B-q_B\le v$, so $r\le v$. For $e+s-r\le m_A$ check the three entries defining $s$ using respectively $r\ge e-q_A$, $r\ge2e-m_A-q_B$, and $2e\le m_A+m_B$ with $r\ge e-q_A$. Finally $e+r\le d_A$ follows from (1) if $d_A=D$. Otherwise $u>d_A$, so $2e\le d_B+q_B=u=m_A$ and $r=(e-q_A)^+$. Now use $2e\le d_A+q_A$. Swapping supplies all remaining checks.

For excluded set $H$ use independent Gaussian codebooks with covariance $K_H/(32\kappa^2)$ in units where the minimum gain is one (power budget $S/\kappa^2$). The eight traces sum to at most half the budget. All actual receivers may degrade to unit gain. Before scaling, $\log_2(1+jK_Hj^*)$ is at least the assigned level minus 2. For a single exclusion use the null direction. For $H=B$ use $F(B+j)\ge(1+S)2^w/2$ and $F(B)\le2(1+S)2^v$. Excluded rows see unscaled power at most one by the inverse formula.

For actual unit row $k$ rotate phase so $S\|k-j\|^2\le2$. Since $K_H\preceq SI$, each unscaled received power is at most twice the other plus 4 in either direction. Thus the two undecoded parts together add at most $12/32$ noise power. Each nonempty decoded subset has Gaussian MAC bound at least its largest level minus $12+\log_2\kappa^2$ by keeping just that stream in the signal sum. Subtract $16+\log_2\kappa^2$ from every part, clipping at zero and dropping empty streams. Every remaining subset loses at least this much, so joint decoding treating excluded parts as noise works. Independent Gaussian random coding averages those parts into independent noise, and a finite union bound and Markov's inequality for power select one code for all states. The loss per message is at most $64+4\log_2\kappa^2$. Downward closure gives the stated gap.

## Verification

First attempt, no prior filenames in this directory. The problem was open with `lean_status: pending` and no paired frozen statement. This is an unverified mathematical argument against the written question. I checked the conditional dependence term $c$, both orders of the pair diameters, and coincident rows. At $S=0$ the polygon is the origin. A shared cross direction gives $w=0$ and only the simplex. For fixed distinct directions all three levels are $L+O(1)$, recovering the usual $4/3$ sum prelog. No numerical evidence is used.

## Dead ends

I tried matching the exact statewise Gaussian bounds by treating each virtual pair as cooperating. That loses the requirement that each member decode alone. Even the individual and weighted pair bounds miss a constraint. In units of $L$, take $w\to1$, $u,v\to1/2$ (two orthogonal centers, offsets $S^{-1/4}$). The bounds $2x+y,x+2y\le 5/2$ in these units allow $x=y=5/6$, whereas the shared observations give $2e\le1$ asymptotically. The proof still spends constants on linear prediction and power allocation. With three separated states per user the two single-exclusion streams do not control leakage at the third. The result gives neither an absolute gap uniform in gain spread nor a gap for arbitrary finite sets.

## References

- Repository checks included `problems/fading-bc-no-csit.md` and `attempts/wiretap-channel-compound-secrecy/2026-12-03-codex-publication-d-audit.md` (fast fading and confidential messages respectively).
- [Gou, Jafar and Wang, arXiv:0909.4177](https://arxiv.org/pdf/0909.4177), introduction and compound BC formulation, including attribution of the two-state DoF result to Weingarten et al.
- [Benammar, Piantanida and Shamai, arXiv:1410.5187](https://arxiv.org/pdf/1410.5187), Theorem 7 and Remark 8 on the two-state versus singleton outer bound.
- [Li, Yang and Shamai, arXiv:1808.01810](https://arxiv.org/pdf/1808.01810), (18)–(23), (79)–(81) and Corollary 3. The covariance and joint decoding method are theirs. Their two-private-receiver guarantee does not directly cover two groups of two.
- Web searches included “compound MISO broadcast capacity constant gap two states”, “compound MISO BC generalized degrees of freedom finite states”, and 2025–2026 searches for compound BC and multigroup multicast rate splitting. I found no matching angle-uniform four-receiver converse in the material checked. I make no priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
