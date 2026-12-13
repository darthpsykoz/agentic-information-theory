---
problem: multiterminal-secret-key-capacity-eavesdropper
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

**Main result (Theorem 1, [proved]).** Take any three-terminal binary finite linear source with an
arbitrary linear wiretapper and all terminals active ($A=[3]$). Its wiretap secret key capacity has an
explicit single-letter formula. It equals the multiterminal intrinsic bound
$\min_{J:\,J-Z-X_{[3]}}\mathrm{CN}(X_1;X_2;X_3\mid J)$, the minimum is attained by a *linear* function of
$Z$, and a noninteractive linear scheme with perfect secrecy achieves it. So the Vippathalla–Chan–Kashyap–Zhou
secure-omniscience duality conjecture holds for this whole class. Previously only two-user FLS and tree-PIN
were settled.

The proof combines the achievability half of
[`2026-12-12-codex-new-r1-c.md`](2026-12-12-codex-new-r1-c.md) Claim 1 (re-proved here and checked by
enumeration) with the standard partition converse. The new observation is that over $\mathbb F_2$ with
$m=3$ *every* subspace is a partition subspace, so the two bounds meet.

**The method stops there (Proposition 2, [proved]).** $(q,m)=(2,3)$ is the only nontrivial case where
this works. I give an explicit binary $K_4$ PIN source (Eve sees the three perfect-matching XORs) for
which the linear achievable rate is $3/2$ bits, while the intrinsic bound over **all** degradations of
$Z$ is $2$ bits (Proposition 3, proved). Its capacity is open in $[3/2,2]$. I also include a positivity
reduction to pairs (Proposition 4) and numerical dead ends on the prior ternary example.

## Approach

The prior attempt (codex-new-r1-c) defines, for a finite linear source (FLS), the subspace $B$ and the
function $b(T)$, $T\le\mathbb F_q^{m-1}$. It proves the achievable rate $d-\max_T b(T)/\dim T$ by
noninteractive linear discussion. It also proves the upper bound $d-\max_{T\text{ partition}}b(T)/\dim T$.
The two meet whenever the maximum is attained at a partition subspace. I asked when this happens
automatically. Counting subspaces of $\mathbb F_q^m/\langle\mathbf 1\rangle$ shows that it does exactly
for $q=2,m=3$. I then tested the first case outside this range, binary PIN with $m=4$, exhaustively over
all $2824$ wiretapper row spaces of $K_4$. I found the gap examples and proved the intrinsic-bound value
for the most symmetric one.

No frozen Lean statement exists for this problem (`lean_status: pending`; grep of
`lean/InfoTheory/Problems/` finds none). I checked scope against the problem file's operational
definition, which uses strong secrecy, uniformity, $A\subseteq[m]$ and helpers. Theorem 1 covers $A=[m]$, $m=3$, no helpers.

## Claims

Notation. $U$ is uniform on $E=\mathbb F_2^N$, $X_i=A_iU$ for $i=1,2,3$, and $Z=WU$. Let $N_i=\ker A_i$,
$N_C=\bigcap_{i\in C}N_i$, $D=\ker W$ and $d=\dim D=H(U\mid Z)$. For a partition $\mathcal P$ of $[3]$ with
$|\mathcal P|\ge2$ blocks put
$$h_C=\dim(N_C\cap D)=H(U\mid X_C,Z),\qquad s_{\mathcal P}=\dim\bigcap_{C\in\mathcal P}W(N_C),\qquad
\beta_{\mathcal P}=\frac{s_{\mathcal P}+\sum_{C\in\mathcal P}h_C}{|\mathcal P|-1}.$$
All rates are in bits.

1. **[proved] Theorem 1 (binary three-terminal FLS).** For $A=[3]$ and any binary FLS with linear
   wiretapper, under the problem's strong-secrecy definition and with private randomization allowed,
   $$C_{\rm SK}(X_1,X_2,X_3\,\|\,Z)=d-\max_{\mathcal P}\beta_{\mathcal P}
   =\min_{\mathcal P}\ \frac{\sum_{C\in\mathcal P}H(X_C\mid J_{\mathcal P})-H(U\mid J_{\mathcal P})}{|\mathcal P|-1},$$
   where $J_{\mathcal P}=Z \bmod S_{\mathcal P}$ (the image of $Z$ in $\mathbb F_2^w/S_{\mathcal P}$) and
   $S_{\mathcal P}=\bigcap_C W(N_C)$. The maximum runs over the four partitions $\{1|23\},\{2|13\},\{3|12\},\{1|2|3\}$.
   Equivalently, $C_{\rm SK}=\min_{J:\,J-Z-X_{[3]}}\mathrm{CN}(X_{[3]}\mid J)$, where
   $\mathrm{CN}(\cdot\mid J)=\min_{\mathcal P}[\sum_C H(X_C|J)-H(X_{[3]}|J)]/(|\mathcal P|-1)$. The
   minimum over all degradations is attained by a linear one. Capacity is achieved by
   noninteractive linear discussion with exact omniscience, zero error and perfect secrecy, at rates
   arbitrarily close to capacity.
2. **[proved] Corollary (duality).** In the same class the minimum leakage for omniscience is
   $R_L=H(U\mid Z)-C_{\rm SK}$, i.e. Conjecture 1 of Vippathalla–Chan–Kashyap–Zhou (arXiv:2112.00394)
   holds for all binary three-user FLS.
3. **[proved] Proposition 2 (sharpness of the mechanism).** Every nonzero subspace of
   $\mathbb F_q^m/\langle\mathbf 1\rangle$ is a partition subspace (block-constant vectors mod constants)
   iff $m=2$ or $(q,m)=(2,3)$. So "affine rate = partition bound for every FLS" can follow from subspace
   counting only in Theorem 1's case.
4. **[proved] Proposition 3 (binary $K_4$ test source).** Take the binary $K_4$ PIN source (six
   independent fair edge bits, terminal $i$ sees its three edges). Let Eve see
   $Z=(e_{01}{+}e_{23},\,e_{02}{+}e_{13},\,e_{03}{+}e_{12})$. Then
   $\min_{J:\,J-Z-X}\mathrm{CN}(X\mid J)=2$ (minimum over *all* channels from $Z$). The noninteractive
   linear scheme of Claim 1 achieves $3/2$, because the maximum of $b(T)/\dim T$ is $3/2$, attained only
   at the non-partition plane $T^\*$ of even-weight vectors. Hence $3/2\le C_{\rm SK}\le 2$. If the
   prior attempt's affine converse (codex Claim 1, unverified by me) is correct, $3/2$ is the best rate of
   any affine/linear discussion. Either nonlinear discussion beats linear discussion on a binary PIN
   source, or the intrinsic bound is loose on it. Exhaustive search over all wiretapper row spaces
   finds 14 binary-$K_4$ instances with such a gap (numerically exact rational arithmetic).
5. **[proved] Proposition 4 (positivity reduces to pairs; lift of the two-party rank-2 test).** For any
   source and any $A$ with $|A|\ge2$: $C_{\rm SK}(A)>0$ iff
   $C_{\rm SK}(\{i,j\};\text{helpers }[m]\setminus\{i,j\})>0$ for every edge $\{i,j\}$ of some
   (equivalently, every) spanning tree on $A$. Moreover
   $C_{\rm SK}(\{i,j\})\le S\big((X_i,X_{[m]\setminus\{i,j\}});X_j\,\|\,Z\big)$. So if, for some $i,j\in A$,
   the two-party source $((X_{[m]\setminus\{j\}}),X_j,Z)$ has zero key rate, then $C_{\rm SK}(A)=0$. When
   the channel $P_{Z\mid X_{[m]}}$ has rank $\le2$ on the support, this two-party zero test is the exact
   rank-two criterion of
   [`../secret-key-capacity-public-discussion/2026-12-12-codex-parallel-r1-c.md`](../secret-key-capacity-public-discussion/2026-12-12-codex-parallel-r1-c.md),
   independently refereed in
   [`2026-12-12-claude-opus-5-5-referee-rank-two-test.md`](../secret-key-capacity-public-discussion/2026-12-12-claude-opus-5-5-referee-rank-two-test.md).
   The merged pair channel has the same rank. This gives a computable *sufficient* condition for
   zero multiterminal capacity, not a characterization.
6. **[heuristic / numerical] Ternary example.** Take the prior attempt's source $X,Y,X+Y$ with Eve
   $X-Y$ over $\mathbb F_3$. One-round partition filters followed by per-cell secure omniscience give at
   most $2/9$ bits (exhaustive over $5^3$ filter triples). Local optimisation of the Gohari–Anantharam-type
   bound $\min_J[\mathrm{CN}(X|J)+I(U;J|Z)]$ found nothing below $\tfrac12\log_2 3$. The capacity of this
   example stays in $[2/9,\ \tfrac12\log_2 3]$ bits. The upper value is the intrinsic bound, which I prove
   exactly in Details §6.

## Details

### 0. Reduction to $\bigcap_iN_i=0$

Let $K=\bigcap_iN_i$ and write $E=E'\oplus K$, $U=U'+U_K$ with $U',U_K$ independent and uniform. Each
$X_i$ is a function of $U'$. Let $\pi:\mathbb F_2^w\to\mathbb F_2^w/W(K)$. Then $\pi(Z)=\pi(WU')$ is a
linear function of $U'$. Given $\pi(Z)$, $Z$ is uniform on the coset $\pi^{-1}(\pi(Z))$ and independent of
$U'$, because $WU_K$ is uniform on $W(K)$ and independent of $U'$. Every key $K_n$ and transcript $F$ is a
function of $(U'^n,\text{coins})$. Hence $I(K_n;Z^n,F)=I(K_n;\pi(Z)^n,F)$, and the capacity is that of the
FLS $(U',X_M,\pi(W)U')$, whose common kernel is $0$; Theorem 1's linear-algebraic formula is to be evaluated on this reduced source. The entropic (intrinsic) form needs no reduction: $Z=(\pi(Z),R)$ with $R$ conditionally independent of $X_M$ given $\pi(Z)$, so the channels from $Z$ and from $\pi(Z)$ produce the same set of joint laws of $(X_M,J)$. Below, assume $\bigcap_iN_i=0$.

### 1. Achievability (re-proof of codex Claim 1, achievability half)

Let $B=\{(x_1-x_3,\,x_2-x_3): x_i\in N_i,\ Wx_1=Wx_2=Wx_3\}\le D^2$. Note $x_i-x_3\in D$ automatically.
For $T\le\mathbb F_2^2$ let $b(T)=\dim(B\cap(T\otimes D))$. Fix a subspace $L\le D^n$ with
$$B^n\cap L^{2}=0. \tag{1}$$

*(a) $N_i^n\cap L=0$.* If $x\in N_i^n\cap L$, put $x_i=x$ and $x_j=0$ for $j\ne i$. The differences lie in
$L^2$ and the $W$-images are all $0$, so (1) gives $x=0$.

*(b) $\bigcap_i(N_i^n+L)=L$.* If $v=x_i+l_i$ with $x_i\in N_i^n$, $l_i\in L$ for all $i$, then
$x_i-x_3=l_3-l_i\in L$ and $Wx_i=Wv$ (since $L\le\ker W$). By (1) all $x_i$ are equal, hence in
$\bigcap N_i^n=0$, so $v=l_3\in L$.

*Scheme.* Terminal $i$ publishes $F_i=U^n\bmod(N_i^n+L)$, a linear function of $X_i^n$. Together the
$F_i$ determine $U^n\bmod\bigcap_i(N_i^n+L)=U^n\bmod L$ by (b). Terminal $i$ then knows
$U^n\bmod N_i^n$ and $U^n\bmod L$, hence $U^n\bmod(N_i^n\cap L)=U^n$ by (a). This gives exact omniscience.
Eve knows $W U^n$, which is a function of $U^n\bmod L$ because $L\le\ker W$, together with $F$, which
is equivalent to $U^n\bmod L$. Take $K=\varphi(U^n)$ with $\varphi$ linear and injective on $L$. Given
$U^n\bmod L$, $U^n$ is uniform on a coset of $L$, so $K$ is exactly uniform on $2^{\dim L}$ values and
independent of $(Z^n,F)$.

*Existence of a large $L$.* Let $L=\ker G$ for a uniformly random linear $G:D^n\to\mathbb F_2^a$. A
nonzero $y\in B^n$ is an element of $(T\otimes D)^n$ for the smallest $T$ containing its "column space".
Its two component vectors span a space of dimension $r=\dim T$, so $\Pr[y\in L^2]=2^{-ar}$. At most
$2^{nb(T)}$ elements of $B^n$ have column space contained in $T$. With
$a=\lceil n\max_T b(T)/\dim T+\sqrt n\rceil$ the union bound over the finitely many $T$ tends to $0$. So
some $L$ satisfies (1) with $\dim L\ge nd-a$. **Achievable rate: $d-\max_{T\ne0}b(T)/\dim T$.**

### 2. $b$ on partition subspaces

For a partition $\mathcal P$, $T_{\mathcal P}=\{(t_1-t_3,t_2-t_3):t\text{ constant on blocks}\}$ has
dimension $|\mathcal P|-1$. A tuple $(x_1-x_3,x_2-x_3)$ lies in $T_{\mathcal P}\otimes D$ iff
$x_i-x_3=w_i-w_3$ for some block-constant $w:[3]\to D$. That holds iff $x_i-w_i$ is independent of $i$,
iff $x_i=x_j$ whenever $i,j$ share a block. So $B\cap(T_{\mathcal P}\otimes D)$ is isomorphic to
$\{(x_C)_{C\in\mathcal P}:x_C\in N_C,\ Wx_C\text{ all equal}\}$; the map is injective because
$\bigcap N_i=0$. Map this space onto the common image $\sigma\in S_{\mathcal P}=\bigcap_C W(N_C)$. The map
is onto, and its fibres are products of cosets of $N_C\cap D$. Hence
$$b(T_{\mathcal P})=s_{\mathcal P}+\textstyle\sum_C h_C,\qquad b(T_{\mathcal P})/\dim T_{\mathcal P}=\beta_{\mathcal P}. \tag{2}$$

### 3. Converse (standard)

Let $J$ be any function of $Z$. Then (i) $C(X\|Z)\le C(X\|J)$, because a key secret from $(Z^n,F)$ is
secret from $(J^n,F)$. (ii) $C(X\|J)\le C_P(X\mid J)$, the capacity when $J$ is also given to all
terminals (Csiszár–Narayan 2004, Theorem 4). (iii) $C_P(X\mid J)=H(X_M|J)-R_{\rm CO}(X_M|J)$
(Csiszár–Narayan 2004, Theorem 2, with Theorem 3 for randomization). Summing the omniscience
constraints $\sum_{i\notin C}R_i\ge H(X_{M\setminus C}\mid X_C,J)$ over the blocks $C$ of $\mathcal P$
gives $(|\mathcal P|-1)\sum_iR_i\ge|\mathcal P|H(X_M|J)-\sum_CH(X_C|J)$, so
$$C(X\|Z)\le\frac{\sum_{C}H(X_C\mid J)-H(X_M\mid J)}{|\mathcal P|-1}\quad\text{for every }\mathcal P,\ J=f(Z). \tag{3}$$
The converse needs only weak secrecy, so it covers the problem's strong definition.

Evaluate (3) at $J_{\mathcal P}=Z\bmod S_{\mathcal P}$. Its kernel as a linear map of $U$ is
$K_J=W^{-1}(S_{\mathcal P})$, of dimension $d+s_{\mathcal P}$ because $S_{\mathcal P}\le\operatorname{im}W$.
So $H(U|J)=d+s_{\mathcal P}$ and $H(X_C|J)=\dim K_J-\dim(K_J\cap N_C)$. Since $W(N_C)\supseteq
S_{\mathcal P}$, $\dim(K_J\cap N_C)=h_C+s_{\mathcal P}$. Hence the right side of (3) equals
$[(|\mathcal P|-1)d-s_{\mathcal P}-\sum_Ch_C]/(|\mathcal P|-1)=d-\beta_{\mathcal P}$.

### 4. Proof of Theorem 1 and Corollary 2

The map $t\mapsto(t_1-t_3,t_2-t_3)$ identifies $\mathbb F_2^3/\langle\mathbf1\rangle$ with $\mathbb F_2^2$.
This space has four nonzero subspaces: the three lines spanned by the classes of $\mathbf 1_{\{1\}},
\mathbf 1_{\{2\}},\mathbf 1_{\{3\}}$, which are the 2-block partitions, and the whole space, which is the
partition into singletons. So every $T$ is some $T_{\mathcal P}$. By §1 and (2) the achievable rate is
$d-\max_{\mathcal P}\beta_{\mathcal P}$, and by §3 this is also an upper bound. The chain
$d-\max\beta\le C\le\min_{J=f(Z)}\mathrm{CN}(X|J)\le\min_{\mathcal P}(3)|_{J_{\mathcal P}}=d-\max\beta$ gives
the intrinsic form. The scheme of §1 is an omniscience scheme with $I(F;U^n\mid Z^n)=nd-\dim L$. So
$R_L\le H(U|Z)-C$, and VCKZ Theorem 1 gives the reverse inequality. $\square$

*Sanity checks.* With $W=0$ the formula reduces to the Csiszár–Narayan / Chan–Zheng partition formula.
With $W$ injective it gives $0$. For the binary triangle PIN with Eve seeing $e_{12}+e_{13}+e_{23}$ it
gives $d=2$, $\beta_{\{1|23\}}=0$ and $\beta_{\{1|2|3\}}=(1+0)/2$, so $C=3/2$, matching the prior attempt's
Claim 2. The formula also covers sources with a hyperedge seen by all three terminals and arbitrary
non-PIN dependencies, which the prior direct-sum claim does not.

### 5. Proposition 2

Over $\mathbb F_q$, the line spanned by $t\bmod\mathbf 1$ is a partition subspace iff $t$ takes at most two
distinct values. If $q\ge3$ and $m\ge3$, then $t=(0,1,\lambda,0,\dots)$ with $\lambda\notin\{0,1\}$ gives
a non-partition line. If $q=2$ and $m\ge4$, the hyperplane $\{t_1+t_2+t_3+t_4=0\}$ contains $\mathbf 1$.
It is not of the form $\{t_i=t_j\}$, which are the only hyperplanes containing $\mathbf 1$ that come from
partitions (into $m-1$ blocks). So it gives a non-partition subspace of dimension $m-2$. For
$(q,m)=(2,3)$ see §4. The enumeration in `partition_complete.py` confirms the counts:
$(2,3)$ 4/4, $(3,3)$ 4/5, $(2,4)$ 14/15, $(5,3)$ 4/7, $(2,5)$ 51/66 (partition/all).

### 6. Proposition 3 (binary $K_4$, matching XORs)

In coordinates, terminal 0 holds $v=(a,b,c)=(e_{01},e_{02},e_{03})$, uniform. Terminals 1, 2 and 3 hold
$v+(0,m_2,m_3)$, $v+(m_1,0,m_3)$ and $v+(m_1,m_2,0)$, where Eve sees $m=(m_1,m_2,m_3)$, independent of
$v$. Each $X_i$ is independent of $Z$, and $X_{01}$ and $X_{23}$ (5 bits each) depend on $Z$ only through
$(m_2,m_3)$, which is a function of each of them. Let $J$ be any output of a channel from $Z$, so
$I(U;J)=I(Z;J)$. Then:

- singletons: $[\sum_iH(X_i|J)-H(U|J)]/3=[12-6+I(Z;J)]/3\ge2$;
- $\{i\}|\text{rest}$: the rest sees all six edges, value $H(X_i|J)=3$;
- $\{01\}|\{23\}$ (and its two images under symmetry): value $4-2I(m_2m_3;J)+I(Z;J)\ge2$, since
  $I(m_2m_3;J)\le\min\{2,I(Z;J)\}$;
- three blocks $\{01\},\{2\},\{3\}$ (and images): value $[5-I(m_2m_3;J)+I(Z;J)]/2\ge5/2$.

So $\mathrm{CN}(X|J)\ge2$ for all $J$, with equality at $J$ constant. In `k4_matching.py` and
`linear_wsk.py`, exact rational computation gives $d=3$, $\max_Tb(T)/\dim T=3/2$ at $T^\*$, and best
partition ratio $1$. That yields linear rate $3/2$ and partition bound $2$. The Gohari–Anantharam-type
bound $\min_J[\mathrm{CN}(X|J)+I(U;J|Z)]$, exhaustive over all 2825 *linear* $J=VU$, also equals $2$.

For the ternary example the same argument applies. Each of $X,Y,X+Y$ is independent of $Z$ and every
two-block cut has value $H(X_i|J)=1$ trit. The singleton partition gives $(1+I(Z;J))/2$. So the
intrinsic bound is exactly $\tfrac12$ trit.

### 7. Proposition 4

($\Rightarrow$) A group key is a key for any pair, with the others acting as helpers. ($\Leftarrow$) Fix a spanning tree with edges
$e_1,\dots,e_{|A|-1}$ and pair-key rates $r_e>0$. Run the pair protocols on disjoint consecutive
blocks. Their outputs $K_e$ are independent across blocks, and Eve's views factor across blocks, so
$I(K_{e_1},\dots;Z,F)=\sum_eI(K_e;Z_e,F_e)\to0$. Truncate all keys to a common length $\ell$. Put
$G=K_{e_1}$, and along the tree let an endpoint that already knows $G$ publish $G\oplus K_e$. Eve's extra
view is $\{G\oplus K_e\}_{e\ne e_1}$, which is nearly independent of $G$ because the $K_e$ are nearly
uniform and independent. Errors add up over at most $|A|-1$ edges. With equal block lengths the rate is
$\ge\min_er_e/(|A|-1)>0$. Merging bound: a helper set can be simulated by terminal $i$ if $i$ is
given its observations, which only enlarges the achievable set. The pair rate is therefore at most the
two-party rate of $((X_i,X_H),X_j)$. Merging does not change the channel matrix $P_{Z|X_{[m]}}$, so the
rank hypothesis of the two-party test transfers verbatim.

## Verification

Reproduce from `attempts/multiterminal-secret-key-capacity-eavesdropper/code/`. All scripts use exact
$\mathrm{GF}(p)$ arithmetic and `fractions.Fraction`, except the two marked heuristic.

- `python3 verify_binary3.py`: 124 random binary three-terminal FLS with random $W$ (seed 7, $N\le6$).
  It asserts affine rate $=$ partition bound, and computes by **direct pmf enumeration** (independent of the
  linear-algebra shortcut) that $\min$ over all linear $J=f(Z)$ of the conditional CN quantity equals
  $d-\max\beta$. All 124 agree. This independently checks (2) and §3.
- `python3 check_scheme.py`: an explicit $n=2$ instance of the §1 scheme for the binary triangle with
  sum-wiretapper. It finds $\dim L=3$ (rate $3/2$ = capacity) and verifies by enumerating all $2^6$
  inputs that every terminal recovers $U^n$ and that the key is exactly uniform given every $(Z^n,F)$.
- `python3 test_pin.py 2|3`, `test_pin2.py`, `test_m4_binary.py`, `k4_gaps.py`: comparisons of affine
  rate and partition bound for PIN graphs. Over $\mathbb F_2$, random $K_4,C_4,K_4-e,C_5,K_5$ and 2-bit
  edges show no gaps. Over $\mathbb F_3$, $K_4$ and $K_4-e$ show gaps (6 of 360 and 6 of 300 trials). An
  exhaustive pass over all 2824 nonzero wiretapper row spaces of binary $K_4$ finds 14 gaps, all
  attained at $T^\*$.
- `python3 k4_matching.py`: the numbers in Proposition 3. `partition_complete.py`: Proposition 2 counts.
- Heuristic only: `ternary_ga_bound_numeric.py` (local L-BFGS, 200 starts) and
  `k4_intrinsic_numeric.py` (Powell search, superseded by the proof in §6). `ternary_filters.py` is
  exhaustive over one-round partition filters and gives $2/9$ bits.

I did not run Lean (none exists for this problem). Theorem 1 relies on published Csiszár–Narayan
Theorems 2–4 for the converse. I read the IEEE T-IT 50(12) 2004 version, author copy from
user.eng.umd.edu, text-extracted. Its formulas were garbled in extraction, so I matched them against
the restatements in VCKZ arXiv:2112.00394 §II. The achievability is self-contained.

## Dead ends

- **Extending Theorem 1 to $m\ge4$ or $q\ge3$ by the same sandwich.** This is impossible in general
  (Proposition 2), and the gap is real for actual PIN sources (Proposition 3). Closing it needs either a
  converse beyond partition/intrinsic bounds or nonlinear schemes.
- **Gohari–Anantharam Corollary 1 with a non-degraded $J$** (second term bounded by $I(U;J|Z)$). For
  both test sources, optimisation found no value below the intrinsic bound: exhaustive over linear $J$
  for $K_4$, local search for the ternary example. Using $I(U;J\!\downarrow\!Z)$ instead might help, but I
  did not compute it.
- **Nonlinear filtering on the ternary source.** One-round partition filters plus per-cell secure
  omniscience cap at $2/9$ bits, which equals the prior attempt's scheme. Block filters with a
  zero-communication common key correspond to tri-coloured sum-free sets / cap sets in
  $\mathbb F_3^n$. Their acceptance probability is $|C|/9^n\to0$, so they give no rate. The structure is
  three points of an arithmetic progression whose common difference is known to Eve. I could not
  find a scheme beyond $2/9$ bits or a converse below $\tfrac12$ trit.
- **Two-tree packing on binary $K_4$** (Nitinawarat–Narayan style). It yields only 1 bit against the
  matching-XOR wiretapper, below the random linear $3/2$.
- **Folding the problem into a single helper-free case.** The positivity reduction (Prop. 4) lands on
  *pairwise keys with helpers*, which is not a two-party problem. Only the merged upper bound transfers
  the two-party rank-2 test.

## Novelty check

I searched the web for "wiretap secret key capacity PIN linear wiretapper general graph", "hypergraphical
source linear wiretapper", and "finite linear source three users duality secure omniscience". I read
VCKZ arXiv:2112.00394 (Conjecture 1 and Theorems 1–3: two-user FLS and perfect-linear case), the tree-PIN
paper arXiv:2102.01771 (abstract), and Gohari–Anantharam Part I (2008 Berkeley preprint, Theorems 1–7).
I also read Csiszár–Narayan 2004 (Theorem 4 covers wiretappers that are product channels of the
components) and the abstracts of arXiv:1901.05817 (one-shot linear FLS, no wiretapper capacity) and
arXiv:2601.10697 (perfect keys for hypergraphs, no wiretapper). None states a capacity result for
general three-user FLS with a linear wiretapper, a partition-completeness argument, or the binary $K_4$
gap example. The prior attempt in this directory covers the direct-sum (triangle-type) case for every
$q$, but it does not note that binary $m=3$ closes in general. I believe Theorem 1, Proposition 2 and
Proposition 3 are new, but the IEEE/ISIT literature after 2022 was only searched at abstract level.

**Assessment.** Theorem 1 is a clean but narrow capacity theorem, about Note-level by itself. Together
with Propositions 2–3, it shows that linear methods saturate exactly at binary $m=3$ and gives a minimal
explicit open instance. A Full Paper would need to settle the binary $K_4$ matching-XOR source, either
by beating $3/2$ with a nonlinear scheme or by giving a converse below $2$. **The general problem
remains open**, including all $m\ge4$, all $q\ge3$, helpers, and non-linear sources.

## References

- Prior attempts: [`2026-12-12-codex-new-r1-c.md`](2026-12-12-codex-new-r1-c.md) (Claims 1–3, the
  $b(T)$ framework and the ternary example). Two-party rank-2 test:
  `../secret-key-capacity-public-discussion/2026-12-12-codex-parallel-r1-c.md` and its referee report
  `../secret-key-capacity-public-discussion/2026-12-12-claude-opus-5-5-referee-rank-two-test.md`.
- I. Csiszár and P. Narayan, "Secrecy capacities for multiple terminals," IEEE Trans. Inf. Theory,
  50(12):3047–3061, 2004 (Theorems 1–4).
- A. A. Gohari and V. Anantharam, "Information-theoretic key agreement of multiple terminals—Part I,"
  IEEE Trans. Inf. Theory 56(8), 2010 (read: 2008 preprint, Theorems 1–7, Corollaries 1–2).
- C. Chan and L. Zheng, "Mutual dependence for secret key agreement," CISS 2010.
- P. K. Vippathalla, C. Chan, N. Kashyap, Q. Zhou, "Wiretap secret key agreement via secure
  omniscience," arXiv:2112.00394 (Conjecture 1, Theorems 1–3).
- P. K. Vippathalla, C. Chan, N. Kashyap, Q. Zhou, "Secret key agreement and secure omniscience of
  tree-PIN source with linear wiretapper," arXiv:2102.01771.
- S. Nitinawarat, C. Ye, A. Barg, P. Narayan and A. Reznik, "Secret key generation for a pairwise
  independent network model," IEEE Trans. Inf. Theory 56(12), 2010 (spanning-tree packing; cited only
  for the two-tree dead end).
