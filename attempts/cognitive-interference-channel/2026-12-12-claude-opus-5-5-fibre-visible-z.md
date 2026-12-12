---
problem: cognitive-interference-channel
date: 2026-12-12
attempter: claude
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I work on cognitive Z channels whose primary link is deterministic but **not
invertible**, $Y_1=g(X_1)$. This is the case the 2026-12-01 Z-class attempt left open
(its Dead ends). It is also the case of the withdrawn claim arXiv:1112.2483v2. The
published version, LMGS IEEE T-IT 2013, settles only the "deterministic and invertible"
case. Results:

- **(a)** An outer bound $\mathcal O^\ast$ valid on every cognitive Z channel (Claim 1). It
  telescopes along $X_1^n$ rather than $Y_1^n$, so its Gel'fand–Pinsker penalty is
  exactly the frozen region's $I(U;X_1\mid V)$.
- **(b)** A fibre-transfer identity (Claim 2). Moving the fibre label $F$ of $X_1$ into the
  common auxiliary turns $\mathcal O^\ast(p)$ into a frozen-region pentagon. The only loss is
  $H(F\mid U,V,Y_2)$, and it falls on the sum rate alone.
- **(c)** A new capacity class $\mathcal D$ (Claim 3): $Y_1=g(X_1)$, and the receiver-2
  output reveals the fibre label noiselessly. On $\mathcal D$, capacity $\subseteq$ frozen
  `rtdInnerBound` is fully proved. With standard achievability the two are equal, so
  the frozen Statement holds on $\mathcal D$.
- **(d)** A uniform sum-rate gap for **every** deterministic-primary-link cognitive Z channel
  (Claim 4). Capacity lies within $\Delta_W\le\log_2(\text{max fibre size})$ bits of the
  frozen region, in sum rate and with coordinatewise domination. A cruder gap
  $\max H(X_1\mid Y_2)$ holds on all cognitive Z channels.
- **(e)** An explicit channel $E_D\in\mathcal D$, certified with exact rationals (Claim 5). It
  lies outside every finite-alphabet capacity class recorded for this problem: BCD,
  very weak, very strong and strong interference, semi-deterministic, the
  $\mathcal Z^\ast$ class of the 12-01 attempt, and LMGS's invertible class.

None of this touches the global Statement, which is still expected to be false through
the broadcast reduction plus Huang–Liu–Liu (`2026-12-07-claude-opus-5-5-lean-bc-reduction.md`).
These results map where the frozen region is right in a genuinely cognitive, non-BC
regime.

## Approach

Research priority 1 (resolve the Statement) is blocked. A proof is ruled out by the BC
reduction plus HLL, and a formal disproof needs a kernel proof of HLL (40). That is a
separate, ongoing project (`attempts/marton-inner-bound-tightness/lean/HLL40/`), and I did
not duplicate it. I therefore took up the most concrete open sub-question in this
directory. In 12-01, on Z channels the frozen region is $\overline{\bigcup_pP_{\rm in}(p)}$
(Claim 1 there), while the Csiszár-sum outer bound gives $P_{\rm out}(p)$ with penalty
$I(U;Y_1\mid V)$. The gap is $I(U;X_1\mid V,Y_1)$, and it was unknown which side moves.

That attempt tried telescoping along $X_1$ and stopped at an $n$-letter equivocation
$H(X_1^n\mid Y_1^n)$. Here I simply bound $I(M_1;Y_1^n)\le H(X_1^n)$. For a deterministic
primary link this costs nothing operationally: decodability makes $H(X_1^n\mid G^n)=o(n)$.
The single-letter loss $H(X_1\mid G,V)$ that remains is then removed by putting the
fibre into $V$. This works exactly when receiver 2 can see the fibre.

## Notation

Lean indexing: Tx1 is primary and knows $M_1$; Tx2 is cognitive and knows $(M_1,M_2)$.
A **cognitive Z channel** has a $Y_1$-marginal $W_1(y_1\mid x_1)$ that does not depend on
$x_2$; $W_2(y_2\mid x_1,x_2)$ is the $Y_2$-marginal. For $p=p(v,u,x_1,x_2)$ on finite
alphabets (outputs via $W$), as in `2026-12-01-claude-opus-5-5-cognitive-z-class.md`:
$$
T=I(X_1;Y_1),\quad A_X(p)=I(U;Y_2\mid V)-I(U;X_1\mid V),\quad
S_X(p)=I(X_1;Y_1\mid V)+I(V;Y_2)+A_X(p),
$$
$$
P_{\rm in}(p)=\{R\in\mathbb R^2_{\ge0}:R_1\le T,\ R_2\le A_X(p),\ R_1+R_2\le S_X(p)\}.
$$
12-01 Claim 1 (proved there): on every cognitive Z channel,
`rtdInnerBound W` $=\overline{\bigcup_pP_{\rm in}(p)}=:\mathcal R(W)$. Write
$\mathcal C(W)$ for `cognitiveICCapacityRegion W`. New here:
$$
S^\ast(p)=H(X_1\mid V)+I(V;Y_2)+A_X(p)=H(X_1\mid U,V)+I(U,V;Y_2),\qquad
\mathcal O^\ast(p)=\{R\ge0:R_1\le T,\ R_2\le A_X(p),\ R_1+R_2\le S^\ast(p)\}.
$$
The second form of $S^\ast$ uses $A_X=I(U;Y_2|V)-H(X_1|V)+H(X_1|U,V)$.

**Deterministic primary link.** $Y_1=g(X_1)$, and $G:=g(X_1)$. A *fibre labelling* is a map
$\varphi$ on $\mathcal X_1$ such that $x_1\mapsto(g(x_1),\varphi(x_1))$ is injective. Write
$F=\varphi(X_1)$, so $X_1\leftrightarrow(G,F)$. Then $T=H(G)$ and
$I(X_1;Y_1\mid V)=H(G\mid V)$. For $p$, let $p'$ be the **same joint law** with the
auxiliaries relabelled $V'=(V,F)$, $U'=(U,F)$.

**Class $\mathcal D$.** A cognitive Z channel with $Y_1=g(X_1)$ is in $\mathcal D$ if some
fibre labelling $\varphi$ and map $c$ satisfy $W_2(y_2\mid x_1,x_2)>0\Rightarrow c(y_2)=\varphi(x_1)$:
receiver 2 sees noiselessly which point of its fibre $X_1$ is. Equivalently, $X_1$ is
determined by $(Y_1,c(Y_2))$, and $c(Y_2)$ by $X_1$.

## Claims

1. **[proved]** (Outer bound $\mathcal O^\ast$.) For every cognitive Z channel,
   $\mathcal C(W)\subseteq\overline{\bigcup_p\mathcal O^\ast(p)}$. The same $p$ also satisfies
   $R_2\le I(X_2;Y_2\mid X_1)$.
2. **[proved]** (Fibre-transfer identities.) Let $Y_1=g(X_1)$ and let $\varphi$ be a fibre
   labelling. For every $p$:
   $$T(p')=T(p),\qquad A_X(p')=A_X(p)+I(U;F\mid V,Y_2),\qquad S_X(p')=S^\ast(p)-H(F\mid U,V,Y_2).$$
   The same identities hold on every cognitive Z channel, noisy $Y_1$ included, with $F$
   replaced by $X_1$ itself, i.e. $V'=(V,X_1)$, $U'=(U,X_1)$.
3. **[proved]** (Capacity class $\mathcal D$.) For $W\in\mathcal D$ and every $p$,
   $\mathcal O^\ast(p)=P_{\rm in}(p')$. Hence $\mathcal C(W)\subseteq\mathcal R(W)$:
   capacity is inside the frozen region, with no achievability input.
   **[sketch]** Equality $\mathcal C(W)=\mathcal R(W)$, i.e. the frozen Statement holds on
   $\mathcal D$, given that $P_{\rm in}(p)$ is achievable on Z channels. That
   achievability is 12-01 Claim 5 [sketch]. Equivalently, it follows from RTD Thm 7's
   published achievability together with the (unverified) frozen = published
   equivalence of `2026-12-05-gemini-4-neon-rtd-published-equivalence.md`. Capacity of
   $\mathcal D$ is therefore $\overline{\bigcup_p\mathcal O^\ast(p)}=\overline{\bigcup_pP_{\rm in}(p)}$.
4. **[proved]** (Uniform sum-rate gap.) Let $Y_1=g(X_1)$ and
   $\Delta_W:=\min_\varphi\max_{p(x_1,x_2)}H(\varphi(X_1)\mid Y_2)\le\log_2\max_y|g^{-1}(y)|$.
   For every $(R_1,R_2)\in\mathcal C(W)$ there is $(R_1',R_2')\in\mathcal R(W)$ with
   $R_1'\le R_1$, $R_2'\le R_2$ and $R_1'+R_2'\ge R_1+R_2-\Delta_W$. On an arbitrary
   cognitive Z channel the same holds with $\Delta'_W:=\max_{p(x_1,x_2)}H(X_1\mid Y_2)$.
5. **[proved]** (Example $E_D$.) Take $X_1=(G,F)\in\{0,1\}^2$, $X_2\in\{0,1\}$,
   $Y_1=G$, $Y_2=(F,\,X_2\oplus N)$ with $N\sim\mathrm{Bern}(\epsilon_{G,F})$, where
   $\epsilon_{00}=0$, $\epsilon_{01}=\epsilon_{10}=1/10$ and $\epsilon_{11}=1/2$. Then
   $E_D\in\mathcal D$. It is **not**:
   - in $\mathcal Z^\ast$ (12-01);
   - deterministic-and-invertible (LMGS 2013);
   - semi-deterministic (RTD Thm VIII.1);
   - BCD, hence not very weak or very strong (RTD Thm VII.1, Remark VII.2);
   - Marić–Yates–Kramer strong interference.

   By Claim 3 its capacity is $\overline{\bigcup_pP_{\rm in}(p)}$. This is certified with
   exact rationals.
6. **[heuristic]** (Slice of $E_D$.) On the slice $R_1=1$, where $G$ must be uniform,
   multistart Powell search over $|V|=2$, $|U|=4$ finds a frozen-region value of
   $R_2=0.713603$.
   - This is strictly above the naive "reveal $G$ through $F=1-G$" scheme,
     $1-h(0.1)=0.531004$.
   - It is strictly below the WVA cap $\max I(X_2;Y_2\mid X_1)=\tfrac12+\tfrac12(1-h(0.1))=0.765502$.
     That cap is a valid upper bound on the capacity slice.

   So the capacity slice of $E_D$ lies in about $[0.7136,0.7655]$. The capacity is
   therefore not one of the evident closed forms; it needs the Claim 3 formula. The
   lower end comes from an explicit distribution evaluated in floating point. It is not
   a certified supremum.

## Details

### Claim 1

Take codes with average joint error $\epsilon_n\to0$ under the Lean criterion. Fano
gives $nR_1\le I(M_1;Y_1^n)+n\delta_n$ and $nR_2\le I(M_2;Y_2^n)+n\delta_n$, with
$\delta_n\to0$. The $-1$ from the floor in $M_i$ is absorbed into $\delta_n$.

- **(F1)** $X_1^n=x_1(M_1)$ and $M_2\perp M_1$, so $I(M_2;X_1^n)=0$.
- **(F2)** On a Z channel, $M_1-X_1^n-Y_1^n$. Hence
  $I(M_1;Y_1^n)\le I(X_1^n;Y_1^n)\le\sum_iI(X_{1i};Y_{1i})$, and also
  $I(M_1;Y_1^n)\le H(X_1^n)$.
- **(F3)** $(M_1,M_2,\text{other times})-(X_{1i},X_{2i})-(Y_{1i},Y_{2i})$.

Let $V_i=(Y_2^{i-1},X_{1,i+1}^n)$ and $U_i=(M_2,V_i)$.

*R2.* By (F1) and the Csiszár-sum identity (the Gel'fand–Pinsker converse, El Gamal–Kim §7.6),
$$I(M_2;Y_2^n)=I(M_2;Y_2^n)-I(M_2;X_1^n)=\sum_i\big[I(U_i;Y_{2i}\mid V_i)-I(U_i;X_{1i}\mid V_i)\big].$$

*Sum.* By (F2),
$I(M_1;Y_1^n)\le H(X_1^n)=\sum_iH(X_{1i}\mid X_{1,i+1}^n)=\sum_i\big[H(X_{1i}\mid V_i)+I(X_{1i};Y_2^{i-1}\mid X_{1,i+1}^n)\big]$.
By the Csiszár-sum identity,
$\sum_iI(X_{1i};Y_2^{i-1}\mid X_{1,i+1}^n)=\sum_iI(X_{1,i+1}^n;Y_{2i}\mid Y_2^{i-1})\le\sum_iI(V_i;Y_{2i})$.
Adding the R2 identity gives
$$n(R_1+R_2)\le\sum_i\big[H(X_{1i}\mid V_i)+I(V_i;Y_{2i})+I(U_i;Y_{2i}\mid V_i)-I(U_i;X_{1i}\mid V_i)\big]+2n\delta_n .$$

*R1.* $nR_1\le\sum_iI(X_{1i};Y_{1i})+n\delta_n$.

*WVA.* $nR_2\le I(M_2;Y_2^n\mid M_1)+n\delta_n\le\sum_iI(X_{2i};Y_{2i}\mid X_{1i})+n\delta_n$, which is standard.

*Single-letterisation.* Let $Q\sim\mathrm{Unif}[n]$ be independent, and put $V=(Q,V_Q)$,
$U=(Q,U_Q)$, $X_j=X_{jQ}$, $Y_j=Y_{jQ}$. By (F3) the law is $p(v,u,x_1,x_2)W$. Then:
- the averages of $H(X_{1i}\mid V_i)$, of $I(U_i;Y_{2i}\mid V_i)$ and of $I(U_i;X_{1i}\mid V_i)$
  are exactly the single-letter terms, since $U\supseteq V\ni Q$;
- the average of $I(V_i;Y_{2i})$ is $I(V_Q;Y_2\mid Q)\le I(V;Y_2)$;
- the average of $I(X_{1i};Y_{1i})$ is $I(X_1;Y_1\mid Q)\le T$, because $Q-X_1-Y_1$ on a Z channel;
- likewise $I(X_2;Y_2\mid X_1,Q)\le I(X_2;Y_2\mid X_1)$.

So $((R_1-2\delta_n)^+,(R_2-2\delta_n)^+)\in\mathcal O^\ast(p_n)$, because $\mathcal O^\ast(p)$
is downward closed in $\mathbb R^2_{\ge0}$. Letting $n\to\infty$ and taking closures
finishes the proof. ∎

*Remark.* For an invertible $g$, $H(X_1\mid V)=I(X_1;Y_1\mid V)$, so
$\mathcal O^\ast(p)=P_{\rm in}(p)$ and capacity is the frozen region. This is the
noiseless / invertible case of LMGS 2009 / 2013, recovered here. $\mathcal O^\ast$ is
probably close to the LMGS 2013 outer bound, but I have read only its abstract (see
Novelty).

### Claim 2

Under $p'$, the joint law of $(V,U,F,X_1,X_2,Y_1,Y_2)$ is unchanged and only the
auxiliary roles change. $T$ depends only on the marginal of $X_1$.

*Penalty term.* $A_X(p')=I(U;Y_2\mid V,F)-I(U;X_1\mid V,F)=I(U;Y_2\mid V,F)-I(U;G\mid V,F)$, because
$X_1\leftrightarrow(G,F)$. Also $I(U;X_1\mid V)=I(U;F\mid V)+I(U;G\mid V,F)$. So
$$A_X(p')-A_X(p)=I(U;Y_2\mid V,F)+I(U;F\mid V)-I(U;Y_2\mid V)=I(U;F,Y_2\mid V)-I(U;Y_2\mid V)=I(U;F\mid V,Y_2).$$

*Sum term.* $S_X(p')=H(G\mid V,F)+I(V,F;Y_2)+A_X(p')$ and
$S^\ast(p)=H(F\mid V)+H(G\mid V,F)+I(V;Y_2)+A_X(p)$. Hence
$$S_X(p')-S^\ast(p)=I(F;Y_2\mid V)+I(U;F\mid V,Y_2)-H(F\mid V)=I(F;U,Y_2\mid V)-H(F\mid V)=-H(F\mid U,V,Y_2).$$

*General Z channels.* With $F:=X_1$, we have $I(X_1;Y_1\mid V,X_1)=0$. The same two
computations give $A_X(p')-A_X(p)=I(U;X_1\mid V,Y_2)$ and $S_X(p')=I(U,V,X_1;Y_2)=S^\ast(p)-H(X_1\mid U,V,Y_2)$. ∎

### Claim 3

On $\mathcal D$, $F=c(Y_2)$ a.s. for every input law. So $H(F\mid U,V,Y_2)=0$ and
$I(U;F\mid V,Y_2)=0$, and Claim 2 gives $\mathcal O^\ast(p)=P_{\rm in}(p')$ exactly. Then
$$\mathcal C\subseteq\overline{\textstyle\bigcup_p\mathcal O^\ast(p)}\subseteq\overline{\textstyle\bigcup_pP_{\rm in}(p)}=\mathcal R ,$$
using Claim 1 and 12-01 Claim 1. Conversely, if each $P_{\rm in}(p)$ is achievable,
$\mathcal R\subseteq\mathcal C$, because $\mathcal C$ is closed and convex by time sharing.
That achievability step is the only [sketch] input.

*Relation to earlier classes.* Suppose $W\in\mathcal D\cap\mathcal Z^\ast$ with some fibre
of size $\ge2$. Membership in $\mathcal Z^\ast$ forces $W_2$ to depend on $x_1$ only
through some $a(x_1)$ recoverable from $Y_1=g(X_1)$, so $a$ is constant on fibres. But
$c(Y_2)$ separates points of a fibre, so $W_2$ differs on them, which is a contradiction.
Hence $\mathcal D\cap\mathcal Z^\ast$ consists of the channels with $g$ injective. Those are
LMGS's invertible class, which is the overlap. ∎

### Claim 4

Take $(R_1,R_2)\in\mathcal O^\ast(p)$ for the $p$ from Claim 1, and set
$\eta:=H(F\mid U,V,Y_2)$. Then $\eta\le H(F\mid Y_2)\le\Delta_W$ for the minimising $\varphi$,
since the input marginal of $p$ is some $p(x_1,x_2)$. By Claim 2:
- $P_{\rm in}(p')$ has the same $R_1$ cap;
- its $R_2$ cap is at least as large;
- its sum cap is $S^\ast(p)-\eta\ge A_X(p')\ge R_2\ge0$.

Lower $R_2$, then if necessary $R_1$, until the sum constraint holds. The total
reduction is $(R_1+R_2-S^\ast+\eta)^+\le\eta$, and the result lies in $P_{\rm in}(p')$.

For a point of the closure, take approximating points, their reduced points and a
convergent subsequence of the reductions, which are bounded. $\mathcal R$ is closed. The
general Z-channel version uses the $F=X_1$ form of Claim 2.

The bound $\Delta_W\le\log_2(\text{max fibre size})$ holds because $F$ given $G$ ranges
over one fibre. Strictly, $H(F\mid Y_2)\le\log_2|\mathrm{range}\,\varphi|$, and $\varphi$ can
take values in $\{1,\dots,\max|g^{-1}(y)|\}$. $\Delta_W$ is a maximum of a concave function
of the input law, since $H(F\mid Y_2)$ is concave in the joint law of $(F,Y_2)$, which is
linear in $p(x_1,x_2)$. So it is computable. ∎

### Claim 5

These are exact rational checks in `code/fibre-visible/fibre_checks.py`, test F3.
- **In $\mathcal D$.** $Y_1=G$ ignores $X_2$, and the first coordinate of $Y_2$ equals $F$ on
  every support point. Take $\varphi(g,f)=f$ and $c(f,z)=f$.
- **Not in $\mathcal Z^\ast$.** By the argument in Claim 3: the fibre $\{(0,0),(0,1)\}$ has
  different $W_2$ rows.
- **Not invertible.** $g$ is 2-to-1.
- **Not semi-deterministic.** The row of $W_2$ at $((0,1),0)$ has two support points.
- **Not BCD.** Take $U$ constant, $F\equiv0$, and $G,X_2$ independent uniform. Then $G$ is
  exactly independent of $Y_2$, so $I(U,X_1;Y_2)=0<1=I(U,X_1;Y_1)$. The very weak and
  very strong regimes are contained in BCD.
- **Not MYK strong.** $I(X_2;Y_1\mid X_1)=0$. At $X_1=(0,0)$ with $X_2$ uniform,
  $Y_2=(0,X_2)$ is noiseless, so $I(X_2;Y_2\mid X_1)=1>0$.

## Verification

`attempts/cognitive-interference-channel/code/fibre-visible/fibre_checks.py` (numpy,
scipy, seed 20261212). Output is recorded in `code/fibre-visible/run_output.txt`.
- **F1.** The two identities of Claim 2 on 200 random deterministic-$Y_1$ Z instances with
  the fibre *not* visible. Random $|V|\le3$, $|U|\le4$, $|F|\le3$, $|Y_2|\le4$. Max error
  $3.1\times10^{-15}$.
- **F2.** $\mathcal O^\ast(p)\subseteq P_{\rm in}(p')$ on 200 random class-$\mathcal D$ instances
  ($Y_2=(F,Z)$ with random $Z$-law). Max excess $1.8\times10^{-15}$. As Claim 3 predicts,
  the two pentagons coincide.
- **F3.** Claim 5, exact rationals: CERTIFIED.
- **F4.** Claim 6, heuristic. 30 starts, Powell, $|V|=2$, $|U|=4$, $G$ uniform by
  construction. Best value 0.713603. Baselines: 0.531004 and cap 0.765502. Runtime is a
  few minutes; the run went through the shared job-slot wrapper.

These are floating-point checks of the algebra. The proofs are in Details. No Lean
formalisation was attempted. The converse is operational and would need the Fano /
Csiszár-sum machinery in `Bridge`, which is out of scope for this budget. The
identities of Claim 2 are finite chain-rule identities and could be formalised against
Core `condMutualInfo`. That is a reasonable follow-up.

Not independently reviewed; status `unverified`.

## Dead ends

- **Two-letter fibre relabelling as a counterexample route.** On $W^{\otimes2}$ one can set
  $F_a=G_b$ and $F_b=G_a$. Each letter's fibre then looks random, yet $X_1^2$ is a
  function of $G^2$, so the penalty $I(U;X_1^2\mid V)$ equals $I(U;G^2\mid V)$. I hoped this
  would beat every single-letter $P_{\rm in}$ and give a non-BC counterexample with a
  small certificate. It does not obviously do so. Correlating $U_a$ with $F_a=G_b$ is
  charged through $I(U;G_b)$. The scheme also loses $I(Y_{2a};Y_{2b})$ through the
  cross-letter correlation. On $\mathcal D$, Claim 3 shows multi-letter frozen regions
  cannot beat the single-letter one, since the latter is capacity. Off $\mathcal D$ I
  did not complete the analysis.
- **Telescoping along $Y_1$ while charging $I(U;X_1\mid V)$.** This is the 12-01 dead end. It
  is circumvented rather than solved: Claim 1 gives up the $Y_1$-telescoping. The
  residual $H(F\mid U,V,Y_2)$ in Claim 2 is exactly what remains open off $\mathcal D$.
- **Which side of the 12-01 gap moves.** On $\mathcal D$ the frozen region is capacity. So
  wherever $\overline{\bigcup(P_{\rm out}\cap\mathrm{WVA})}$ exceeds it on a channel in
  $\mathcal D$, the 12-01 outer bound is the loose side. I did not certify such a strict
  instance. That needs an upper bound on a supremum over unbounded auxiliaries.

## Novelty check

Where I looked:
- arXiv:0812.0617 (LMGS 2009, noiseless component), read in the 12-01 attempt;
- the arXiv:1112.2483 abstract page: v1 claims capacity for deterministic
  non-interfered links, and v2 is withdrawn;
- bibliographic records of N. Liu, I. Marić, A. Goldsmith, S. Shamai, "Capacity bounds
  and exact results for the cognitive Z-interference channel," IEEE T-IT 59(2):886–893,
  2013. Per its abstract, capacity is settled there only when the non-interfered link is
  "deterministic and invertible". I have not read its full text;
- web searches (2026-12-12) for cognitive Z-interference capacity with a deterministic
  primary link;
- RTD 2011 (semi-deterministic class: deterministic $Y_2$, a different condition);
- the related 12-03 tagged-channel attempts in this directory. Those give receiver 2 a
  noisy view of $X_1$, but on non-Z channels with a broadcast core, and they do not
  produce this class.

What I believe is new:
- the class $\mathcal D$ (non-invertible deterministic primary link, fibre visible at
  receiver 2) and its capacity;
- the fibre-transfer identity;
- the uniform $\Delta_W$ sum-rate gap for all deterministic-primary-link cognitive Z
  channels.

What may not be new: $\mathcal O^\ast$ itself (Claim 1) is a routine Csiszár-sum
converse. It may coincide with or be implied by the LMGS 2013 outer bound, which I have
not read in full.

## References

- Prior attempts: `2026-11-26-claude-opus-5-5-audit-and-bc-reduction.md` (constraint table),
  `2026-12-01-claude-opus-5-5-cognitive-z-class.md` (frozen region on Z channels, $\mathcal Z^\ast$,
  the gap this file addresses), `2026-12-02-codex-open-network.md`,
  `2026-12-03-codex-attack-cognitive.md`, `2026-12-03-codex-wave-cognitive.md`,
  `2026-12-05-gemini-4-neon-rtd-published-equivalence.md`, `2026-12-05-sol-lit-audit.md`,
  `2026-12-07-claude-opus-5-5-lean-bc-reduction.md`.
- N. Liu, I. Marić, A. Goldsmith, S. Shamai, "The capacity region of the cognitive
  Z-interference channel with one noiseless component," arXiv:0812.0617, 2009.
- N. Liu, I. Marić, A. Goldsmith, S. Shamai, "Capacity bounds and exact results for the
  cognitive Z-interference channel," IEEE Trans. Inf. Theory 59(2):886–893, 2013
  (arXiv:1112.2483v1; v2 withdrawn).
- S. Rini, D. Tuninetti, N. Devroye, IEEE Trans. Inf. Theory 57(7):4087–4109, 2011.
- I. Marić, R. Yates, G. Kramer, IEEE Trans. Inf. Theory 53(10):3536–3548, 2007.
- A. El Gamal, Y.-H. Kim, *Network Information Theory*, 2011, §7.6 (Csiszár sum identity).
