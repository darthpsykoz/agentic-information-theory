---
problem: dirty-mac-independent-states
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The Gaussian value $C_\infty(P,N)$ is still open. I checked both earlier attempts. Their
bounds reproduce, but two side claims are mislabelled. I also show that the
score/estimation inequalities they introduced cannot push the symmetric outer bound below
Gemini's $U(p)$.

The main new result concerns the **noisy** binary doubly dirty MAC
$Y=X_1\oplus X_2\oplus S_1\oplus S_2\oplus Z$ with $Z\sim\mathrm{Bern}(\varepsilon)$.
The catalog lists it as solved by Philosof–Zamir, but their paper treats only $Z=0$, and
the extension of their converse to noise is loose. I prove that the capacity region is
$R_1+R_2\le k^*_\varepsilon(\min(q_1,q_2))$, where $k^*_\varepsilon$ is the
single-user binary dirty-paper capacity
$\operatorname{u.c.e.}[h(q)-h(\varepsilon)]^+$. The converse is an elementary
"folding" bound, which also covers the common-message case. Achievability follows from
Padakandla–Pradhan nested coset codes.

The same argument gives a general upper bound for additive doubly dirty MACs over any finite
abelian group: the single-user dirty-paper capacity, given by a per-letter "folding"
formula. Over $\mathbb F_5$ I certify, in exact rational arithmetic, a noise law for which
*partial folds* strictly beat the full fold. That is the finite-field analogue of Costa's
$\alpha<1$ and of the Gaussian half-unit loss $\tfrac12\log(\tfrac12+P/N)$, so the
argument stops there. Such channels make a computable discrete testbed for the open
Gaussian problem.

## Approach

Priority 1, the Gaussian $C_\infty$. I audited the two earlier converses
(`2026-12-12-codex-new-r1-b.md`, `2026-12-12-gemini.md`). I then tried to combine Gemini's
score-assisted estimation bounds (its Claim 3a) with its perturbation family (Claims 1–2) at
equal powers. That fails for a structural reason (Dead end 1).

Priority 2. The Gaussian gap comes from the *self-noise* left when two users each partially
fold their state. In the binary case there is no partial fold: a deterministic map on
$\mathbb F_2$ is either a bijection or a constant. I first checked whether the noisy binary
case had in fact been solved. It had not. Philosof–Zamir set $Z=0$ explicitly, and the
noisy extension of their estimation converse only gives $h(q\star\varepsilon)-h(\varepsilon)$.
I then proved a sharp converse by applying a Csiszár-sum identity to the entropy of the folded
state plus noise, followed by a per-letter decomposition of the encoder into deterministic maps.
Over larger alphabets the same per-letter functional sees partial folds, and I tested
whether they ever help.

## Claims

Notation: logarithms are base 2, $h$ is the binary entropy, $a\star b=a(1-b)+(1-a)b$, and
$0\le\varepsilon<\tfrac12$. Define $q_c=q_c(\varepsilon):=1-2^{-h(\varepsilon)}$ and
$$k^*_\varepsilon(q)=\begin{cases} q\log\frac{1-q_c}{q_c}, & 0\le q\le q_c,\\ h(q)-h(\varepsilon), & q_c\le q\le \tfrac12,\end{cases}$$
extended to $[0,1]$ by $\bar k(w):=k^*_\varepsilon(\min(w,1-w))$. For $\varepsilon=0$ this gives $q_c=0$ and $k^*=h$.

1. **[proved]** *(Closed form.)* $k^*_\varepsilon$ is the upper concave envelope of
   $[h(q)-h(\varepsilon)]^+$ on $[0,\tfrac12]$. It is the binary dirty-paper capacity
   computed by Pradhan–Chou–Ramchandran (Lemma 2, "$k^*(W)$"). The tangent point is exactly
   $q_c=1-2^{-h(\varepsilon)}\in(\varepsilon,\tfrac12)$, and $\bar k$ is concave on $[0,1]$.

2. **[proved]** *(Per-letter folding lemma.)* Let $(S,X)$ be any pair of binary random
   variables, $Z\sim\mathrm{Bern}(\varepsilon)$ independent of $(S,X)$, and $T=S\oplus X\oplus Z$. Then
   $$H(S)-H(T)\le \bar k(P[X=1]).$$

3. **[proved]** *(Multi-letter folding bound.)* Let $S^n$ be i.i.d. $\mathrm{Bern}(\tfrac12)$,
   $Z^n$ i.i.d. $\mathrm{Bern}(\varepsilon)$ independent of $S^n$, $X^n$ any (possibly
   randomized) function of $S^n$ independent of $Z^n$, and $T^n=S^n\oplus X^n\oplus Z^n$. Then
   $$n-H(T^n)\le n\,\bar k\big(\tfrac1n E\,w_H(X^n)\big).$$

4. **[proved]** *(Capacity of the noisy binary doubly dirty MAC.)* Take
   $Y=X_1\oplus X_2\oplus S_1\oplus S_2\oplus Z$ with $S_k$ i.i.d. Bern$(\tfrac12)$, $Z$ i.i.d.
   Bern$(\varepsilon)$, all independent, encoders $X_k^n=f_k(M_k,S_k^n)$, and expected-cost
   constraints $\frac1n E\,w_H(X_k^n)\le q_k\le\tfrac12$. The capacity region is
   $$\mathcal C=\{(R_1,R_2)\ge0:\ R_1+R_2\le k^*_\varepsilon(\min(q_1,q_2))\}.$$
   The converse also bounds the common-message rate. For $\varepsilon=0$ this is
   Philosof–Zamir's Theorem 1.

5. **[proved]** *(The new converse is strictly tighter.)* For $0<\varepsilon<\tfrac12$ and
   $0<q<\tfrac12$, $k^*_\varepsilon(q)<h(q\star\varepsilon)-h(\varepsilon)$. The right-hand
   side is what Philosof–Zamir's converse chain (10)–(15) gives once the noise is included.

6. **[proved, using Philosof–Zamir Thm 2]** *(Loss of single-letter characterization with
   noise.)* The best known single-letter (Jafar/Gel'fand–Pinsker random-binning) sum rate of
   the noisy channel is at most $B(q)=\operatorname{u.c.e.}[2h(q)-1]^+$. Hence it is
   strictly below capacity whenever $k^*_\varepsilon(q)>B(q)$. This holds for every
   $\varepsilon<\varepsilon_0\approx0.0370$ and all small enough $q>0$. At
   $(\varepsilon,q)=(\tfrac1{100},\tfrac1{10})$ the gap is at least $0.1297$ bit, and at
   $(\tfrac1{50},\tfrac3{20})$ it is at least $0.0809$ bit. Both are rational-interval
   certificates.

7. **[proved]** *(Finite abelian groups: single-user folding formula and DMAC upper bound.)*
   Let $G$ be a finite abelian group, $S\sim\mathrm{Unif}(G)$ i.i.d., $Z$ i.i.d. with any
   law on $G$, and input cost $\kappa:G\to[0,\infty)$ with $\kappa(0)=0$. Put
   $$F(w)=\sup\{H(\sigma)-H(g(S_0)+Z):\ \sigma\in\mathcal P(G),\ g:G\to G,\ E_\sigma\kappa(g(S_0)-S_0)\le w\}$$
   (with $S_0\sim\sigma$ independent of $Z$), and let $\hat F$ be its least concave
   nondecreasing majorant. Then:
   - (a) the single-user dirty-paper capacity of $Y=X+S+Z$ is $\hat F(w)$;
   - (b) the sum capacity, and even the common-message capacity, of the doubly dirty MAC
     $Y=X_1+X_2+S_1+S_2+Z$ is at most $\min(\hat F_1(q_1),\hat F_2(q_2))$;
   - (c) for $G=\mathbb F_p$ with Hamming cost, the full-fold rate
     $K(w)=\operatorname{u.c.e.}[h(w)+w\log(p-1)-H(Z)]^+$ is achievable on the DMAC at
     $w=\min(q_1,q_2)$. Its tangent point is $w_c=1-2^{-H(Z)}$.

   Claim 4 is the case $p=2$, where $\hat F=K$.

8. **[proved, rigorous rational arithmetic]** *(Partial folds matter beyond the binary case.)*
   Over $\mathbb F_5$ with Hamming cost and $Z=(\tfrac12,\tfrac3{10},\tfrac1{10},\tfrac1{20},\tfrac1{20})$,
   take the map $g=(0,4,4,4,4)$ and the law
   $\sigma=(0.1992,0.1728,0.1728,0.1728,0.2824)$. This gives
   $\hat F(c)\ge H(\sigma)-H(g(S_0)+Z)\ge0.378951>0.368964\ge K(c)$ at cost $c=0.5184$. So the
   single-user upper bound of Claim 7 exceeds the full-fold linear-code rate by at least
   $0.0100$ bit, and the binary argument cannot settle this channel. Whether the DMAC sum
   capacity at this point lies strictly below $\hat F$ is open. That is the finite-field
   analogue of the open Gaussian problem.

9. **[conjectural — REFUTED by `2026-12-13-claude-opus-5-5-referee-noisy-binary.md`: over $\mathbb F_3$ with $Z=(1/200,0,199/200)$, $g=(0,1,0)$, $\sigma\approx(0.8565,0.1298,0.0137)$ the partial fold beats $K$ by $0.00217$ bit, exact rationals]** Over $\mathbb F_3$ with Hamming cost, $\hat F=K$ for every noise law, so
   the ternary noisy doubly dirty MAC would have sum capacity $K(\min(q_1,q_2))$. The evidence
   is in Verification (V5).

10. **[proved]** *(Dead end for the Gaussian converse; see Dead ends.)* At equal powers there
    is a point $(j,E_1,E_2)=(t_*p,-t_*p,-t_*p)$ satisfying every constraint used in
    `2026-12-12-gemini.md`: Claims 1, 2(c), 3(a), three-vector Bessel and 4(a). At that point
    every perturbation bound is $\ge U(p)$ and every score-assisted estimation bound equals
    $\tfrac12\ln(1+p)$. Combining those inequalities therefore cannot improve on $U(p)$.

11. **[proved]** *(Audit findings and corrections.)*
    - (a) The gap peaks of the earlier attempts reproduce: $0.07802$ bit at $p\approx1.11$
      (codex) and $0.07198$ bit at $p\approx1.079$ (gemini).
    - (b) The verification script in `2026-12-12-gemini.md` fails as committed: Markdown
      turned the leading `*` of continuation lines into `- `. Once fixed it passes.
    - (c) Gemini's Claim 4(a) "single-user tightness" sentence is a sketch, not a proof.
    - (d) The catalog's binary bullet and its "pitfall" formula are not supported by the cited
      papers.
    - (e) In PZEK arXiv v1, the low-SNR inner slope "0.425·P/N" should read $0.3346\,P/N$.

## Details

**Claim 1.** Since $h(q)-qh'(q)=-\log(1-q)$ is strictly increasing, the line through the
origin tangent to $h-h(\varepsilon)$ touches it at the unique $q_c$ with
$-\log(1-q_c)=h(\varepsilon)$. Its slope is $h'(q_c)=\log\frac{1-q_c}{q_c}$. Since
$h(\varepsilon)>-\log(1-\varepsilon)$ for $\varepsilon<\tfrac12$, $q_c>\varepsilon$. Because
$h-h(\varepsilon)$ is concave, the envelope is this line on $[0,q_c]$ and the function itself
on $[q_c,\tfrac12]$. The reflection $\bar k$ is concave because $k^{*\prime}(\tfrac12^-)=0$.
The formula agrees with Pradhan–Chou–Ramchandran's $C^*(W)=k^*(W)$, but nothing below
depends on that agreement.

**Claim 2.** Realize $p_{X|S}$ as a mixture of the four deterministic maps
$\{0,1,\mathrm{id},\overline{\mathrm{id}}\}$. Choose $\Theta=(f(0),f(1))$ with
$P(\Theta=(a,b))=p(a|0)p(b|1)$, independent of $S$, set $X=f_\Theta(S)$, and keep $Z$
independent of $(S,\Theta)$. Since $H(S|\Theta)=H(S)$ and $H(T|\Theta)\le H(T)$,
$$H(S)-H(T)\le\textstyle\sum_\theta P(\theta)\,[H(S|\theta)-H(T|\theta)].$$
Let $\sigma=P(S=1)$ and $w_\theta=P(X=1|\theta)$, so that $\sum_\theta P(\theta)w_\theta=P(X=1)$.
- If $f_\theta\equiv c$, then $T=S\oplus c\oplus Z$. Since $\sigma\star\varepsilon$ lies between
  $\sigma$ and $1-\sigma$, $h(\sigma\star\varepsilon)\ge h(\sigma)$, so the term is
  $\le0\le\bar k(w_\theta)$.
- If $f_\theta=\mathrm{id}$, then $T=Z$, $w_\theta=\sigma$ and the term is $h(w_\theta)-h(\varepsilon)$.
- If $f_\theta=\overline{\mathrm{id}}$, then $T=1\oplus Z$, $w_\theta=1-\sigma$ and the term
  is again $h(w_\theta)-h(\varepsilon)$.

In every case the term is $\le\bar k(w_\theta)$, because $\bar k\ge h-h(\varepsilon)$ on $[0,1]$.
Concavity of $\bar k$ (Jensen) finishes the proof. $\square$

**Claim 3.** Put $U_i=(T^{i-1},S_{i+1}^n)$. By the chain rule and the Csiszár sum identity,
$\sum_i I(S_{i+1}^n;T_i|T^{i-1})=\sum_i I(T^{i-1};S_i|S_{i+1}^n)=\sum_i I(U_i;S_i)$. The
last equality holds because $S_i\perp S_{i+1}^n$. Hence
$$H(T^n)=\sum_i[H(T_i|U_i)+I(U_i;S_i)],\qquad n=H(S^n)=\sum_i[H(S_i|U_i)+I(U_i;S_i)],$$
so $n-H(T^n)=\sum_i[H(S_i|U_i)-H(T_i|U_i)]$ exactly. Given $U_i=u$, $Z_i$ is independent of
$(S_i,X_i)$, since $U_i$ involves only $Z^{i-1}$. Claim 2 applied to the conditional law
gives $H(S_i|U_i=u)-H(T_i|U_i=u)\le\bar k(P[X_i=1|U_i=u])$. Averaging over $u$ and $i$ and
applying Jensen gives $n\bar k(\frac1n\sum_iP[X_i=1])$. $\square$

**Claim 4, converse.** By Fano, $n(R_1+R_2)\le I(M_1M_2;Y^n)+n\epsilon_n$. Then
$I\le n-H(Y^n|M_1,M_2)\le n-H(Y^n|M_1,M_2,S_2^n)=n-H(T_1^n|M_1)$, where
$T_1=S_1\oplus X_1\oplus Z$. The last step holds because, given $(M_1,M_2,S_2^n)$, $Y^n$ is
$T_1^n$ shifted by the known vector $f_2(M_2,S_2^n)\oplus S_2^n$, and $(M_1,S_1^n,Z^n)$ is
independent of $(M_2,S_2^n)$.

For each $m_1$, Claim 3 applies with $X^n=f_1(m_1,S_1^n)$, because $S_1^n$ and $Z^n$ are
independent of $M_1$. So $n-H(T_1^n|M_1=m_1)\le n\bar k(q_{m_1})$, where
$q_{m_1}=\frac1nE[w_H(X_1^n)|M_1=m_1]$. Jensen on $\bar k$ and monotonicity of $\bar k$ on
$[0,\tfrac12]$ give $R_1+R_2\le k^*_\varepsilon(q_1)+\epsilon_n$. By symmetry the same holds
with $q_2$. For a common message $W$, replace $(M_1,M_2)$ by $W$: given $W$, $T_1$ is still
independent of $S_2^n$.

**Claim 4, achievability.** Padakandla–Pradhan (arXiv:1301.5655v4, Def. 10, Thm 4) prove that
$R_1+R_2\le\min\{H(V_1|S_1),H(V_2|S_2)\}-H(V_1\oplus V_2|Y)$ is achievable for any test
channel in $\mathcal D_f(\tau)$ with $V$ a finite field. Their encoders are nested coset codes
sharing one inner code, and the decoder decodes the sum.

Take $V=\mathbb F_2$, $q'\in[q_c,\min(q_1,q_2)]$, and $X_j\sim\mathrm{Bern}(q')$ independent
of $S_j$, with $V_j=S_j\oplus X_j$. Then $X_j$ is a deterministic function of $(S_j,V_j)$, as
condition (iv) requires, and $H(V_j|S_j)=h(q')$. Since $V_1\oplus V_2$ is uniform and
independent of $Z$, $Y$ is independent of $Z$, so
$H(V_1\oplus V_2|Y)=H(Z|Y)=h(\varepsilon)$. This achieves $h(q')-h(\varepsilon)$, with every
split $(R_1,R_2)$ allowed by (12).

If $\min(q_1,q_2)<q_c$, time-share with silence: both users silent, the decoder ignores those
slots, and the expected cost is linear in the time-sharing fraction. That gives the linear part
of $k^*$.

A direct construction follows the Philosof–Zamir coset-leader scheme with the fine code
replaced by a code that is good for BSC$(\varepsilon)$, as in Zamir–Shamai–Erez binary dirty
paper. It also handles per-codeword weight constraints, but I only sketch it.

**Claim 5.** On $[q_c,\tfrac12)$: $q\star\varepsilon\in(q,\tfrac12)$, so
$h(q\star\varepsilon)>h(q)$. On $(0,q_c]$: $q\mapsto h(q\star\varepsilon)-h(\varepsilon)$ is
concave, vanishes at $0$, and at $q_c$ strictly exceeds $k^*(q_c)$, so it lies strictly above
the chord, which is $k^*$.

The comparison bound itself: rerunning PZ's (10)–(15) with $H(Y|W,S_1,S_2)=nh(\varepsilon)$
gives $n R\le -nh(\varepsilon)+H(S_2|W,Y,S_1)\le n[h(q_2\star\varepsilon)-h(\varepsilon)]$.
For example, at $\varepsilon=0.1$, $q=0.25$ ($q_c\approx0.2775$) the new value is
$k^*=0.3451$ bit against $h(0.3)-h(0.1)=0.4123$ bit.

**Claim 6.** For a fixed test channel, $Y=Y_0\oplus Z$ with $Z$ independent of everything, so
$U_1-(U_2,Y_0)-Y$ and $(U_1,U_2)-Y_0-Y$ are Markov chains. Every mutual information in
Jafar's pentagon (PZ eq. (6)) can only shrink when $Y_0$ is replaced by $Y$, and the cost
constraints are unchanged. So the noisy single-letter region sits inside the noiseless one.
PZ Theorem 2 bounds the noiseless sum by $B(q)=\operatorname{u.c.e.}[2h(q)-1]^+$, which equals
$C^*q$ for $q\le q^*=1-1/\sqrt2$.

$k^*_\varepsilon(q)>B(q)$ for small $q$ exactly when the initial slope satisfies
$\log\frac{1-q_c}{q_c}>C^*=\frac{2h(q^*)-1}{q^*}\approx2.543$. That inequality holds exactly when
$\varepsilon<\varepsilon_0\approx0.03702$. For $\varepsilon=0.01$ the gap is positive on
$(0,0.334]$, and for every $\varepsilon<\varepsilon_0$ it is largest at
$q=1/(1+2^{C^*})\approx0.1464$, where $h'(q)=C^*$.

The certificates use exact rational arithmetic with rigorous logarithm bounds. They use
$k^*\ge h(q)-h(\varepsilon)$ and $B(q)\le s q$, where $s\ge2h'(\tilde w)$ for a rational
$\tilde w=0.29<q^*$. The line $s q$ majorizes $2h-1$ by concavity and the identity
$2h-2wh'=-2\log(1-w)\le1$ for $w\le q^*$.

This is a weak use of the single-letter bound: a direct noisy analogue of PZ Theorem 2 would
widen the region, but I did not attempt it.

**Claim 7.**

(a), converse. The identity in Claim 3 holds verbatim with $\log|G|$ in place of 1, for each
message $m$, with $U_i=(T^{i-1},S_{i+1}^n)$. Given $U_i=u$, decompose $p_{X_i|S_i,U_i=u}$ into
deterministic maps $x=f_\theta(s)$ with $\Theta$ independent of $S_i$. Each term
$H(S_i|u,\theta)-H(T_i|u,\theta)$ is at most $F$ of its conditional cost, with $g=\mathrm{id}+f_\theta$.
Concavity and monotonicity of $\hat F$ finish the converse:
$nR\le I(M;T^n)\le n\log|G|-H(T^n|M)$.

(a), achievability. Use the symmetrized Gel'fand–Pinsker auxiliary $U=C\sim\mathrm{Unif}(G)$,
with $S=C+S_0$, $S_0\sim\sigma$ independent of $C$, and $X=g(S_0)-S_0$. Then $S$ is uniform,
$X$ is a function of $(U,S)$, and $T=C+g(S_0)+Z$ is uniform. So
$I(U;Y)-I(U;S)=H(S|U)-H(T|U)=H(\sigma)-H(g(S_0)+Z)$. Time-sharing gives the envelope.

(b) Same as Claim 4's converse, with $H(Y^n)\le n\log|G|$.

(c) The full fold ($g$ constant) gives $\max_\sigma H(\sigma)=h(w)+w\log(p-1)$ at Hamming
cost $w$. Achievability uses PP Thm 4 with $V_j=S_j+X_j$, where $X_j$ is independent of
$S_j$, $P(X_j=0)=1-w$, and $X_j$ is uniform on the nonzero elements otherwise. Then
$H(V_1+V_2|Y)=H(Z)$ as before. The tangent point follows from
$\phi-w\phi'=-\log(1-w)$ with $\phi(w)=h(w)+w\log(p-1)$, which gives $w_c=1-2^{-H(Z)}$.

For $p=2$, Claim 2 is exactly $F\le K=k^*$.

**Claim 8.** Certificate D2 in the code works in exact rational arithmetic. It uses
$K(c)\le s c$ with $s\ge\phi'(\tilde w)$ at $\tilde w=0.7095$. The script checks
$-\log(1-\tilde w)\le H(Z)$ rigorously, so $\tilde w\le w_c$. A second noise law,
$Z=(0.9,0.05,0,0,0.05)$, gives a float excess of $0.0174$ bit with the map
$g=(0,1,0,0,4)$. Over $\mathbb Z_4$ (a group but not a field) float probes give excesses up
to $0.149$ bit.

A float Lagrangian evaluation, $\min_\lambda[\lambda c+\max_{g,\sigma}(\cdot-\lambda\,\mathrm{cost})]$
over 10 values of $\lambda$ and all non-bijective maps, gives $\hat F(0.5184)\approx0.3790$. So
the certified point is essentially the single-user optimum, against $K=0.3674$.

Not computed: the PP coset-code rate with *partial-fold* test channels for two users,
$\sup[H(\sigma)-H(g(S_{01})+g(S_{02})+Z)]$, which is the analogue of PZEK's
$\tfrac12\log(\tfrac12+P/N)$. The run was too slow and I stopped it. So the best known
achievable rate for this channel may lie above $K$. The gap is certified only between $K$ and
$\hat F$, not between the best known scheme and $\hat F$.

**Interpretation [heuristic].** The binary case closes because the per-letter optimum is a
*full fold*: given $U$, $S\oplus X$ is constant. Two users folding onto a *common* linear code
then add no self-noise. When partial folds are per-letter optimal (the Gaussian with Costa
$\alpha<1$; $\mathbb F_5$ in Claim 8), two independent partial folds add two self-noises. This
is the source of PZEK's $\tfrac12\log(\tfrac12+P/N)$. The open Gaussian problem is whether
any multi-letter scheme can avoid that doubling.

**Claim 10.** This uses the notation of `2026-12-12-gemini.md`: $j$, $E_k$, $\lambda$, $t_*$.
- Perturbation family. With $\tilde p_k=p$ and $E_k=-t_*p$, the bound for any $(u,v,i)$ equals
  Gemini's Lagrangian with multiplier $\lambda_k=E_k/\sqrt p=-t_*\sqrt p$. Gemini's dual
  computation (its Claim 2(c)) shows every such expression is $\ge\tfrac12\ln P(t_*)=U(p)$.
- Score-assisted estimation (its Claim 3a). With $j=t_*p$ we get $j+E_i=0$, so each bound
  equals $\tfrac12\ln(1+p)$.
- Three-vector Bessel: $j^2+2E^2/p\le j$ is equivalent to $t_*(p+2)\le1$. It holds strictly for
  all tested $p\in[0.01,100]$ (script E), and analytically at both ends ($t_*\to\frac13$ with
  $p<1$; $t_*\sim\frac1{2p}$).
- Fisher bound (its 4a): $j\le4p/(1+p)^2$ holds because $t_*\le\frac13$.

So every inequality in the earlier toolkit can hold at this point while the rate equals $U(p)$.
Beating $U(p)$ needs a new inequality that excludes this point.

**Claim 11.**
- (b) Running `2026-12-12-gemini.md`'s script verbatim gives `AssertionError` in section 5.
  The Markdown renderer turned continuation lines that begin with `*` (multiplication) into
  `- `, which changes products into differences. Sections 1–4, including the $0.0720$-bit
  rational certificate, pass. With `*` restored all sections pass. The file's "exit code 0"
  statement is therefore false for the committed text, though the underlying mathematics is
  unaffected.
- (c) Gemini Claim 4(a)'s single-user tightness sentence asserts
  $\frac1nJ(S_1+X_1+Z)\to1/((1-\beta^{-1})^2p+1)$ for lattice precoding. A lower bound on the
  Fisher information of a lattice mixture needs a decodability or separation argument. That
  is not given, and convexity of Fisher information points the wrong way, so this part is a
  sketch. The upper bound $j\le4p/(1+p)^2$ via Costa's EPI looks correct to me.
- (d) Problem file corrections:
  - The bullet "Binary doubly dirty MAC (Philosof–Zamir 2009). For
    $Y=X_1\oplus X_2\oplus S_1\oplus S_2\oplus Z$, linear codes achieve the exact capacity"
    is wrong as cited. PZ (arXiv:0803.1120, Sec. I) set "the unknown noise $Z=0$" and say
    neither the general nor the noisy additive capacity is known. The noisy case is Claim 4
    here.
  - The "Pitfalls" formula $\tfrac12\log_2(1+P/(P+N))$ for Costa-type binning does not appear
    in PZEK. Their abstract and Sec. IV show those rates *vanish* as $Q\to\infty$, as
    `2026-12-12-codex-new-r1-b.md` already noted.
- (e) In PZEK arXiv v1, Sec. V-B gives $\mathrm{SNR}^*\approx1.655$ (correct; I find $1.6555$)
  and then says the inner bound is $\simeq0.425\,P/N$. But
  $\tfrac12\log_2(\tfrac12+\mathrm{SNR}^*)/\mathrm{SNR}^*=0.3346$, and $0.4255$ is
  $\tfrac12\log_2(1+\mathrm{SNR}^*)/\mathrm{SNR}^*$. The stated low-SNR gap of "2.3 dB" to the
  outer slope $0.7213$ is therefore $\approx3.3$ dB. I did not check the journal version.

## Verification

Code: `attempts/dirty-mac-independent-states/code/claude_opus_noisy_binary_dmac.py` (runs in
about 1 s, prints `ALL CHECKS PASSED`) and `code/claude_opus_partial_fold_probe.py`.

- **V1 (Claim 1).** Float check of the tangency identity and of envelope concavity and dominance
  for seven values of $\varepsilon$ (section A).
- **V2 (Claim 2).** Grid over all joint laws of $(S,X)$ (41 points per coordinate) and five
  values of $\varepsilon$. The maximum of $H(S)-H(T)-\bar k(w)$ is $5\times10^{-16}$
  (section B). This is a sanity check; the proof is analytic.
- **V3 (Claim 3).** Exhaustive over all 256 maps $g:\{0,1\}^2\to\{0,1\}^2$, plus 4000 random
  maps for $n=3$ and 1500 for $n=4$, biased toward folding maps, at four values of
  $\varepsilon$. The maximum excess is $2\times10^{-16}$ (section C).
- **V4 (Claims 6 and 8).** Exact `fractions.Fraction` arithmetic. Logarithms come from the
  series $2\operatorname{atanh}$ with 60 terms and a geometric tail bound; entropies use
  outward-rounded bounds (section D). Outputs:
  - D1: $k^*\ge0.388072>0.258353\ge B$ at $(\tfrac1{100},\tfrac1{10})$, and
    $0.468393>0.387530$ at $(\tfrac1{50},\tfrac3{20})$.
  - D2: $0.378951>0.368964$.
- **V5 (Claim 9, evidence only).** For $p=3$: all 27 maps, Nelder–Mead over $\sigma$ with
  restarts, 4 hand-picked noise laws plus 40 Dirichlet(0.7) laws (seed 1). No positive excess;
  the maximum is $-0.0054$, and near-zero values occur only at the full fold. For $p=4$
  (25 laws) the maximum excess is $+0.149$. For $p=5$ (3 laws, all 3125 maps) two laws give
  positive excess ($0.0115$ and $0.0174$). This does not prove Claim 9.
- **V6 (Claims 10 and 11a).** Section E recomputes the gap curves on a 4000-point grid over
  $p\in[0.01,10]$: $0.16732$ (single-user), $0.07802$ (codex), $0.07198$ (gemini). It also
  recomputes PZEK's $\mathrm{SNR}^*$ and slope, and checks feasibility of the dual adversary
  point.
- I re-ran codex's rational check (passes) and Gemini's script (fails as committed; passes once
  repaired).

No Lean statement exists for this problem (`lean_status: pending`). Nothing here was
formalized.

## Dead ends

1. **Score constraints plus perturbations at equal powers (Gaussian).** I tried to tighten
   $U(p)$ by taking the maximum over feasible $(j,E_1,E_2)$ of the minimum of Gemini's
   perturbation bounds (keeping the score term) and its score-assisted estimation bounds. The
   obstruction is Claim 10: the dual-optimal adversary has $E_1=E_2=-t_*p$, and choosing
   $j=t_*p$ makes every estimation bound vacuous ($j+E_i=0$) while satisfying Bessel. Any
   improvement needs an inequality that rules out the "Costa-like score with symmetric
   self-noise" point, for example one coupling $j$ to $h(Y|M)$ itself.

2. **Extending Claim 2 to $\mathbb F_p$, $p\ge3$.** The deterministic-map decomposition still
   applies. Bijective maps contribute $\le0$, and constant maps are full folds. Partial maps
   (image size between 2 and $p-1$) are the obstruction.
   - The naive sufficient condition $H(G+Z)\ge H(G)+P(G=a)H(Z)$ is false (take $Z$ uniform).
   - For $p=5$ the inequality itself is false (Claim 8).
   - For $p=3$ it seems true (V5), but I have no proof.

3. **Asymmetric time-sharing inside PZEK's lattice region.** PZEK's (53) takes the upper
   convex envelope jointly in $(P_1,P_2)$, so I checked whether mixing $(a,b)$ with $(b,a)$
   beats $L(p)$ at symmetric powers. It does not. For fixed $a+b=2s$, the ratio
   $(a+b+N)/(2N+(\sqrt a-\sqrt b)^2)$ is largest at $a=b$, which gives $\tfrac12\log(s+\tfrac12)$.
   The Theorem-3 branch $\tfrac12\log(1+a)$ needs $b\ge(a+1)^2/a$, and it costs
   $s=a+1+\frac1{2a}$ for rate $\tfrac12\log(1+a)<\tfrac12\log(s+\tfrac12)$. So the 2-D envelope
   equals $L$ on the diagonal, and earlier attempts compared against the right inner bound.

4. **Exact Gaussian value at a finite SNR.** No progress. The binary method has no Gaussian
   analogue, because the per-letter Gaussian optimum (Costa) is a partial fold. Claim 7(a)'s
   folding formula reproduces only $\tfrac12\log(1+P/N)$.

## Novelty check

Where I looked:
- Philosof–Zamir arXiv:0803.1120, read in full. Sec. I, Thm 1, Thm 2 and Sec. IV: noiseless
  only, and the noisy additive case is stated to be unknown.
- PZEK arXiv:0904.1892v1: Secs. IV–V, Thms 1–4, Lemma 2.
- Padakandla–Pradhan arXiv:1301.5655v4: Secs. V–VIII. Achievability only; the binary example
  there is the noiseless BDD-MAC.
- Heidari–Shirani–Pradhan arXiv:1702.02330v1: noiseless $\mathbb Z_4$ example.
- Bahmani–Hodtani arXiv:1205.5979: Gaussian, partial side information.
- Pradhan–Chou–Ramchandran, UCB/ERL M01/34 memo: binary dirty paper, Lemma 2 and its appendix.
- Web searches: "doubly dirty MAC binary noise capacity", "noisy binary doubly-dirty multiple
  access channel capacity converse", and BCW binary-Hamming information embedding.

None of these gives a converse for the noisy binary doubly dirty MAC. The only noisy converse
I could derive from the literature is PZ's chain, and it gives $h(q\star\varepsilon)-h(\varepsilon)$.
I believe Claims 4–6 are new, but the converse is short enough that it may be folklore.

Claim 7(a), the single-user folding formula for modulo-additive dirty paper with uniform state,
may overlap with Cohen–Zamir, "Entropy amplification property and the loss for writing on dirty
paper" (IEEE T-IT 2008, cited by PZ), which I could not access. Treat 7(a) as possibly known.

Claims 8 and 9 (partial folds over $\mathbb F_5$ and $\mathbb F_3$) I have not seen anywhere.

**Paper-worthiness (honest).**
- Claim 4 with Claims 5–6 is a clean, short, fully proved result. It closes the case the
  Philosof–Zamir framework leaves open, the noisy binary channel.
- Together with Claims 7–9 (the full-fold versus partial-fold dichotomy and a finite-field
  testbed with a computable gap), this is roughly correspondence or Note scale, not a full
  paper.
- It does not touch the Gaussian $C_\infty$.

## What remains open

- $C_\infty(P,N)$ at any finite SNR. The best bounds are $L(p)\le R(p)\le U(p)$ with peak gap
  $0.0720$ bit (`2026-12-12-gemini.md`).
- A proof of Claim 9 ($\mathbb F_3$).
- Whether the $\mathbb F_5$ doubly dirty MAC of Claim 8 has sum capacity strictly below
  $\hat F$. That would be a finite-alphabet proof that single-user bounds are loose, the
  discrete analogue of the Gaussian question.
- A direct noisy analogue of PZ Theorem 2.

## References

- Prior attempts: `attempts/dirty-mac-independent-states/2026-12-12-codex-new-r1-b.md`,
  `attempts/dirty-mac-independent-states/2026-12-12-gemini.md`. Both scripts were re-run.
- T. Philosof, R. Zamir, "On the loss of single-letter characterization: the dirty multiple
  access channel," IEEE Trans. Inf. Theory 55(6):2442–2454, 2009. Read as arXiv:0803.1120.
- T. Philosof, R. Zamir, U. Erez, A. Khisti, "Lattice strategies for the dirty multiple access
  channel," IEEE Trans. Inf. Theory, 2011. Read as arXiv:0904.1892v1.
- A. Padakandla, S. S. Pradhan, "Achievable rate region based on coset codes for multiple access
  channel with states," arXiv:1301.5655v4, 2013. Def. 10, Thm 4.
- S. S. Pradhan, J. Chou, K. Ramchandran, "Duality between source coding and channel coding and
  its extension to the side information case," IEEE Trans. Inf. Theory 49(5), 2003. Read as UCB
  ERL memo M01/34 (2001), Lemma 2.
- M. Heidari, F. Shirani, S. S. Pradhan, "A new achievable rate region for multiple-access
  channel with states," arXiv:1702.02330v1.
- R. Zamir, S. Shamai, U. Erez, "Nested linear/lattice codes for structured multiterminal
  binning," IEEE Trans. Inf. Theory 48(6), 2002. Cited via PZ; not re-read.
- I. Csiszár, J. Körner, *Information Theory*, Csiszár sum identity.
