---
problem: two-server-pir-communication
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I did not resolve either target: polylogarithmic upper bound, or an $\omega(\log n)$ lower bound for all schemes. The main new result concerns schemes in which **one** server's answer bits are computable by constant-depth $\mathrm{AC}^0$ circuits. The other server and the reconstruction may be arbitrary. Every such scheme communicates $C \ge \sqrt{n}/(\log n)^{O(d)}$ bits (Claim 3). This is tight up to polylogarithmic factors: a scheme in which one server only copies $\sqrt n$ database bits costs $O(\sqrt n\log n)$ (Claim 4). By contrast, with one layer of parity gates Ragavan reaches $2^{O((\log\log n)^2)}$. So for a single restricted server, parity gates are exactly what separates $n^{1/2-o(1)}$ from quasi-polylogarithmic communication (Claim 5). The proof combines a random restriction (switching lemma) with a bit-probe tradeoff $C\cdot T=\Omega(n)$. That tradeoff is essentially the Corrigan-Gibbs–Kogan offline/online lower bound (Claims 1–2), which I re-prove in self-contained form. I also checked the earlier attempt `2026-12-12-codex-new-r1-g.md` and found no error (see Verification). I update the literature status and record an obstruction for $\mathbb F_3$-linear servers.

## Approach

**Status as of 2026-12-13 (checked online, see Novelty check).**
- **Upper bound.** S. Ragavan, *Doubly-Efficient 2-Server PIR with Quasi-Polylogarithmic Communication*, hexagon:2612.01006v2, dated Dec 9 2026. Thm 1.1 gives $2^{(c^*+o(1))(\log\log n)^2}=(\log n)^{O(\log\log n)}$ with $c^*<3.777$. Answers are $\mathbb F_2$-linear in the database, and reconstruction is $\mathbb F_2$-linear. Ball–Podolskii–Prior, arXiv:2612.15483v1 (submitted Dec 9 2026), reach the same order $2^{O((\log\log N)^2)}$ through quasipolynomial PSM.
- **General lower bound.** K. Lee, IACR ePrint 2026/1959, proves $(6-o(1))\log n$, improving Wehner–de Wolf's $5\log n$.
- **Restricted lower bounds.** Ragavan §11, Thm 11.9: every scheme whose reconstruction is linear over a finite field needs $\Omega(\log^2 n/\log\log n)$. Remark 11.10 gives the same bound when one server's answer is nearly a function of polylogarithmically many $\mathbb F_2$-linear functions of the database.
- **Earlier attempt.** `2026-12-12-codex-new-r1-g.md` extends Remark 11.10 to adaptive parity probes.
- **Errors in the problem file.** It attributes ePrint 2026/1959 to Ball–Podolskii–Prior; that identifier is Lee's lower bound. It still lists $5\log n$ as the best general lower bound. It omits Ragavan's upper bound and his linear-reconstruction lower bound. I may not edit `problems/`, so this note is for a maintainer.

**Direct attempt.** I first tried to extend the known restricted-class lower bounds toward general schemes. Two routes failed:
- an $\mathbb F_3$-linear analogue of Remark 11.10, which matters because Dvir–Gopi's servers are $\mathbb F_3$-linear (Dead end 2);
- removing the $\log\log n$ loss in Thm 11.9 (Dead end 3).

I then asked which **server complexity classes** force large communication. Dvir–Gopi, Ragavan and CGKS all have linear servers. The CK20 bit-probe tradeoff (Claim 2) plus random restrictions handles any answer function that collapses to a shallow decision tree under random restrictions. That class includes $\mathrm{AC}^0$ and DNFs/CNFs of small width but arbitrary size. The polynomial-method results cover the complementary, linear end.

Model throughout: the problem's one-round model, with exact correctness for every coin and perfect marginal privacy. $\pi_b$ is the law of $q_b$, and it is the same for every index $i$. $\ell_1$ is the maximum answer length of server 1, and $C\ge \ell_1$.

## Claims

1. **[proved]** (Folklore resampling.) Every one-round two-server scheme can be run so that $q_1$ is sampled before $i$ is known: draw $q_1\sim\pi_1$, then $q_2$ from the conditional law of $\mu_i$ given $q_1$. So the scheme is an offline/online scheme. Server 1's answer is the hint, and the online query to server 2 has the same marginal law $\pi_2$.
2. **[proved]** (Bit-probe tradeoff; essentially Corrigan-Gibbs–Kogan 2020 §6. Not claimed new.) Let $G\subseteq Q_2$ with $\pi_2(G)\ge 1-\beta$. Suppose that for every $q_2\in G$, server 2's answer is computed by a deterministic adaptive decision tree that probes at most $T\ge1$ database bits. Then
   $$\ell_1\;\ge\;\frac{(1-\beta)\,n-2T}{16\,T}.$$
3. **[proved]** (Switching servers; main new result, modulo the cited switching lemmas.) Let $p\in(0,1]$ with $pn\ge 12$. Suppose that for every $q_2$ in a set $G$ with $\pi_2(G)\ge 1-\beta_0$, where $\beta_0<3/4$:
   - the answer $A_2(\cdot,q_2)$ is a function of $m$ Boolean functions $f_{q_2,1},\dots,f_{q_2,m}$ of the database;
   - each $f=f_{q_2,j}$ satisfies $\Pr_{\rho\sim R_p}[\mathrm{DTdepth}(f|_\rho)\ge t]\le 2^{-t}$ for all $t\in\mathbb N$. Here $R_p$ leaves each variable free with probability $p$ and fixes the others uniformly.

   Then
   $$m\,\log_2(8m)\,(16\ell_1+2)\;>\;(3/4-\beta_0)\,pn/2.$$
   Corollaries, with $\beta_0=0$ and fixed-length answers, so that $m\le C$ and $C^2\log_2(8C)>pn/48$:
   - **(a)** Every answer bit of server 2 is computed by an $\mathrm{AC}^0$ circuit of depth $d\ge2$ and size $s\ge2$. Then $C^2\log_2(8C) > n/(96K(\log_2 s)^{d-1})$, with $K$ the absolute constant of Rossman's switching lemma. For $s=n^{O(1)}$ this gives $C=\Omega(\sqrt n/(\log n)^{d/2})$. For quasi-polynomial $s=2^{(\log n)^{c}}$ it gives $C\ge \sqrt n/(\log n)^{O(cd)}$.
   - **(b)** Every answer bit is a DNF or CNF of width $\le w$, of any size. Then $C^2\log_2(8C)>n/(96K'w)$. So $w\le n^{1-\kappa}$ forces $C\ge n^{\kappa/2-o(1)}$.
4. **[proved]** (Matching upper bound.) Let $m=\lceil\sqrt n\rceil$. There is an exact, perfectly private, $\mathbb F_2$-linear-reconstruction scheme with communication $2m\lceil\log_2 m\rceil+2m=O(\sqrt n\log n)$. In it, every answer bit of server 2 is a single database bit (a depth-0 circuit). So Claim 3(a) is tight up to $(\log n)^{O(d)}$ factors. For "projection servers", Claim 2 with $T=m\le C$ gives $C\ge\sqrt{n}/5$ for large $n$, so the cost is $\Theta(\sqrt n)$ up to a $\log n$ factor.
5. **[proved]** (Dichotomy, combining Claims 3–4 with cited results.) If one server's answer bits are polynomial-size, constant-depth $\mathrm{AC}^0$, then $C\ge n^{1/2-o(1)}$, whatever the other server and the reconstruction do. If both servers' answer bits are single parity gates, i.e. $\mathbb F_2$-linear forms, then $C=2^{O((\log\log n)^2)}$ (Ragavan Thm 1.1). If one server is $\mathbb F_2$-linear and everything else is arbitrary, the best known lower bound is $\Omega(\log^2 n/\log\log n)$ (Ragavan Remark 11.10).
6. **[sketch]** (Statistical privacy, extending Ragavan Thm 11.9.) Weaken privacy to $\mathrm{TV}(\pi_{b,i},\pi_{b,i'})\le\varepsilon$ and keep linear reconstruction and exact correctness. Then $C\ge c\min\{\log^2 n/\log\log n,\ \lfloor 1/(2\varepsilon)\rfloor\log n\}$ for large $n$. Some dependence on $\varepsilon$ is necessary. **[proved]** At $\varepsilon=1/2$ there is a linear scheme with $2\lceil\log_2 n\rceil+2$ bits.
7. **[proved]** (Check of `2026-12-12-codex-new-r1-g.md`.) Its Claims 1–3 hold as written; I found no mathematical error. One remark: by Claim 2 above, its bit-probe special case and its separating example (an address-then-block bit-probe algorithm) are already subject to the much stronger bound $\ell_1=\Omega(n/T)$. What that attempt adds beyond prior knowledge is the case of adaptive **parity** probes, together with advice and approximate prediction.

## Details

**1.** Privacy says $\pi_1$ does not depend on $i$. So the joint law $\mu_i(q_1,q_2)=\pi_1(q_1)\,\mu_i(q_2\mid q_1)$ can be sampled in that order, and the client needs $i$ only for the second step. Server 2 still sees $q_2\sim\pi_2$. Correctness is unchanged because the pair $(q_1,q_2)$ has law $\mu_i$. Corrigan-Gibbs–Henzinger–Kogan (EUROCRYPT 2022, Thm 22) state a CK20 §6 theorem: every single-query offline/online scheme with an unencoded database, $C$-bit hint and $T$ worst-case online probes has $(C+1)(T+1)=\Omega(n)$. Through this resampling, that theorem already covers one-round two-server schemes with worst-case $T$. I could not open CK20 itself (HTTP 403), so I give a self-contained proof of the variant I need, with a bad set $G^c$ and explicit constants.

**2.** Let $p(j,q_2)=\Pr_X[\text{the tree }D_{q_2}\text{ probes }j\text{ on input }X]$ for uniform $X$. Then $\sum_j p(j,q_2)\le T$.

*Step (a): fix a good first query.* Draw $i$ uniform, then client coins, then $(q_1,q_2)$. Call $(i,q_2)$ *good* if $q_2\in G$ and $p(i,q_2)\le1/2$. By privacy, $q_2\sim\pi_2$ is independent of $i$. So
$$\Pr[q_2\in G,\ p(i,q_2)>1/2]\le 2\,\mathbb E\big[\mathbf 1_G(q_2)\,p(i,q_2)\big]=\tfrac{2}{n}\,\mathbb E_{q_2}\Big[\mathbf 1_G\sum_j p(j,q_2)\Big]\le \tfrac{2T}{n}.$$
Let $I(q_1)$ be the set of $i$ such that some coin sends $(q_1,q_2)$ for $i$ with $(i,q_2)$ good. Then $\{i\notin I(q_1)\}$ lies inside the event that the drawn pair is not good, so $\Pr[i\notin I(q_1)]\le\beta+2T/n$. Since $i$ is independent of $q_1$ (privacy for server 1), some $q_1^*$ has $|I|:=|I(q_1^*)|\ge(1-\beta)n-2T$. For each $i\in I$ fix such a coin $r_i$ and query $q_i$. Exactness gives, for all $x$,
$$x_i=\mathrm{Rec}\big(i,r_i,a(x),D_{q_i}(x)\big),\qquad a(x):=A_1(x,q_1^*).$$

*Step (b): random restriction.* Let $\alpha=1/(4T)$. Put each coordinate into $S$ independently with probability $\alpha$, and let $X$ be uniform and independent of $S$. Let $\Gamma=\{y: y_j=X_j\ \forall j\notin S\}$. For $i\in I$, let $E_i$ be the event that $i\in S$ and the path of $D_{q_i}$ on $X$ probes no coordinate of $S$.
- On $E_i$, every $y\in\Gamma$ follows the same path as $X$, by induction on the probes, since $y$ and $X$ agree off $S$. So $D_{q_i}(y)$ is a constant $c_i$, and $y_i=\mathrm{Rec}(i,r_i,a(y),c_i)$ is a function of $a(y)$ alone.
- Let $A'=\{i\in I:E_i\}\subseteq S$. As $y$ ranges over $\Gamma$, $y_{A'}$ takes all $2^{|A'|}$ values and is determined by $a(y)$. There are fewer than $2^{\ell_1+1}$ strings of length $\le\ell_1$, so $|A'|\le\ell_1$ in every outcome.

This is the index-coding/MAIS step with empty side information.

*Step (c): expectation.* Given $i\in S$, the path depends only on $X$, which is independent of $S$. The path probes $i$ with probability $p(i,q_i)\le 1/2$. Other coordinates on the path lie in $S$ with probability $\alpha$ each, so their expected number in $S$ is at most $\alpha T=1/4$. Hence $\Pr[E_i]\ge\alpha(1-\tfrac12-\tfrac14)=\alpha/4$. So
$$\ell_1\ge\mathbb E|A'|\ge|I|/(16T)\ge((1-\beta)n-2T)/(16T).\qquad\blacksquare$$

**3.** *First restriction.* Draw $\rho_1\sim R_p$ with free set $S$.
- By Chernoff, $\Pr[|S|<pn/2]\le e^{-pn/8}\le 1/4$ since $pn\ge12$.
- Let $t=\lceil\log_2(8m)\rceil$, and let $B(\rho_1)$ be the set of $q_2\in G$ for which some $f_{q_2,j}|_{\rho_1}$ has decision-tree depth $\ge t$. A union bound over $j$ gives $\mathbb E\,\pi_2(B)\le m2^{-t}\le1/8$. By Markov, $\Pr[\pi_2(B)>1/4]\le1/2$.

So some $\rho_1$ has $|S|\ge pn/2$ and $\pi_2(B)\le 1/4$. Fix it.

*The restricted scheme.* Its database is $y\in\{0,1\}^S$, completed by $\rho_1$; its targets are $i\in S$; it uses the same coins and queries. It is exact and private, because for $i\in S$ the query marginals are still $\pi_b$. For $q_2\in G':=G\setminus B$, server 2 evaluates the $m$ depth-$(t-1)$ trees one after another and then applies the outer function. That is an adaptive bit-probe tree of depth $T=m(t-1)<m\log_2(8m)$, and $T\ge 2$. Also $\pi_2(G')\ge 1-\beta_0-1/4$.

*Applying Claim 2* with $n'=|S|\ge pn/2$ and $\beta=\beta_0+1/4$ gives $T(16\ell_1+2)\ge(3/4-\beta_0)\,n'$. This is the displayed inequality.

*Corollaries.* (a) Rossman (2017), Thm 3(i), eq. (2) of the abstract: for depth $d\ge2$ and size $s$, $\Pr[\mathrm{DTdepth}(f|_{R_p})\ge t]\le(p\cdot K(\log s)^{d-1})^t$. Take $p=1/(2K(\log_2 s)^{d-1})$, absorbing the logarithm base into $K$. (b) Håstad's switching lemma, as stated in Rossman Thm 1: $\Pr\le(K'pw)^t$. Take $p=1/(2K'w)$. With $\beta_0=0$ and $m,\ell_1\le C$: $16\ell_1+2\le18C$, so $18C^2\log_2(8C)>3pn/8$.

**4.** Pad the database to $m\times m$ entries $x_{b,k}$, with $b\in[m]$ and $k\in\mathbb Z_m$; the index is $i=(b^*,k^*)$. The client draws $\delta\in\mathbb Z_m^m$ and $z\in\mathbb Z_m$ uniformly.
- *Server 1* receives $q_1=\delta$ and returns $a_1[j]=\bigoplus_b x_{b,\,j+\delta_b}$ for each $j\in\mathbb Z_m$.
- *Server 2.* Let $j^*=k^*-\delta_{b^*}$. Server 2 receives $u$ with $u_b=j^*+\delta_b$ for $b\ne b^*$ and $u_{b^*}=z$. It returns $(x_{b,u_b})_b$, i.e. it copies $m$ bits.
- *Output:* $a_1[j^*]\oplus\bigoplus_{b\ne b^*}x_{b,u_b}=x_{b^*,k^*}$, because the $b^*$ term of $a_1[j^*]$ is $x_{b^*,j^*+\delta_{b^*}}=x_{b^*,k^*}$.
- *Privacy.* $\delta$ is uniform. For any fixed $i$, the coordinates $u_b$ with $b\ne b^*$ are the independent uniform shifts $\delta_b$ plus a constant, and $u_{b^*}=z$ is uniform and independent. So $u$ is uniform on $\mathbb Z_m^m$.
- *Cost.* Queries are $m\lceil\log_2 m\rceil$ bits each and answers are $m$ bits each.

The lower bound for projection servers: Claim 2 with $T=m\le C$ and $\beta=0$ gives $C\ge(n-2C)/(16C)$.

**5.** This follows directly from Claim 3(a), Claim 4, Ragavan Thm 1.1 (the quoted sentence: "Each server's answer is $\mathbb F_2$-linear in the database, and the client recovers $DB_i$ as an $\mathbb F_2$-linear function of the two answers") and Remark 11.10.

**6.** *Sketch.* In the proof of Ragavan's Lemma 11.3, only the step $p_r-p_{r-1}\le\Pr[i\in E_r(qu_{b_r})]$ uses privacy. With $\varepsilon$-privacy,
$$\Pr[i\in E_r(qu_{b_r})]=\tfrac1n\sum_i\pi_{b_r,i}(\{qu:i\in E_r(qu)\})\le\tfrac1n\sum_{qu}\pi_{b_r,1}(qu)\,|E_r(qu)|+\varepsilon\le(2dk+1)B/n+\varepsilon.$$
With $H=Q_1$ this gives $1\le k(2dk+1)B/n+k\varepsilon$. So for $k\le 1/(2\varepsilon)$, Corollary 11.7 holds with $\delta=1/2$.
- If Lemma 11.8's choice $k^*$ satisfies $k^*\le1/(2\varepsilon)$, the full bound follows.
- Otherwise take $k=\lfloor1/(2\varepsilon)\rfloor<k^*$. The estimate $\log\binom{\ell+k}{k}\le L/4+\log(\ell+1)$ in Lemma 11.8's proof is monotone in $k$, so it still holds, and it gives $a\ge kL/2$.

I have not written out every constant, hence the tag. *The $\varepsilon=1/2$ scheme:* pick a uniform bit $c$. Send $i$ to server $c$ and a uniform index to the other server; each server returns the requested bit. Each server's view is $\tfrac12\delta_i+\tfrac12U$, so the total-variation distance between any two indices is $1/2$. Reconstruction is $a_c$.

**7.** I re-derived each step of the earlier attempt:
- Claim 1: the cross-entropy bound $H(T\mid U,Z)\le\mathbb E\dim D$ (cells of fixed selectors have uniform mass $2^{-\dim D}$), the count $\mathbb E r\le h+t(1-\gamma)$, exchangeability, and evaluating every space at the common $X$ before fixing it.
- Claim 2: the coverage set is a set of triples; $p_0=0$ and $p_k=$ coverage mass; the step bound uses only the original privacy.
- Claim 3: leaves of a parity tree are affine cells, with codimension at most the number of probes; and the address/block entropy computation.

All of these hold. The remark above concerns significance, not correctness.

## Verification

- Claim 4's scheme was checked exhaustively in `code/verify_projection_scheme.py` (seed 20261213, about 0.6 s; run with `python3 verify_projection_scheme.py`). For $m=2,3,4$ ($n=4,9,16$), the query multisets of each server are identical for every index, over all $m^{m+1}$ coin values. Server 2's law is uniform on $\mathbb Z_m^m$. Correctness holds for every coin and every index, on all 16 databases for $m=2$ and on 40 random databases for $m=3,4$. Output: communication 8, 18 and 24 bits. This confirms the construction for small $m$; the general proof is the two-line argument in Detail 4.
- Claims 2–3 were proved by hand. I re-checked the constants: $\alpha T=1/4$, $t\ge3$ so $T\ge2$, the Chernoff threshold $e^{-12/8}<1/4$, and the Markov steps. The two corollaries depend on the cited switching lemmas. I read Rossman's statement in his preprint; Håstad's lemma I take from Rossman's Thm 1. I did not re-derive either.
- No Lean was used, per instructions. Nothing here meets the repository's Lean gate for a manuscript.

## Dead ends

1. **Claim 2 is not new.** I first derived Claim 2 believing it new. Then I found Thm 22 of Corrigan-Gibbs–Henzinger–Kogan, which cites CK20 §6: $(C+1)(T+1)=\Omega(n)$ for offline/online PIR with an unencoded database. With the resampling of Claim 1 this covers our model. I claim only the self-contained average/bad-set variant and its use in Claim 3.
2. **An $\mathbb F_3$-linear analogue of Remark 11.10 fails at the entropy step.** Remark 11.10 needs $H(DB_i\mid W\,DB)=1$ whenever $e_i\notin W$. That holds over $\mathbb F_2$ for uniform binary $DB$, but fails over $\mathbb F_3$. **[proved]** Let $W=\mathrm{span}_{\mathbb F_3}\{e_1+e_j: 2\le j\le m+1\}$. Then $e_1\notin W$: in $\sum_j c_j(e_1+e_j)$ the coefficient of $e_j$ is $c_j$, so all $c_j=0$. Yet $H(DB_1\mid W\,DB)=2^{-m}$: $DB_1$ is undetermined only when every sum $DB_1+DB_j$ equals 1, which has probability $2^{-m}$.

   So the potential argument gains only $2^{-m}$ per step and the number of steps is unbounded. One can bound the number of nearly determined coordinates. Since $\sum_i I(DB_i;W\,DB)\le H(W\,DB)\le\dim W\log_2 3$, at most $2\dim W\log_2 3$ coordinates have $H\le1/2$. But this set depends on both $(q_1,q_2)$ through $W=V_{q_1}+\mathrm{row}(R_{q_2})$. Privacy is only marginal, so it cannot bound how often the target falls in this set.

   Consequence: lower bounds for "one $\mathbb F_3$-linear server" schemes remain open. Ragavan's Thm 11.9 covers Dvir–Gopi only because their reconstruction is also linear.
3. **Removing $\log\log n$ from Ragavan's Thm 11.9.** The inequality $\log n\le a/k+\log\binom{\ell+k}{k}+7\log(\ell+k)$ for all $k$ is satisfied by $a=\ell=\Theta(\log^2n/\log\log n)$. So the loss comes from vanishing on whole answer spaces (Lemma 11.3) and from counting their generators (Lemma 11.6). I tried vanishing only on the realized points $Z_{qu}(v)$. That replaces $\binom{\ell+k}{k}$ by at most $|F|^\ell$ points in the constraint count. But Lemma 11.6 then needs one field per point, giving $(2dk+1)|F|^\ell$ generators, which is worse. I abandoned this.
4. **Degree-2 answers.** The earlier attempt shows that inner product defeats affine-cell extraction. I add: Claim 3 does not apply either. Inner product is not in polynomial-size $\mathrm{AC}^0$, and random restrictions leave a parity-like function. Also, general reconstruction equals bilinear reconstruction on one-hot encoded answers, of length $2^{\ell}$. So degree-2 reconstruction with polylogarithmic answers already contains all schemes with $O(\log\log n)$-bit answers. That suggests degree-2 lower bounds are close to the general problem. I did not pursue it.
5. **Statistical privacy (Claim 6)** gives only $\Omega(\log n/\varepsilon)$ for constant $\varepsilon$. I could not decide whether this is tight between $\varepsilon=0$ and $\varepsilon=1/2$. Two simple attempts fail: "send $i$ in a list" schemes need $\varepsilon\ge1/2$, and subset schemes need $\Omega(n)$.

## Novelty check

**Where I looked:**
- Ragavan v2: full text of §1.4 (related work), §2.8, §11 and §12 (open problems).
- Corrigan-Gibbs–Henzinger–Kogan (EUROCRYPT 2022): the full text, including Thm 22 and the related-work section on PIR server-time lower bounds (Beimel–Ishai–Malkin; Persiano–Yeo; CK20).
- Rossman (2017), the switching-lemma statements.
- arXiv abstract page of Ball–Podolskii–Prior.
- Web searches for: two-server PIR with AC0 or constant-depth servers; PIR probe/communication tradeoffs without preprocessing; switching-lemma forms.

The ePrint pages of Lee and CK20 returned HTTP 403. For Lee I rely on the abstract text in search results and on Ragavan's description; for CK20, on CHK22's restatement.

**Findings.**
- No source states a lower bound for PIR in which one server is restricted to $\mathrm{AC}^0$, or to bounded-width DNFs. The closest is Barkol–Ishai's work on secure computation of constant-depth circuits, which gives upper bounds in another model.
- Claims 1–2 are known in substance (CK20 §6 together with resampling).
- Claim 4's scheme is a simple balancing construction in the spirit of the information-theoretic two-server offline/online schemes. I do not claim it as new.
- Claim 3, its corollaries and the dichotomy of Claim 5 appear new, but they are a short combination of standard tools.
- Claim 6 is a routine variant of Ragavan's proof.

**Paper-worthiness (honest).** At most a short Note. Correctness looks sound but is unaudited. Novelty is about 3/5, significance about 2–3/5, and the result needs Lean formalization under the repository's gate. It says nothing about general schemes, because Ragavan's cheap schemes use parity gates on both sides.

**Open after this attempt:**
- both stated targets;
- lower bounds when one server is $\mathbb F_3$-linear, or degree-2 over $\mathbb F_2$, or in $\mathrm{AC}^0\circ\oplus$ with many bottom parities, with everything else arbitrary;
- $\Omega(\log^2 n)$ for linear reconstruction.

## References

- Earlier attempt: `attempts/two-server-pir-communication/2026-12-12-codex-new-r1-g.md`. Its claims were checked (Claim 7) and no error was found.
- S. Ragavan, "Doubly-Efficient 2-Server PIR with Quasi-Polylogarithmic Communication," hexagon:2612.01006v2, Dec 9 2026 (https://hexagonmath.org/pdf/2612.01006v2): Thm 1.1, Lemmas 11.2–11.8, Thm 11.9, Remark 11.10, §12. Unrefereed; the paper says it was produced with extensive AI assistance and is being formalized in Lean.
- M. Ball, V. Podolskii, M. Prior, "Quasipolynomial-size Private Simultaneous Messages, Improved PIR and LDC," arXiv:2612.15483v1 (abstract page read).
- K. Lee, "Information-theoretic two-server PIR requires $(6-o(1))\log n$ bits of communication," IACR ePrint 2026/1959. Only the abstract or excerpts were seen.
- H. Corrigan-Gibbs, D. Kogan, "Private information retrieval with sublinear online time," EUROCRYPT 2020, §6. Seen only through its restatement as Thm 22 in the next reference.
- H. Corrigan-Gibbs, A. Henzinger, D. Kogan, "Single-server private information retrieval with sublinear amortized time," EUROCRYPT 2022 (read).
- B. Rossman, "An entropy proof of the switching lemma and tight bounds on the decision-tree size of AC0," manuscript, Nov 3 2017 (https://www.math.utoronto.ca/rossman/logsize.pdf): Thms 1–3.
- J. Håstad, "Almost optimal lower bounds for small depth circuits," STOC 1986.
- A. Beimel, Y. Ishai, T. Malkin, "Reducing the servers' computation in private information retrieval: PIR with preprocessing," CRYPTO 2000 / J. Cryptology 2004. Cited for context only, through CHK22.
- B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, "Private information retrieval," J. ACM 1998. Z. Dvir, S. Gopi, "2-server PIR with sub-polynomial communication," J. ACM 2016.
- Code: `attempts/two-server-pir-communication/code/verify_projection_scheme.py`.
