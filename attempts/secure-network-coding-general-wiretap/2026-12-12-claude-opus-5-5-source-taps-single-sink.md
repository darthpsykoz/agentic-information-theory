---
problem: secure-network-coding-general-wiretap
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The setting is one sink and an arbitrary explicit wiretap collection whose sets all consist of
out-edges of the source. For this class I prove that weak and perfect secure capacity both
equal the edge-removal (cut-set) bound $U=\min_{Z\in\mathcal Z}\operatorname{mincut}_{G-Z}(s,t)$.
Linear codes achieve it with zero error and perfect secrecy over any field with
$q>|\mathcal Z|\,F\,(L+1)$. So the capacity is computable in polynomial time with $|\mathcal Z|+1$
max-flows. The result extends to taps inside any ancestor-closed cut that can be linked from $s$.
Both hypotheses are needed. A three-sink secret-sharing network with source taps has
$C^{\rm w}_s=C^{\rm p}_s=2/3<U=1$, proved by an exact Shannon certificate. With taps deeper in
the network, known single-sink examples already defeat the bound
(Cui–Ho–Kliewer). Multicast with source taps carries the full almost-entropic hardness
(Chan–Grant; `2026-12-12-codex-new-r1-b.md`).

## Approach

I read the problem, `2026-12-12-codex-new-r1-b.md` and the primary sources listed below. The
general question is equivalent to approximating the almost-entropic cone (prior attempt, Chan–Grant).
So I looked for the largest natural class with an explicit answer, and for where that answer
breaks down. The upper bound is the "remove the tapped edges" cut bound. It is Cheng–Yeung's
Corollary 2 and Cui–Ho–Kliewer's Theorem 1, and it is the Cai–Yeung formula
$\operatorname{mincut}-k$ when $\mathcal Z=\binom{E}{\le k}$. The universal construction (a secure
code built on a non-secure network code: Cai–Yeung, El Rouayheb–Soljanin–Sprintson,
Silva–Kschischang) gives only $F-\max_Z\operatorname{rank}(G_Z)$. With source taps this is
$F-\max|Z|$, which can be far below $U$. The new idea is to put the key inside the preimage of a
small sink subspace. Key components in $\ker T$ never reach the sink, so they protect the taps
at no rate cost. A generic $(F-U)$-dimensional sink subspace $S$ then covers the rest.

## Claims

Notation: $G=(V,E)$ is a unit-capacity DAG with source $s$. $O=\delta^+(s)$ has size $N$.
For $A\subseteq O$, $\rho(A)$ is the max-flow from $s$ to $t$ using only source edges in $A$, which
equals $\operatorname{mincut}_{G-(O\setminus A)}(s,t)$. Let $F=\rho(O)$ and
$U(G,t,\mathcal Z)=\min_{Z\in\mathcal Z}\operatorname{mincut}_{G-Z}(s,t)$. $L$ is the largest
number of non-source edges on an $s$–$t$ path. The model is the one in the problem file:
randomness at the source only, deterministic relays.

1. **[proved]** *(Single sink, source taps.)* Let $T=\{t\}$ and $Z\subseteq O$ for every
   $Z\in\mathcal Z$. Then
   $$C_s^{\rm w}(G,\{t\},\mathcal Z)=C_s^{\rm p}(G,\{t\},\mathcal Z)=U=\min_{Z\in\mathcal Z}\rho(O\setminus Z).$$
   The value is an integer. It is achieved exactly, with zero error and $I(M;Y_Z)=0$, by a scalar
   linear code over $\mathbb F_{2^m}$ whenever $2^m>|\mathcal Z|\,F\,(L+1)$, at block length
   $n=m$. Computing it takes $|\mathcal Z|+1$ max-flow computations, which is polynomial in the
   explicit input $(G,\mathcal Z)$.
2. **[proved]** *(Linkable upstream cut.)* Let $S_0\subseteq V$ contain $s$ but not $t$, with no
   edge entering $S_0$ from $V\setminus S_0$. Let $D=\delta^+(S_0)$ be linkable from $s$: there are
   $|D|$ edge-disjoint paths in $G[S_0]\cup D$ from $s$ whose last edges are the distinct
   elements of $D$. If $T=\{t\}$ and every $Z\in\mathcal Z$ satisfies $Z\subseteq D$, then
   $C_s^{\rm w}=C_s^{\rm p}=U(G,t,\mathcal Z)$. Claim 1 is the case $S_0=\{s\}$.
3. **[proved]** *(Single sink is necessary.)* Take source edges $e_1,\dots,e_4$ to participant
   nodes $p_1,\dots,p_4$. For each $A\in\{\{1,2\},\{2,3\},\{3,4\}\}$ add a sink $t_A$ fed by an
   edge $p_i\to t_A$ for every $i\in A$. Let
   $\mathcal Z=\{\{e_1,e_3\},\{e_1,e_4\},\{e_2,e_4\}\}$. Then $U=1$ for every sink, but
   $C_s^{\rm w}=C_s^{\rm p}=2/3$, and binary linear codes achieve $2/3$. So taps on source edges
   alone do not give the cut bound for multicast, even with three sinks and every tap of size 2.
4. **[proved]** *(Weak = perfect on these classes.)* For every instance covered by Claims 1–3,
   $C_s^{\rm w}=C_s^{\rm p}$. This settles related question (i) on these classes only. It is
   immediate from Claims 1–3.
5. **[heuristic]** *(Where the boundary lies.)* The classes in Claims 1–2 look close to maximal
   among "explicit-formula" classes. Allowing several sinks with source taps already gives the
   Chan–Grant $P^\ddagger$ reduction and the two-source-tap matroid gadget of
   `2026-12-12-codex-new-r1-b.md`. Both encode almost-entropic membership. Allowing taps on
   internal edges with one sink gives the Cui–Ho–Kliewer Fig. 5 network, where the cut bound
   fails. That network has middle-layer taps, any 3 of 5 links. This is a reading of the
   literature, not a theorem about complexity classes.

## Details

**Claim 1, converse (weak, hence also perfect).** Fix $Z\in\mathcal Z$ and a minimum $s$–$t$
edge cut $C$ of $G-Z$, so $|C|=\operatorname{mincut}_{G-Z}(s,t)$. Then $C\cup Z$ separates $s$
from $t$ in $G$. Relays are deterministic and all randomness sits at $s$, so $Y_{\mathrm{in}(t)}$
is a function of $Y_{C\cup Z}$. With $P_e=\Pr[\hat M\ne M]$ and Fano's inequality,
$$\log|\mathcal M|=H(M)\le I(M;Y_Z)+H(Y_C\mid Y_Z)+H(M\mid Y_{C\cup Z})
\le I(M;Y_Z)+n|C|+1+P_e\log|\mathcal M|.$$
Dividing by $n$ and letting $n\to\infty$ under weak secrecy gives $R\le|C|$. Minimizing over
$Z$ gives $R\le U$. This step holds for any $\mathcal Z$ and any number of sinks. It is the
weak-secrecy form of Cheng–Yeung Corollary 2 and Cui–Ho–Kliewer Theorem 1.

**Claim 1, achievability.** Work over $\mathbb F=\mathbb F_q$. The source chooses
$x\in\mathbb F^O$, the symbols on its out-edges. Every other edge carries a linear combination of
its tail's inputs with local coefficients. The sink receives $Tx$, where $T$ is an
$|\mathrm{in}(t)|\times N$ matrix and $T_A$ denotes its columns in $A$.

*Genericity.* For each nonempty $Z\in\mathcal Z$, look at the matrix
$[\,TW\mid T_{O\setminus Z}\,]$, where $W$ is an $N\times(F-U)$ matrix of indeterminates. Let
$p_Z$ be one of its $F\times F$ minors. Its entries are polynomials of degree at most $L+1$, so
$\deg p_Z\le F(L+1)$. Some choice of $p_Z$ is a nonzero polynomial, by two standard facts.
First, over a large field a generic linear network code has $\operatorname{rank}T=F$ and
$\operatorname{rank}T_{O\setminus Z}=\rho(O\setminus Z)$ (Koetter–Médard, Ho et al.). Second,
$W$ can then be chosen so that $TW$ fills a complement of $\operatorname{col}(T_{O\setminus Z})$
in $\operatorname{col}(T)$. That complement has dimension
$F-\rho(O\setminus Z)\le F-U$. By Schwartz–Zippel, if $q>|\mathcal Z|F(L+1)$ some assignment in
$\mathbb F_q$ makes every $p_Z$ nonzero at once. Fix it and let $S=\operatorname{col}(TW)$. Then
$$S+\operatorname{col}(T_{O\setminus Z})=\operatorname{col}(T)\quad(\forall Z\in\mathcal Z),\qquad \dim S=F-U.$$
Here $\dim S\ge F-\rho(O\setminus Z^\*)=F-U$ for a minimizing $Z^\*$, and
$\dim S\le F-U$ by the size of $W$.

*Code.* Let $Q=T^{-1}(S)=\{x:Tx\in S\}$ and let $C$ be a basis matrix of $Q$. Choose $B$
($N\times U$) so that the columns of $TB$ complete a basis of $S$ to a basis of
$\operatorname{col}(T)$. This is possible because $T$ maps onto $\operatorname{col}(T)$. The
source sends $x=Bm+Ck$, with message $m\in\mathbb F^U$ and key $k$ uniform on
$\mathbb F^{\dim Q}$.
- *Zero error.* $Tx=TBm+TCk$ with $TCk\in S$. Projecting $\operatorname{col}(T)$ onto
  $\operatorname{col}(TB)$ along $S$ recovers $TBm$, and hence $m$.
- *Perfect secrecy.* Let $y\in\mathbb F^Z$. Since $\operatorname{col}(T)=S+\operatorname{col}(T_{O\setminus Z})$,
  write $T_Zy=\sigma+T_{O\setminus Z}w$ with $\sigma\in S$. The vector $x$ equal to $y$ on $Z$ and
  $-w$ on $O\setminus Z$ satisfies $Tx=\sigma\in S$, so $x\in Q$. Hence $\pi_Z(Q)=\mathbb F^Z$.
  So $C_Zk$ is uniform on $\mathbb F^Z$ and independent of $m$, and therefore
  $Y_Z=x_Z=B_Zm+C_Zk$ is uniform and independent of $m$.

With $q=2^m$ and $n=m$, the message has $q^U=2^{nU}$ values, which is exactly rate $U$. Smaller
rates follow by fixing message coordinates. The number of max-flow computations is
$|\mathcal Z|$ for $U$, plus one for $F$ if wanted.

**Claim 2.** Contract $S_0$ to a source $s'$ with out-edges $D$, giving $G'$. Claim 1 applies
to $(G',\mathcal Z)$, and its code runs in $G$: the source sends $x_d$ along the linking path of
$d$ and puts $0$ on unused edges inside $S_0$. Taps $Z\subseteq D$ and the sink see exactly what
they see in $G'$, so $U(G')$ is achievable in $G$. Conversely, no edge re-enters $S_0$, so every
$s$–$t$ path in $G-Z$ leaves $S_0$ through $D$ and then stays outside. An $s'$–$t$ cut of
$G'-Z$ is therefore an $s$–$t$ cut of $G-Z$, so $U(G')\ge U(G)$. With the converse of Claim 1 on
$G$: $U(G)\ge C_s^{\rm w}\ge C_s^{\rm p}\ge U(G')\ge U(G)$.

**Claim 3.** This network is the Chan–Grant §VI-C encoding of secret sharing for the path
access structure $\mathcal P_4$. Its minimal qualified sets are $12,23,34$ and its maximal
forbidden sets are $13,14,24$.
- *$U=1$.* Each sink set $A$ is qualified, so $A\not\subseteq Z$ for every forbidden $Z$, and
  $\operatorname{mincut}_{G-Z}(s,t_A)=|A\setminus Z|\ge1$. Equality holds for
  $(A,Z)=(12,13)$. By Claim 1, each sink on its own could receive rate 1 securely.
- *Converse $R\le 2/3$ (weak).* Write $X_i=Y_{e_i}$ and $S=M$. The identity
  $$H(X_2)+H(X_3)-3H(S)=\Sigma_{10}-\big[H(S|X_{12})+H(S|X_{23})+H(S|X_{34})+I(S;X_{13})+I(S;X_{14})+I(S;X_{24})\big]$$
  holds as an identity of linear forms on $\mathbb R^{31}$. Here $\Sigma_{10}\ge0$ is the sum of
  these ten Shannon inequalities, each with coefficient 1:
  $H(X_2|S,X_{134})$, $H(X_3|S,X_{124})$, $I(S;X_{1}|X_{34})$, $I(S;X_4|X_2)$, $I(X_1;X_2)$,
  $I(X_1;X_3|S,X_2)$, $I(X_2;X_3)$, $I(X_2;X_3|S,X_{14})$, $I(X_2;X_4|S,X_{13})$, $I(X_3;X_4|X_1)$.
  The identity was checked exactly with rational arithmetic (Part B of the script). Sinks $t_A$
  see functions of $X_A$, so Fano gives $H(S|X_A)\le 1+P_e\log|\mathcal M|$. Weak secrecy gives
  $I(S;X_Z)=o(n)$. Since $H(X_i)\le n$,
  $$2n\ge 3\log|\mathcal M|-3(1+P_e\log|\mathcal M|)-o(n),$$
  so $R\le 2/3$. Under perfect secrecy this is the classical bound of Capocelli, De Santis, Gargano
  and Vaccaro: information ratio at least $3/2$ for $\mathcal P_4$.
- *Achievability.* Use a 2-bit secret $(a,b)$, keys $r,r',u,u'$, and $n=3$ channel uses. The
  shares are $X_1=(r,\,b{+}u')$, $X_2=(a{+}r,\,u,\,u')$, $X_3=(r,\,a{+}r',\,b{+}u)$,
  $X_4=(r',\,u)$, padded to 3 bits. Each $p_i$ forwards $X_i$. The script checks zero error at
  all three sinks and exact independence for all three taps by exhausting $\mathbb F_2^6$
  (Part B). This gives rate $2/3$.

**Claim 4.** In each case the weak upper bound equals a perfect, zero-error achievable rate.

## Verification

- `code/source_taps_single_sink.py` (Python 3, networkx 3.7, scipy 1.17.1, seed `20261212`,
  under 1 s). **Part A** draws 300 random DAGs with 4–8 nodes, 2–6 source edges and 1–5 random
  source-edge taps. It computes $U$ by networkx max-flow and builds the Claim 1 code over
  $\mathbb F_{1000003}$. It then checks rate $=U$, zero-error decodability by ranks, and
  $\operatorname{col}(B_Z)\subseteq\operatorname{col}(C_Z)$ for every tap. Output:
  `{'checked': 298, 'beats_universal': 60, 'zero_flow': 2}`. All 298 nontrivial instances pass.
  In 60 of them $U$ is strictly larger than the universal rate $F-\max|Z|$. **Part B** gives the
  LP optimum $\min(H(X_2)+H(X_3))=3$ at $H(S)=1$, an exact rational certificate (`True`) with
  multipliers $-1$ on each of the six constraint terms, and the exhaustive code check
  `(True, True, 3)`.
- The numerics check the construction on random instances, not the theorem. The theorem rests on
  the proofs above.
- No Lean: there is no frozen statement yet (`lean_status: pending`). Claim 1 needs network-coding
  and genericity infrastructure that `InfoTheory.Bridge` does not have.
- Not a check of `2026-12-12-codex-new-r1-b.md`. Its results concern multicast instances with
  two source taps and do not contradict Claims 1–3. Claim 3 is the smallest concrete instance of
  the "multicast plus source taps" regime that it shows to be hard in general.

## Dead ends

- **Universal secure codes on top of a fixed non-secure code** (Cai–Yeung, El Rouayheb–Soljanin–Sprintson,
  Silva–Kschischang) reach only $F-\max_Z\operatorname{rank}G_Z=F-\max|Z|$ for source taps. In Part A this
  is strictly suboptimal in 60/298 instances. The obstruction is that their key space has to reach the sink.
- **Extending Claim 1 to taps anywhere (one sink).** The same proof needs
  $\dim T(\ker G_Z^{\top})\ge\operatorname{mincut}(G-Z)$. Silencing an internal edge can force source
  coordinates to zero that the sink needs, so this fails. Cui–Ho–Kliewer Theorem 2 gives a single-sink
  network with middle-layer taps (any 3 of 5) where the cut bound is not achievable.
- **Extending Claim 1 to several sinks.** A common $Q$ would have to contain $\ker T_t$ for every
  $t$, and the sum of these kernels can be all of $\mathbb F^O$. Claim 3 shows the failure is real
  and not an artifact of the proof.
- **Weak vs perfect in general.** Chan–Grant (§VI-B) leave strong-secrecy characterization open
  "even implicitly". The prior attempt's binning gives zero error but only vanishing leakage. I found
  no way to make that leakage exactly zero without losing rate.

## References

- Prior attempt: `attempts/secure-network-coding-general-wiretap/2026-12-12-codex-new-r1-b.md`
  (reduction to almost-entropic cone, undecidable exact comparison for two-source-tap multicast).
- N. Cai, R. W. Yeung, "Secure network coding on a wiretap network," IEEE Trans. Inf. Theory 57(1), 2011.
- T. Cui, T. Ho, J. Kliewer, "On secure network coding with nonuniform or restricted wiretap sets,"
  IEEE Trans. Inf. Theory 59(1):166–176, 2013 (read: author copy of journal version,
  web.njit.edu/~jkliewer/paper/CKH_IT0113.pdf, and arXiv:0911.0467v2). Theorem 1 is the cut bound.
  The text after it notes achievability when the wiretap set is known. Theorem 2 is a single-sink,
  middle-layer-tap counterexample. Theorem 3 is NP-hardness, with the wiretap collection given
  implicitly (all $k$-subsets).
- F. Cheng, R. W. Yeung, "Performance bounds on a wiretap network with arbitrary wiretap sets,"
  IEEE Trans. Inf. Theory 60(6), 2014 (read arXiv:1212.0101). Corollary 2 gives
  $H(M)\le\min_I\operatorname{mincut}(G-I)$. Tightness is shown only for point-to-point parallel channels.
- T. Chan, A. Grant, "Network coding capacity regions via entropy functions," IEEE Trans. Inf. Theory 60(9), 2014
  (read arXiv:1201.1062). §VI covers secrecy, §VI-C the secret-sharing encoding, and §VII-B the
  single-source secure multicast hardness ($P^\ddagger$, taps on source out-edges, many sinks).
- W. Huang, T. Ho, M. Langberg, J. Kliewer, "Reverse edge cut-set bounds for secure network coding," ISIT 2014
  (arXiv:1401.7085), and "Single-unicast secure network coding and network error correction are as hard as
  multiple-unicast network coding," IEEE Trans. Inf. Theory 64(6), 2018 (abstract only). Their hardness uses
  randomness at non-source nodes, which this problem's model excludes.
- R. M. Capocelli, A. De Santis, L. Gargano, U. Vaccaro, "On the size of shares for secret sharing schemes,"
  J. Cryptology 6(3):157–167, 1993 (the $3/2$ bound for $\mathcal P_4$, perfect case; not re-read here,
  and Claim 3 does not depend on it).
- Novelty check: I searched for "secure network coding" with "arbitrary/nonuniform/restricted wiretap
  sets", "cut-set bound tight", "source outgoing", "single sink", and read the theorem statements of
  Cui–Ho–Kliewer, Cheng–Yeung, Chan–Grant and Huang et al. (2014). None states Claim 1 or Claim 2. The
  closest are Cheng–Yeung's point-to-point tightness, which is the special case where the network is
  $N$ parallel $s$–$t$ edges, and Cui–Ho–Kliewer's informal "keys cancelled at intermediate nodes"
  strategy. Claim 1 may well be folklore among specialists. No strong priority claim is made.

## Follow-up and problem-file notes

- The "What is known" section of `problems/secure-network-coding-general-wiretap.md` should cite
  Cheng–Yeung 2014 (explicit cut bound), Cui–Ho–Kliewer 2013 (the cut bound is not tight even for one
  sink; NP-hardness for implicitly given collections) and Huang–Ho–Langberg–Kliewer 2018. The listed
  "Cui, Ho and Kliewer (2013), Achievable strategies for general secure network coding" looks like a
  mis-titled citation of the 2013 T-IT paper above. I did not edit the problem file.
- Open next step: find a computable characterization for **two sinks** with source taps, or a
  two-sink example where the cut bound fails.
