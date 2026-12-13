---
problem: binary-cyclic-codes-asymptotically-good
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: dead-end
status: unverified
---

## Summary

The problem is still open. The one claimed resolution I found is Shi–Wu–Solé, arXiv:1709.09865 v1 (title kept in v2), titled "Long cyclic codes are good" and conditional on GRH. It rests on a false concatenation lemma, and the published version (v4, *IEEE Commun. Lett.* 2018) drops the claim. I prove the exact obstruction. Concatenating an $\mathbb F_q$-linear outer code over $\mathbb F_{q^\ell}$ with an irreducible trace code is cyclic **iff** the outer code is $\mathbb F_{q^\ell}$-linear and cyclic. So the route only moves the question to $\mathbb F_{2^\ell}$-linear cyclic codes, and that question is equivalent to the binary one. I also re-derived Claims 1–3 of `2026-12-12-codex-new-r1-h.md` step by step and checked its inequalities on every binary cyclic code of odd length $\le 61$. There are no violations.

## Approach

First I checked whether the question had been settled. Searches for 2017–2026 work turned up one claimed resolution, Shi–Wu–Solé (SWS), whose v1 abstract says the 50-year-old problem is closed under GRH. I read v1 and v4 of that preprint in full. The v1 argument has three steps:

1. Good quasi-cyclic codes of index $\ell$ give good *additive* cyclic codes over $\mathbb F_{q^\ell}$ (conditional on Artin).
2. These are concatenated with an irreducible cyclic code $S_\ell$ of length $N_\ell$ and dimension $\ell$, where $\gcd(N,N_\ell)=1$.
3. The v1 Lemma IV.2 asserts that the concatenation is cyclic.

Step 3 is where the argument fails. I pin down exactly which outer codes make step 3 true, and show that restricting to those outer codes makes the route circular.

Second, the only prior attempt is `2026-12-12-codex-new-r1-h.md`. It claims a reduction to lengths with $\operatorname{ord}_B(2)=\operatorname{ord}_{\operatorname{rad}B}(2)$, a product ("box") bound, and an explicit family of squarefree bad lengths. I re-derived each step and tested both inequalities exhaustively at small lengths.

## Claims

1. **[proved]** Claims 1–3 of `2026-12-12-codex-new-r1-h.md` are correct as stated. I found no gaps, only routine steps left implicit, which are filled in under Details.
2. **[proved] (twisted-shift lemma).** Let $Q=q^\ell$ and let $\omega\in\mathbb F_Q^\times$ have multiplicative order $m$ with $\mathbb F_q(\omega)=\mathbb F_Q$; equivalently, $\operatorname{ord}_m(q)=\ell$. Let $\gcd(N,m)=1$, and let $C\subseteq\mathbb F_Q^N$ be any $\mathbb F_q$-linear code. Define the concatenation
   $$E(C)=\{(\operatorname{Tr}_{Q/q}(c_i\omega^j))_{r}\;:\;c\in C\}\subseteq\mathbb F_q^{Nm},$$
   indexed by $r\in\mathbb Z/Nm$, where $r\equiv i\pmod N$ and $r\equiv j\pmod m$ (CRT). Then $E(C)$ is cyclic **iff** $C$ is $\mathbb F_Q$-linear and cyclic. In that case $\dim_{\mathbb F_q}E(C)=\ell\dim_{\mathbb F_Q}C$ and $d(E(C))\ge d(C)\,d(S)$, where $S=E(\mathbb F_Q)$ is the irreducible cyclic code of length $m$.
3. **[proved]** Lemma IV.2 of SWS arXiv:1709.09865v1 is false, and so is their claimed Theorem IV.3 ("long cyclic codes over $\mathbb F_q$ are good" under GRH). Take $q=2$, $\ell=2$, $m=N_\ell=3$, $N=5$ and $C=\mathbb F_2^5\subset\mathbb F_4^5$. This $C$ is additive cyclic, $\gcd(5,3)=1$, and $C\rhd S_2$ is not cyclic. The general failure is Claim 2: an additive outer code that is not $\mathbb F_{q^\ell}$-linear never gives a cyclic concatenation. The published version, v4 (2018), retitled "Asymptotically good additive cyclic codes exist", makes no claim about $\mathbb F_q$-linear cyclic codes. Even its additive-cyclic statement (Theorem 3.6) is conditional on Artin's conjecture.
4. **[proved] (the concatenation route is circular).** Fix $\ell\ge1$ and an odd $m>1$ with $\operatorname{ord}_m(2)=\ell$.
   - (a) A good family of binary cyclic codes $[n_i,k_i,d_i]$ gives, by scalar extension, a good family of $\mathbb F_{2^\ell}$-linear cyclic codes with the same lengths, rates and relative distances.
   - (b) Conversely, take a good family of $\mathbb F_{2^\ell}$-linear cyclic codes of lengths $N_i$ with $\gcd(N_i,m)=1$, rate $\ge R$ and relative distance $\ge\delta$. It gives binary cyclic codes of length $mN_i$ with rate $\ge R\ell/m$ and relative distance $\ge\delta\,d(S)/m\ge\delta/m$.

   So the existence question is the same for $\mathbb F_2$ and for $\mathbb F_{2^\ell}$-linear cyclic codes, up to the coprimality side condition in (b). Concatenation with irreducible codes cannot create goodness. It only moves the question between these two equivalent forms. This is presumably folklore: Jensen 1985 gives the concatenated structure of cyclic codes. I claim no novelty for (a) or (b).
5. **[proved] (an obstruction for the box/fiber method).** Let $n=n_1n_2$ be odd, with $\gcd(n_1,n_2)=1$, $e=\operatorname{ord}_{n_1}(2)$ and $n_2\mid 2^e-1$. Fix $a_1\in\mathbb Z/n_1$ whose doubling orbit has size $e$, and **any** subset $A\subseteq\mathbb Z/n_2$. Then $S=\bigcup_x 2^x(\{a_1\}\times A)$ is doubling-stable with $|S|=e|A|$. Its fiber over $a_1$ is exactly $A$, so the fiber codes can be Reed–Solomon codes over $\mathbb F_{2^e}$. In the product of Claim 2 of `2026-12-12-codex-new-r1-h.md` for the factorization $(n_1,n_2)$, the $n_2$-factor always equals $1$. If also $\operatorname{ord}_{n_2}(2)=e$, the $n_1$-factor equals $1$ as well, so the bound is vacuous for that factorization. Example: lengths $n\mid 2^e-1$ in which every prime factor has order $e$; then every factorization is vacuous. Any bound on $\delta$ by the distance of a single fiber code is likewise vacuous, since the fiber can be MDS.
6. **[proved] (exhaustive exact computation).** No nonzero binary cyclic code of odd length $3\le n\le 61$ violates the Claim 1 inequality $RT\le\sum_{t\mid T,\,t\le 1/\delta}\varphi(t)$ or the Claim 2 inequality $R\delta\le\tau(T)P/T$ of `2026-12-12-codex-new-r1-h.md`. The code and table are under Verification.

## Details

**1 (check of codex-new-r1-h).** I re-derived the steps below; numbers refer to that file's claims.

- **Claim 1, repetition step.** Write $F_2[C_H\times C_m]\cong\bigoplus_K K[y]/((y-1)^H)$. In this local ring every nonzero ideal is $((y-1)^j)$, so it contains $(y-1)^{H-1}=(y^H-1)/(y-1)=\sum_{j<H}y^j$ (characteristic 2, $H$ a power of 2). Then $\dim C\le H|S|$ gives $|S|/m\ge R$, and $H\cdot\mathrm{wt}(w)\ge d$ gives $\delta_{\rm odd}\ge\delta$.
- **Claim 1, order of $2^L$.** $\operatorname{rad}m\mid 2^L-1$ gives $\operatorname{rad}m\mid B$. The kernel of $(\mathbb Z/m)^\times\to(\mathbb Z/B)^\times$ then has size $\varphi(m)/\varphi(B)=m/B=T$. Odd-prime lifting the exponent gives $2^{Lu}\equiv1\pmod m$ iff $v_p(u)\ge v_p(m)-v_p(B)$ for all $p$, so $\operatorname{ord}_m(2^L)=T$.
- **Claim 1, strata.** For $a=cu$ with $c=T/t$ and $u$ a unit mod $t$, we have $a(1+Bj)\equiv c(u+uBj)$, and $uBj$ runs over all of $B\mathbb Z/Bt$. Summing the $t$ lifted characters gives $t\,[t\mid j]\,\zeta_B^{uv}$ at $j=tv$, which is nonzero since $t$ is odd. The resulting word at length $m$ is $c$ repetitions of a length-$Bt$ word supported on $t\mathbb Z$. Hence $\delta\le\delta(D_t)/t$. The cutoff $t\le1/\delta$, the totient count, and the rate of the extracted length-$B$ code all follow as stated.
- **Claim 1, the BSS bound $R\delta\le 2/H$.** Some component has $\dim_K I_K\ge RH$, by counting $\sum_K[K:\mathbb F_2]\dim_KI_K=RN$. The element $(y-1)^{H-w}=\sum_{i<H/w}y^{wi}$, placed in that component alone, has weight $\le N/w$.
- **Claim 2, box inclusion.** Here $\operatorname{ord}_{B/b_i}(2)=\operatorname{lcm}_{k\ne i}e_k$. Hence $\gcd(e_i,e_k)\mid g_i$ and $\gcd(e_i,e_k)\mid g_k$, so the congruences $x\equiv g_ij_i\pmod{e_i}$ are compatible.
- **Claim 2, side codes.** A side code is an irreducible $\mathbb F_{q_i}$-cyclic code with no identically zero coordinate. Its average nonzero weight is $b_i(1-1/q_i)/(1-q_i^{-r_i})\le b_iq_i/(q_i+1)$ for $r_i\ge2$. Also $r_i=1$ iff $(q_i-1)a_i\equiv0\pmod{b_i}$, which happens for $\gcd(b_i,q_i-1)$ values of $a_i$.
- **Claim 2, conclusion.** Tensor words have multiplicative relative weight, and scalar extension preserves distance. Summing over $a\in S$ and enlarging to all $a$ gives $R'\delta'\le P$. The combination with Claim 1 is $\sum_t t|A_t|\delta/B\le\tau(T)P$ together with $Rm\le\sum_t t|A_t|$.
- **Claim 3.** Take $z=2^{g/2}$ with $g=2^h$, $h\ge1$. For $p\mid(z^{\ell}+1)/(z+1)$ with $\ell>2^g$ prime, $p\nmid z+1$, since the quotient is $\equiv\ell\pmod{z+1}$ and $\ell>z+1$. Then $\operatorname{ord}_p(2)$ divides $g\ell$ but not $g\ell/2$, and it is not $g$, so it equals $g\ell$. Hence $B=N$, $T=1$, every $g_i=g$, and $\gcd(p_i,2^g-1)=1$. The exponent is $\frac{s(1-1/p_i)}{2^g+1}\ge\frac{2g2^g}{3(2^g+1)}\ge g/3$.

All of this matches the file. Two remarks on scope, neither an error:

- Claim 2 gives no decaying bound for prime-power $B$, nor whenever every $e_i\mid\operatorname{lcm}_{k\ne i}e_k$. There every multi-block factor is $1$, and only the one-block bound $R\delta\lesssim2/3$ remains. Claim 5 describes the code structure in that regime.
- The computation below confirms the inequalities but cannot test sharpness. At $n\le61$ the actual $\max R\delta$ is at most $0.445$ (attained at $n=3$) and at most $0.178$ for $n\ge11$, while the bound is at least $0.20$ everywhere.

**2 (twisted-shift lemma).** Fix a coordinate $i$. The map $x\mapsto(\operatorname{Tr}(x\omega^j))_{j\in\mathbb Z/m}$ is $\mathbb F_q$-linear and injective. If $\operatorname{Tr}(x\omega^j)=0$ for all $j$, then $\operatorname{Tr}(xy)=0$ for all $y$ in the $\mathbb F_q$-span of the $\omega^j$. That span is $\mathbb F_q[\omega]=\mathbb F_Q$, and the trace form is nondegenerate, so $x=0$. Hence $E$ is injective and $\dim_{\mathbb F_q}E(C)=\dim_{\mathbb F_q}C$.

Let $\sigma$ be the cyclic shift on $\mathbb Z/Nm$, $(\sigma w)_r=w_{r-1}$. Under CRT, $r-1$ corresponds to $(i-1,j-1)$, so
$$(\sigma E(c))_{(i,j)}=\operatorname{Tr}(c_{i-1}\omega^{j-1})=E(Uc)_{(i,j)},\qquad (Uc)_i:=\omega^{-1}c_{i-1}.$$
Thus $\sigma E(C)=E(UC)$. By injectivity, $E(C)$ is cyclic iff $UC\subseteq C$.

- **Only if.** $U^N$ is multiplication by $\omega^{-N}$. Since $\gcd(N,m)=1$, $\omega^{-N}$ generates $\langle\omega\rangle$, so $\mathbb F_q[\omega^{-N}]=\mathbb F_q[\omega]=\mathbb F_Q$. A $U$-stable $\mathbb F_q$-linear $C$ is therefore closed under multiplication by $\mathbb F_Q$, so it is $\mathbb F_Q$-linear. Multiplying $UC\subseteq C$ by $\omega$ then gives shift-invariance.
- **If.** Shift-invariance and $\mathbb F_Q$-linearity give $UC\subseteq C$.
- **Parameters.** $\dim_{\mathbb F_q}=\ell\dim_{\mathbb F_Q}$. For each $i$ with $c_i\ne0$, the inner word is a nonzero word of $S$, and these inner words sit on disjoint CRT fibers. This gives the distance bound. $\square$

**3.** In the example, $\operatorname{Tr}_{\mathbb F_4/\mathbb F_2}(1)=0$ and $\operatorname{Tr}(\omega)=\operatorname{Tr}(\omega^2)=1$. For $c\in\mathbb F_2^5$ the concatenated word is $c_{r\bmod5}\cdot[r\not\equiv0\bmod3]$. Every such word vanishes on $3\mathbb Z/15$. The word for $c=(1,\dots,1)$ is `011011011011011`, and its shift `101101101101101` is $1$ at $r=0$, so it is not a codeword. `code/sws_counterexample.py` confirms this and checks the positive direction for $C=\mathbb F_4^5$ and for the $\mathbb F_4$-repetition code.

The relevant text of v1, read in full:

- Abstract: "Concatenating these codes with an irreducible cyclic code shows that long cyclic codes over finite fields are good."
- Lemma IV.2: "If C is additive $\mathbb F_q$-linear cyclic of length N, and $(N,N_\ell)=1$, then $C\rhd S_\ell$ is a cyclic code."
- The proof of Lemma IV.2 verifies only $\mathbb F_q$-linearity and a trace representation.

v4, read in full, retitles the paper and keeps only additive constacyclic results (Theorem 3.4) and additive cyclic results under Artin (Theorem 3.6, Corollary 3.7).

**4.**

- (a) Use the scalar-extension argument already in `2026-12-12-codex-new-r1-h.md`, Details 1: expand a nonzero word in an $\mathbb F_2$-basis of $\mathbb F_{2^\ell}$. Some coordinate is a nonzero binary codeword whose support lies inside the support of the original word.
- (b) Apply Claim 2 with $q=2$. $\operatorname{ord}_m(2)=\ell$ gives an $\omega$ of order $m$ generating $\mathbb F_{2^\ell}$. The code $E(C)$ is binary cyclic of length $mN_i$, with rate $\ell k/(mN_i)$ and relative distance $\ge(d/N_i)(d(S)/m)$, where $d(S)\ge1$. For $m=2^\ell-1$, $S$ is the simplex code and $d(S)/m=2^{\ell-1}/(2^\ell-1)$.

The side condition $\gcd(N_i,m)=1$ cannot be dropped by this method: without it, $\mathbb Z/N\times\mathbb Z/m$ is not cyclic and the concatenation is only an abelian code.

**5.**

- Doubling acts trivially on $\mathbb Z/n_2$ after $e$ steps ($n_2\mid2^e-1$), and the orbit of $a_1$ has size exactly $e$. So $2^x(a_1,y)=(a_1,y')$ forces $e\mid x$ and $y'=y$.
- Hence the sets $2^x(\{a_1\}\times A)$ for $x\in\mathbb Z/e$ are disjoint, and their union is doubling-stable with fiber $A$ over $a_1$.
- Over the splitting field, the fiber code is the span of the characters $\chi_y$ for $y\in A$. Since every $y\in\mathbb Z/n_2$ is fixed by $2^e$, every subset $A$ is admissible. In particular, an interval $A$ gives a Reed–Solomon code of length $n_2\mid 2^e-1$ over $\mathbb F_{2^e}$, which is MDS.
- In Claim 2's notation for the factorization $(n_1,n_2)$, $q_2=2^{\gcd(\operatorname{ord}_{n_2}(2),e)}$ and $\operatorname{ord}_{n_2}(2)\mid e$. So $q_2-1=2^{\operatorname{ord}_{n_2}(2)}-1\equiv0\pmod{n_2}$, which makes $\gcd(n_2,q_2-1)=n_2$ and the $n_2$-factor $1$. If $\operatorname{ord}_{n_2}(2)=e$, then $g_1=e$ and $q_1=2^e\equiv1\pmod{n_1}$, so the $n_1$-factor is $1$ too.

The code $C_S$ is exactly Jensen's concatenation of that outer code with the irreducible binary code of length $n_1$ whose nonzeros are the orbit of $a_1$. By Claim 2 it has $d\ge d_{\rm out}d_{\rm in}$.

**[heuristic]** In this regime the remaining difficulty therefore sits in the inner irreducible codes of length $n_1$ and dimension $e$. Their weights are governed by Gauss periods of a subgroup of $\mathbb F_{2^e}^\times$ of index $(2^e-1)/n_1$. Once $n_1\ll2^{e/2}$, the Weil bound says nothing about these periods. This is the Evra–Kowalski–Lubotzky uncertainty-principle regime. The remark does not cover general codes at these lengths, which are sums over several orbits $a_1$.

## Verification

Exhaustive exact computation (code in `code/`):

- `cycdist.c` computes exact minimum distances. It enumerates all $2^k$ codewords by Gray code when $k\le30$. Otherwise it searches weights $w=1,2,\dots$ for a word through coordinate $0$ with $c(x)h(x)\equiv0 \bmod x^n-1$.
- `check_bounds.py NMIN NMAX` factors $x^n-1$ over $\mathbb F_2$ via cyclotomic cosets in $\mathbb F_{2^{\operatorname{ord}_n 2}}$ and enumerates all nonzero cyclic codes.
- For every code it checks the codex Claim 1 and Claim 2 inequalities, with $P$ minimized over all pairwise coprime factorizations of $B$. It also records $\max R\delta$.
- Commands: `cc -O2 -o cycdist cycdist.c && python3 check_bounds.py 3 61` (I ran it as `3 31` and `33 61`; a few minutes on a laptop, dominated by the $2^{k}$ enumerations with $k\le30$). The program prints one line per $n$.
- Sanity checks against known codes: $[23,11,8]$ (even Golay subcode), $[31,11,11]$ (BCH), $[17,8,6]$ (QR).

| n | #codes | T | B | max $R\delta$ (code) | codex Claim-2 bound |
|---|---|---|---|---|---|
| 3 | 3 | 1 | 3 | 0.4444 ([3,2,2]) | 0.7778 |
| 5 | 3 | 1 | 5 | 0.3200 ([5,4,2]) | 0.7333 |
| 7 | 7 | 1 | 7 | 0.2449 ([7,6,2]) | 0.7143 |
| 9 | 7 | 3 | 3 | 0.1975 ([9,8,2]) | 0.5185 |
| 11 | 3 | 1 | 11 | 0.1653 ([11,10,2]) | 0.6970 |
| 13 | 3 | 1 | 13 | 0.1420 ([13,12,2]) | 0.6923 |
| 15 | 31 | 1 | 15 | 0.1778 ([15,10,4]) | 0.6889 |
| 17 | 7 | 1 | 17 | 0.1661 ([17,8,6]) | 0.6863 |
| 19 | 3 | 1 | 19 | 0.0997 ([19,18,2]) | 0.6842 |
| 21 | 63 | 1 | 21 | 0.1633 ([21,9,8]) | 0.5556 |
| 23 | 7 | 1 | 23 | 0.1664 ([23,11,8]) | 0.6812 |
| 25 | 7 | 5 | 5 | 0.0768 ([25,24,2]) | 0.2933 |
| 27 | 15 | 9 | 3 | 0.0713 ([27,26,2]) | 0.2593 |
| 29 | 3 | 1 | 29 | 0.0666 ([29,28,2]) | 0.6782 |
| 31 | 127 | 1 | 31 | 0.1259 ([31,11,11]) | 0.6774 |
| 33 | 31 | 1 | 33 | 0.1212 ([33,22,6]) | 0.6768 |
| 35 | 63 | 1 | 35 | 0.0980 ([35,20,6]) | 0.5238 |
| 37 | 3 | 1 | 37 | 0.0526 ([37,36,2]) | 0.6757 |
| 39 | 31 | 1 | 39 | 0.1026 ([39,26,6]) | 0.6752 |
| 41 | 7 | 1 | 41 | 0.1190 ([41,20,10]) | 0.6748 |
| 43 | 15 | 1 | 43 | 0.1060 ([43,14,14]) | 0.6744 |
| 45 | 255 | 3 | 15 | 0.0869 ([45,22,8]) | 0.4593 |
| 47 | 7 | 1 | 47 | 0.1249 ([47,23,12]) | 0.6738 |
| 49 | 31 | 7 | 7 | 0.0450 ([49,27,4]) | 0.2041 |
| 51 | 255 | 1 | 51 | 0.1046 ([51,17,16]) | 0.6732 |
| 53 | 3 | 1 | 53 | 0.0370 ([53,52,2]) | 0.6730 |
| 55 | 31 | 1 | 55 | 0.1058 ([55,20,16]) | 0.6727 |
| 57 | 31 | 1 | 57 | 0.0936 ([57,19,16]) | 0.6725 |
| 59 | 3 | 1 | 59 | 0.0333 ([59,58,2]) | 0.6723 |
| 61 | 3 | 1 | 61 | 0.0322 ([61,60,2]) | 0.6721 |

**Total violations: 0** for odd $3\le n\le 61$. This confirms the inequalities of Claims 1–2 of `2026-12-12-codex-new-r1-h.md` on these lengths. It says nothing about asymptotics.

The counterexample of Claim 3 is checked by `python3 code/sws_counterexample.py`, which prints `cyclic? False` for $C=\mathbb F_2^5$ and `cyclic? True` for the $\mathbb F_4$-linear outer codes.

No Lean formalization. There is no frozen statement (`lean_status: pending`). Claims 2–4 are short field-theoretic arguments, and the finite example is checked by the script.

## Dead ends

- **SWS concatenation route (Claims 2–4).** Additive cyclic codes over $\mathbb F_{q^\ell}$ are good (conditionally on Artin), but they cannot be pushed down to $\mathbb F_q$-linear cyclic codes by concatenation. A concatenation with an irreducible trace code is cyclic exactly when the outer code is $\mathbb F_{q^\ell}$-linear cyclic, and that is the original open problem over a larger field, equivalent to the binary one by Claim 4. Other bijective coordinate maps were not examined, only the CRT concatenation the paper uses. The CRT twist $(i,j)\mapsto(i+1,j+1)$ is forced by requiring a single cyclic shift of length $Nm$. Do not retry this route.
- **Fiber/box bounds in the equal-order regime (Claim 5).** For each $a_1$ I tried to bound $\delta$ by the distance of the fiber code $D_{a_1}$, an $\mathbb F_{2^{o(a_1)}}$-linear cyclic code of length $n_2$ with spectrum $S_{a_1}$. This generalizes the boxes of codex Claim 2. It is vacuous whenever $n_2\mid2^{o(a_1)}-1$, because fibers are then arbitrary sets and fiber codes can be MDS. For the single-orbit codes of Claim 5, the remaining constraint is the inner irreducible code. The missing ingredient there is, heuristically, a character-sum (Gauss-period) estimate for subgroups of index $\gg2^{e/2}$. Averaging bounds such as $\delta\le(1-1/q)/(1-q^{-r})$ also give nothing better than $\approx1/2$ there.
- **Singleton/averaging on fibers.** Combining $\delta\le\delta(D_{a_1})$ with the Singleton bound and $\sum_{a_1}|S_{a_1}|=Rn$ only reproduces Singleton for $C$.

## References

- Prior attempt: `attempts/binary-cyclic-codes-asymptotically-good/2026-12-12-codex-new-r1-h.md`. Its Claims 1–3 are checked here (Claim 1 of this file), and Claim 5 explains its stated scope limit.
- M. Shi, R. Wu, P. Solé, "Long cyclic codes are good," arXiv:1709.09865v1 (28 Sep 2017), read in full. Abstract, §IV, Lemma IV.2 and Theorem IV.3 are refuted in Claim 3.
- M. Shi, R. Wu, P. Solé, "Asymptotically good additive cyclic codes exist," arXiv:1709.09865v4 (9 Sep 2018), read in full. Published in *IEEE Commun. Lett.*, 2018, DOI 10.1109/LCOMM.2018.2863370 (I did not open the journal page).
- J. M. Jensen, "The concatenated structure of cyclic and abelian codes," *IEEE Trans. Inf. Theory*, vol. 31, no. 6, pp. 788–793, 1985. Cited from memory for the structure theorem behind Claims 4–5; I did not re-read it.
- S. Evra, E. Kowalski, A. Lubotzky, "Good cyclic codes and the uncertainty principle," arXiv:1703.01080 (v2, Apr 2017), abstract read. A weak positive-characteristic uncertainty principle would imply good cyclic codes. Claim 5 locates where such a principle would have to act.
- C. Martínez-Pérez, W. Willems, "Is the class of cyclic codes asymptotically good?," *IEEE Trans. Inf. Theory* 52(2), 2006, cited via the prior attempt.
- **Novelty check.** Web searches run 2026-12-12:
  - "binary cyclic codes asymptotically good arXiv 2025"
  - "'cyclic codes' 'asymptotically good' open problem resolved 2026"
  - "additive cyclic codes asymptotically good unconditional"

  They found no unconditional or conditional resolution in force. The recent hits are unrelated: arXiv:2504.11010 on distance–dual-distance products, arXiv:2606.02262 on self-dual cyclic codes beating the square-root bound (not linear distance), and Fan–Liu arXiv:1911.09350 on $\mathbb Z_2\mathbb Z_4$-additive cyclic codes (not $\mathbb F_2$-linear cyclic). An open-problems site, emergentmind.com, still lists the problem as open. I found no written refutation of SWS v1 Lemma IV.2 in the sources checked, but the v4 retraction suggests the authors noticed it. Claims 2–4 are elementary and probably folklore given Jensen's paper. Their value here is to make the obstruction precise.

**Suggested problem-file updates (not made here).**

- The "Pitfalls" bullet lists additive cyclic codes as "known to contain good families". The published SWS result (Theorem 3.6) for $\lambda=1$ is conditional on Artin's conjecture; only additive *constacyclic* codes (Theorem 3.4, which needs $\lambda\ne1$ and hence $q>2$) are unconditional there.
- It would also help to record that the "Long cyclic codes are good" claim of arXiv:1709.09865 (v1; same title in v2) was withdrawn and is false (Claim 3).
