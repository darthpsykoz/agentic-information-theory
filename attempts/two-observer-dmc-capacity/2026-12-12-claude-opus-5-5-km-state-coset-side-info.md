---
problem: two-observer-dmc-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: dead-end
status: unverified
---

## Summary

This attempt continues the work on the binary Körner–Marton state channel $W_q$ below full
rate. It tries both ends of the open gap at the benchmark $q=1/16$, $(R_1,R_2)=(1/2,1)$, where
$0.914\le C\le0.99905$ (`2026-12-07-claude-opus-5-5-km-state-exact-regions.md`).

- **Achievability.** I give a new linear scheme, the *coset side-information* scheme, for
  rates $r<1$. Observer 1 sends the syndrome of $S$ with respect to observer 2's quantizer code
  $C_{\rm q}$. This hands the decoder $HX$ for free. With $u=h_2(D)$ the scheme reaches the
  corner $M(u)=(u,\,1,\,1+u-F_q(u))$, plus a hashed family $(u,\,r+F_q(u)-u,\,r)$.
  At $(1/2,1)$ alone it gives $0.8686$, which beats the nested scheme alone ($0.804$).
  However, I prove that **every** point of the family lies inside the time-sharing envelope of
  decode-and-forward (DF) and the nested scheme. So the benchmark inner bound stays at $0.914$.
  This is recorded evidence *for* Conjecture 7 of the 2026-12-07 attempt.
- **Converse.** I analyse codes that meet the cut-set face $r=c+R_1$ ($R_1\le h$). I prove that
  such codes are forced into a rigid structure (Claim 4). Inside that structure, the
  conjectured converse $R_2\ge c+2R_1$ on this face follows from the single inequality
  $I(B^n;V)\ge nr-o(n)$. I could not prove it, and I record the obstruction.

The general problem and the frozen computability statement remain open. No Lean.

## Approach

Notation follows the 2026-12-07 attempt:

- the input is $X$; observer 1 sees $S$ and observer 2 sees $(T,B)$, where $S=T\oplus Z$,
  $B=X\oplus Z$ and $A=X\oplus S=B\oplus T$;
- $T$ is uniform and $Z\sim$ Bern$(q)$, i.i.d.; $T$, $Z$ and $X$ are mutually independent;
- $h=h_2(q)$, $c=1-h$, $F=F_q(u)=h_2(q\star h_2^{-1}(u))$;
- $U=g_1(S^n)$ and $V=g_2(T^n,B^n)$.

All earlier schemes below full rate either decode at observer 2 or forward an uncoded
(sub)word. The natural gap is a scheme in which the decoder uses the codebook structure jointly
with the KM-type syndromes. Codex's nested scheme lets observer 1 send a syndrome of rate
$F(u)$ so that the decoder can recover the full noise $E\oplus Z$. Below full rate this seemed
wasteful, since the codebook redundancy could replace part of observer 1's syndrome. That idea is
the coset side-information scheme. It is correct, but it turns out to be dominated.

## Claims

1. **[proved]** (Coset side-information corner.) Let $D\in[0,1/2]$, $u=h_2(D)$ and
   $F=F_q(u)$. Every rate $r<1+u-F$ is achievable at link rates $(R_1,R_2)=(u,1)$, so
   $M(u)=(u,1,1+u-F)$ is an achievable corner. At $u=1/2$, $q=1/16$ the corner gives
   $C(W_{1/16},1/2,1)\ge 1.5-F_{1/16}(1/2)=0.868631$.
2. **[sketch]** (Hashed variant.) For every $r\le 1+u-F$, the point $(u,\ r+F-u,\ r)$ is
   achievable.
3. **[proved]** (Domination.) Every point of Claims 1–2 is weakly dominated: it has no larger
   $R_1$ or $R_2$ and no smaller $r$ than some time-sharing of the DF corner $(0,c,c)$ (or its
   rate reductions $(0,s,s)$, $s\le c$) with the nested point $N(u,r')=(F,\ r'+F-u,\ r')$ of
   Claim 3 of `2026-12-03-codex-attack-two-observer.md`, at the **same** $u$.
   - For the corner $M(u)$ with $0<u<1$ the domination is strict in rate: the mixture gives
     $1-\lambda h>1+u-F$.
   - Hence adding the family does not change the envelope of the 2026-12-07 attempt (Claim 5
     there). Example at $q=1/16$, $u=1/2$: the mixture with $\lambda=0.28031$ on DF uses links
     $(0.45439,\,1.00000)$ and reaches rate $0.90545>0.86863$.
4. **[proved]** (Structure on the cut-set face.) Let $R_1\in(0,h]$, and take a sequence of
   reliable codes whose rates tend to $r=c+R_1$ at link rates $(R_1,R_2)$. All quantities
   below are normalized by $n$; "$\to$" means the difference is $o(n)$. Then:
   - (a) $H(B^n)\to n$: the channel output at observer 2 is asymptotically uniform, although
     $H(X^n)\to nr<n$.
   - (b) $H(U)\to nR_1$ and $I(U;T^n,B^n)\to0$.
   - (c) $I(X^n;V)\to nc$, $I(X^n;T^n,B^n\mid V)\to0$ and $H(X^n\mid V)\to nR_1$.
   - (d) $I(U;V)\to0$ and $H(U\mid X^n,V)\to0$: given $V$, $U$ and $X^n$ are essentially in
     bijection.
   - (e) $H(V\mid B^n)=I(V;T^n\mid B^n)\ge nR_1-o(n)$.
   - (f) Consequently
     $$H(V)\ \ge\ I(V;B^n)+nR_1-o(n)\ =\ n(c+R_1)+I(Z^n;V\mid X^n)+o(n)\ \ (\text{up to }o(n)).$$
     So the face converse $R_2\ge c+2R_1$ follows from the single inequality
     $I(B^n;V)\ge n(c+R_1)-o(n)$. Equivalently, it follows from
     $I(Z^n;V\mid X^n)\ge nR_1-o(n)$, which is the face case of the missing bound on
     $E$ in Claim 6 of the 2026-12-07 attempt. I prove only this sufficiency, not a converse
     implication.
   - Also, exactly and for every code, $U\perp(X^n,Z^n)$, because $S^n\perp(X^n,Z^n)$.
5. **[conjectural]** On the face $r=c+R_1$, $R_1\le h$, the converse $R_2\ge c+2R_1$ holds. With
   Claim 4 this would make Region II of the 2026-12-07 attempt the exact set where
   $C=c+R_1$ for $R_1\le h$. This is the special case of that attempt's Conjecture 7 on the
   cut-set face, and Claim 3 adds evidence for it.

## Details

### Claim 1

Fix $D\in(0,1/2)$ (the endpoints are DF-like and S-forwarding, treated at the end), a slack
$\delta>0$, and a block length $n$.

**Codes.**

- $C_{\rm q}\subseteq\mathbb F_2^n$ is a uniformly random subspace of dimension $k_{\rm q}$,
  with $1-k_{\rm q}/n=u-\delta$.
- $H$ is a parity-check map with $\ker H=C_{\rm q}$. So $HQ=0$ for every $Q\in C_{\rm q}$, and
  link 1 carries $n-k_{\rm q}=n(u-\delta)$ bits.
- The codebook $C_x$ has $2^{nr}$ i.i.d. uniform words, drawn independently of everything else.

**Quantization (as in codex Claim 3).**

- In the ideal law, $Q$ is uniform on $C_{\rm q}$, $E\sim$ Bern$(D)^n$ is independent, and
  $T=Q\oplus E$.
- Because $n-k_{\rm q}<n(h_2(D)-\delta')$, codex's collision argument shows that the expected
  total-variation distance of this ideal $T$ from uniform tends to $0$.
- Observer 2 draws $Q\sim P_{Q\mid T}$.

**Messages.**

- Observer 1 sends $HS$.
- Observer 2 sends the $n$-bit word $Y'=A\oplus Q$. This is $Y'=X\oplus N$ with
  $N:=S\oplus Q=E\oplus Z\sim$ Bern$(p)^n$, $p=q\star D$. In the ideal law, $N$ is independent
  of $X$.

**Decoding.**

- Since $HQ=0$, $HS=HN$. The decoder forms $HY'\oplus HS=HX$.
- It outputs the unique $x'\in C_x$ such that $Hx'=HX$ and $x'\oplus Y'$ lies in the
  $\delta$-typical set $\mathcal T_p$ (size $\le2^{n(h_2(p)+\delta)}$).

**Error analysis.**

- The true $x$ fails the test with probability $\Pr[N\notin\mathcal T_p]\to0$.
- A wrong codeword $x'\ne x$ passes iff $n':=x'\oplus Y'\in\mathcal T_p$ and $Hn'=HN$. Since
  $x'$ is uniform and independent of $(x,N,H)$, the word $n'$ is uniform. The probability is
  therefore $2^{-n}\cdot|\{n'\in\mathcal T_p: H(n'\oplus N)=0\}|$.
- In expectation over $C_{\rm q}$, that count is at most $1+2^{n(h_2(p)+\delta)}2^{-n(u-\delta)}$,
  by the subspace inclusion bound $\Pr[d\in C_{\rm q}]\le2^{-(n-k_{\rm q})}$ for $d\neq0$.
- The union bound over $2^{nr}$ codewords gives expected error at most
  $o(1)+2^{n(r-1)}+2^{n(r+F-u-1+2\delta)}$. This tends to $0$ when $r<1+u-F-2\delta$.

**Transfer and derandomization.**

- The error event is a function of $(X,T,Q,Z)$, with $X$ independent of $(T,Z)$. Codex's
  total-variation transfer from the ideal law to the actual law (uniform $T$) therefore applies
  verbatim.
- The sum of the expected quantizer error and the expected decoding error tends to $0$. So
  some deterministic pair $(C_{\rm q},C_x)$ works.
- Observer 2's randomized $Q$ is replaced, for each $T$, by the value minimizing the
  conditional error averaged over $(X,Z)$. This is legitimate because $(X,Z)\perp T$.
- Selecting exactly $\max(1,\lfloor2^{nr}\rfloor)$ messages and absorbing the link slack
  $\varepsilon$ is done as in the earlier attempts.

**Endpoints.**

- $u=1$ ($Q=0$, $H=\mathrm{id}$) is S-forwarding $(1,1,1)$.
- $u=0$ ($Q=T$, $H=0$) sends $B$, giving rate $<c$, which DF already beats.

**Numerical value.** $h_2^{-1}(1/2)=0.110028$ and $F_{1/16}(1/2)=0.631369$, so the corner gives
$0.868631$ (`code/km_state_joint_decoding.py`).

### Claim 2 (sketch)

Keep $\ker H=C_{\rm q}$, so link 1 carries rate $u$. Observer 2 sends $G(A\oplus Q)=G(X\oplus N)$
for a uniformly random linear $G$ of rate $\rho=r+F-u+\delta$. The decoder looks for
$(x',n')\in C_x\times\mathcal T_p$ with $Hn'=HN$ and $G(x'\oplus n')=G(X\oplus N)$. The four
undetected-error classes and their union-bound exponents are:

| error class | union-bound exponent | negative because |
|---|---|---|
| $x'=x$, $n'\ne N$ | $F-u-\rho$ | $\rho>F-u$ |
| $x'\ne x$, $n'=N$ | $r-\rho$ | $u<F$ |
| $x'\oplus n'\ne x\oplus N$, both differ | $r+F-u-\rho$ | slack $\delta$ |
| $x'\oplus n'=x\oplus N$, $n'\ne N$ | $r+F-1-u$ | $r<1+u-F$ |

In the last row $G$ gives no help, and the event needs $x\oplus N\oplus n'\in C_x$. The quantizer
part and the transfer are as in Claim 1. I label this a sketch because I did not write out the
joint expectation over $(C_{\rm q},G,C_x)$ in full. Claim 3 makes the family irrelevant in any
case.

### Claim 3

Fix $u\in[0,1]$ and $F=F_q(u)\ge u$. Recall $F\ge h$ (Mrs. Gerber) and that codex Claim 3 gives
the reduced-rate nested points $N(u,r')=(F,\,r'+F-u,\,r')$ for $r'\le1$.

- **Choice of mixture.** Put $\lambda=1-u/F\in[0,1]$. Mix $(0,s,s)$, $s\le c$, with weight
  $\lambda$ and $N(u,r')$ with weight $1-\lambda$.
- **The mixture's rates.**
  - Link 1: $(1-\lambda)F=u$.
  - Rate: $\lambda s+(1-\lambda)r'$.
  - Link 2 minus rate: $(1-\lambda)(F-u)\le F-u$.
- **Range of rates.** The mixed rate ranges continuously over $[0,\ 1-\lambda h]$, and
  $1-\lambda h=1-h(F-u)/F\ \ge\ 1-(F-u)=1+u-F$ because $F\ge h$.
- **Domination.** Hence every hashed point $(u,r+F-u,r)$ with $r\le1+u-F$ is matched by a
  mixture with the same $R_1$ and rate and no larger $R_2$.
- **Strict domination of the corner $M(u)$.** Take instead
  $\lambda=\max\{1-u/F,\ (F-u)/(h+F-u)\}$ with $s=c$, $r'=1$. Then:
  - link 1 is $(1-\lambda)F\le u$;
  - link 2 is $\lambda c+(1-\lambda)(1+F-u)\le1$, which is equivalent to
    $\lambda\ge(F-u)/(h+F-u)$;
  - the rate is $1-\lambda h$.

  Both terms of the max are $<(F-u)/h$ when $0<u<1$, because $F>h$ there. So
  $1-\lambda h>1+u-F$ and the domination is strict.
- **Numbers at $q=1/16$, $u=1/2$.** $\lambda=0.280309$, links $(0.454391,\,1.000000)$, rate
  $0.905455$.
- **LP confirmation.** The LP in `code/km_state_joint_decoding.py` adds $401$ corners $M(u)$
  and $401\times41$ hashed points to the 2026-12-07 envelope. Every listed test point,
  including $(1/2,1)$, is unchanged: $0.91427$.

### Claim 4

Fix codes with $\log M\ge nr_n-1$, $r_n\to r=c+R_1$, $\log K_i\le n(R_i+\varepsilon_n)$, and
error $\to0$. The message is uniform and $X=f(m)$.

- **Fano.** Fano gives $I(X;U,V)\ge nr-o(n)$, $H(X)\le nr+o(n)$ and $H(X\mid U,V)=o(n)$.
- **Cut-set chain.**
  - $I(X;U,V)\le I(X;T,B,U)=I(X;B)+H(U\mid T,B)$. This uses $T\perp(X,B)$ and
    $H(U\mid X,T,B)=0$ (since $Z=X\oplus B$).
  - Bound each term: $I(X;B)=H(B)-nh\le nc$, and $H(U\mid T,B)\le H(U)\le n(R_1+\varepsilon_n)$.
  - The total is at most $nr+o(n)$, so every slack in the chain is $o(n)$.
  - This gives (a), (b), and $I(X;T,B,U)-I(X;U,V)=o(n)$.
- **Part (c).**
  - $I(X;V)\ge I(X;U,V)-H(U)\ge nc-o(n)$.
  - $X-(T,B)-V$ gives $I(X;V)\le I(X;T,B)=I(X;B)\le nc$, hence $I(X;T,B\mid V)=o(n)$.
  - Finally $H(X\mid V)=H(X)-I(X;V)=nR_1+o(n)$.
- **Part (d).** $I(X;U\mid V)=H(X\mid V)-o(n)=nR_1-o(n)$. On the other hand,
  $I(X;U\mid V)=H(U\mid V)-H(U\mid X,V)\le H(U)-I(U;V)-H(U\mid X,V)\le nR_1+o(n)-I(U;V)-H(U\mid X,V)$.
- **Exact independence.** $S=T\oplus Z$ with $T$ uniform and independent of $(X,Z)$. So
  $S\perp(X,Z)$, and hence $U\perp(X,Z,B)$ exactly.
- **Part (e).**
  - $H(U\mid B)=H(U)\ge nR_1-o(n)$.
  - $H(U\mid B)\le I(U;X,V\mid B)+H(U\mid X,V)$, and $H(U\mid X,V)=o(n)$ by (d).
  - $I(U;X,V\mid B)=I(U;X\mid B)+I(U;V\mid X,B)$. The first term is $\le I(U;X,B)=0$; the
    second is $\le H(V\mid B)$.
- **Part (f).**
  - $H(V)\ge I(V;T,B)=I(V;B)+H(V\mid B)$.
  - With $X-B-V$, $I(V;B)=I(V;X)+I(V;Z\mid X)$.
  - (c) and (e) give $H(V)\ge n(c+2R_1)+[I(V;B)-n(c+R_1)]-o(n)$.
  - The bracket is $I(V;Z\mid X)-nR_1+o(n)$, which gives the stated sufficient condition.
- **Output.** The LP printout is in `code/km_state_joint_decoding.log`.

## Verification

- Claims 1, 3 and 4 were derived by hand.
- I re-checked Claim 3's two inequalities ($F\ge h$, $F\ge u$) at the boundary cases
  $u\in\{0,1\}$:
  - $u=0$ gives $\lambda=1$, which is DF, and $M(0)=(0,1,c)$ is dominated by DF itself;
  - $u=1$ gives $\lambda=0$, which is S-forwarding.
- Numerics are in `code/km_state_joint_decoding.py`, with exact parameters:
  - $q=1/16$;
  - a $D$ grid of 401 points on $[0,1/2]$;
  - an $r$ grid of 41 points per $u$ for the hashed family;
  - the scipy HiGHS LP.
- The output is reproduced in this file (Claim 3). The values are floating-point and are used
  only as a cross-check of the analytic domination proof.
- There is no Lean formalization: the operational coding theorems (random linear codes,
  likelihood-encoder transfer) are not available in operational form in
  `InfoTheory.Known`/`Bridge`.

## Dead ends

- **Coset side-information / joint linear decoding below full rate (Claims 1–3).**
  - It looked promising because observer 1's syndrome rate $F(u)$ in the nested scheme is
    "too much" when the codebook has redundancy.
  - Lowering it to $u$ is indeed possible, but it costs exactly the rate that time-sharing with
    DF already saves.
  - The obstruction is the inequality $1-h(F-u)/F\ge1+u-F$, that is, $F\ge h$. Mixing DF with
    nested at the same $u$ always wins.
  - Any improvement of the $0.914$ benchmark must use a mechanism that is not
    "decoder learns a linear function of $X$ plus a BSC$(q\star D)$ view of $X$".
- **Proving $I(Z^n;V\mid X^n)\ge nR_1$ on the cut-set face from (a)–(e) by Shannon
  inequalities.** Every decomposition I tried returns to one of two places:
  - the already-known $H(V\mid B)\ge nR_1$; or
  - an unbounded cross term, $I(T;Z\mid V,X)$ or $I(B;T\mid V)$, which equals $nh$ for the
    S-forwarding map $V=A$.

  S-forwarding violates (c) ($I(X;V)=0$). The missing inequality must therefore use (c) and
  the key-mixing jointly. In particular it must use that, given $V$, $X$ is asymptotically
  independent of $W:=T\oplus B$ while $U=g_1(X\oplus W)$ is asymptotically a function of
  $(X,V)$. A "conditional Körner–Marton" lemma of the form
  $$\bigl[X\perp W\mid V,\ \ U=g_1(X\oplus W)\approx f(X,V)\bigr]\ \Rightarrow\ H(B\mid V)\le n(h-R_1)+o(n)$$
  is what is missing. I found no such lemma in the literature I know (Körner–Marton 1979,
  Ahlswede–Han 1983 on modulo-sum converses). Plain Mrs. Gerber cannot supply it, because
  $Z$ is not independent of $T$ given $(A,V)$ when $X$ is nonuniform. This is the same
  obstruction as in `2026-12-06-claude-opus-5-5-review-km-state.md`.
- **Concavity/1-Lipschitz extrapolation from the full-rate frontier.** Concavity of
  $C(W,\cdot,\cdot)$ gives lower bounds by interpolation and upper bounds only through
  extrapolation of known upper bounds. The only quantitative sub-full-rate upper bound is codex
  Claim 2, whose slack $b(r)=h_2(\sqrt{(\ln2/2)(1-r)})$ has infinite slope at $r=1$. No chord
  argument can turn the exact full-rate frontier into a bound below $0.999$ at the benchmark.

## Novelty check

Sources checked:
- all five earlier attempts in this directory;
- the problem file;
- the literature listed in `2026-12-03-codex-attack-two-observer.md` (Körner–Marton 1979;
  Zamir–Shamai–Erez 2002; Aleksic–Razaghi–Yu 2009; Kang–Ulukus 2011; Guo–Draper–Yu 2026).

The coset side-information construction is a routine combination of linear binning and
syndrome side information. Its point here is only the domination result for $W_q$, which I
have not seen stated. Claim 4 is new only as a structural statement for this channel. I did not
run a fresh web search; the results are channel-specific and the relevant primary sources were
already surveyed by the earlier attempts.

## References

- `2026-12-07-claude-opus-5-5-km-state-exact-regions.md` (envelope, Claim 6 inequality,
  Conjecture 7; this attempt adds evidence for Conjecture 7 and isolates its face case).
- `2026-12-03-codex-attack-two-observer.md` (nested scheme, quantizer/transfer argument,
  full-rate converse).
- `2026-12-06-claude-opus-5-5-review-km-state.md` (obstruction for nonuniform $X$).
- `2026-12-02-gemini-4-neon-korner-marton-and-bsc-suboptimality.md`,
  `2026-12-02-codex-open-network.md` (channel definition, boundary cases).
- J. Körner and K. Marton, "How to encode the modulo-two sum of binary sources," IEEE Trans.
  Inf. Theory 25(2), 1979.
- R. Zamir, S. Shamai, and U. Erez, "Nested linear/lattice codes for structured multiterminal
  binning," IEEE Trans. Inf. Theory 48(6), 2002.
- R. Ahlswede and T. S. Han, "On source coding with side information via a multiple-access
  channel and related problems in multi-user information theory," IEEE Trans. Inf. Theory
  29(3), 1983.
