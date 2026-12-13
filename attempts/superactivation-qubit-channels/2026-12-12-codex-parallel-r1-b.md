---
problem: superactivation-qubit-channels
date: 2026-12-12
attempter: codex-parallel-r1-b
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Every non-antidegradable qubit channel has positive joint coherent information with logarithmically many uses of half amplitude damping, measured in the inverse noise margin to antidegradability. The original existence question is equivalent to finding a nonextendible two-qubit state with zero one-way distillable entanglement. I do not decide that question.

## Approach

I tried to exclude superactivation by comparing each zero-capacity channel with its complement in the presence of arbitrary side information. The December 11 measured comparison and the December 12 depolarizing attempt together obstruct this strategy. I quantify their combination and replace two large erasures by a path of small erasures. Coherently copying a Pauli key along each edge cancels all but two delivery patterns.

## Claims

1. **[proved]** Let a pure state on $RXFG$ have $R$ a qubit, $X$ the input of any finite channel $N$ with output $B$ and environment $E$, and $\dim F,\dim G\le 2^l$ for an integer $l\ge1$. Put $\Delta=I(R;BF)-I(R;EF)$ after the channel. There is an input maximally mixed on a two-dimensional subspace of the input of $N\otimes A^{\otimes 64l}$ with coherent information $2^{-2l}\Delta$, where $A$ is qubit amplitude damping with damping probability $1/2$. In particular every $Q_{\rm ss}(N)>0$ has such a positive witness for some $l$.
2. **[proved]** For a non-antidegradable qubit-to-qubit $N$, let $t$ be the least fraction of completely depolarizing noise that makes it antidegradable. Set
   $$
   m=\lceil 1/(4t)\rceil,\qquad l=\lceil\log_2(16(m+1))\rceil .
   $$
   One $N$ and $64l$ copies of $A$ suffice for strictly positive coherent information on a rank-two input. Thus $Q(N\otimes A)>0$ exactly outside antidegradability.
3. **[proved]** The frozen existential statement is equivalent to each of the following existence questions.
   - Is there a non-antidegradable Pauli channel with strictly positive rational error weights (including the identity weight) and $Q=0$?
   - Is there a two-qubit state without a symmetric extension on Bob and with $D_{\to}=0$ from Alice to Bob?

   In fact $D_{\to}(\rho\otimes J_A)>0$ exactly when $\rho$ has no such extension, for the fixed normalized Choi state $J_A$ of $A$.

## Details

**1. Pairing the cuts.** Pad $F,G$ to $l$ qubits each and order them on a path $F_1,G_1,\ldots,F_l,G_l$. In path order apply to $R$ the isometry
$$
|\psi\rangle\longmapsto \tfrac12\sum_{a=0}^3 P_a|\psi\rangle\,|a\rangle_u|a\rangle_v
$$
for each edge $uv$, using fresh endpoint registers and the four Paulis. This specifies a purification of the input, with $R$ retained as reference. Each vertex now has dimension at most $2\cdot4^2=32$. Send each vertex independently through a half-erasure. This takes 32 copies of $A$ per vertex by encoding each basis vector as a distinct single excitation $e_j$, whose dilation is $(e_j\otimes\mathbf0+\mathbf0\otimes e_j)/\sqrt2$ with vacuum $\mathbf0$.

Tracing all keys leaves $R$ maximally mixed by the Pauli twirl, proving the input spectrum assertion. Write $S$ for all registers at the delivered vertices. Orthogonal flags on both sides give the uniform average over cuts of $h(S)=-H(R|BS)$, using $H$ for conditional entropy. Purity gives
$$
h(S)+h(S^c)=I(R;BS)-I(R;ES).
$$
If every edge crosses, take $S$ to be the $F$ vertices. Tracing the other endpoints makes every retained key classical. Conditional on those independent keys the only change is a unitary on $R$, so the pair sum is $\Delta$.

Otherwise orient the pair so the **first** noncrossing edge lies in $S^c$. Tracing both its keys completely depolarizes $R$, decoupling it from $BE$, the data in $S$ and all earlier retained keys. All later isometries act only on this fresh maximally mixed qubit and append new keys. Thus the final reduced state factors between $(R,\text{later retained keys})$ and $(BE,\text{data in }S,\text{earlier retained keys})$. In particular $I(R;B|S)=I(R;E|S)=0$. This proves cancellation even if a later edge lies wholly in $S$. Exactly one complementary pair crosses every edge, proving the formula.

Smith–Smolin–Winter, Lemma 1 and Theorem 2, give a positive $\Delta$ for some finite $R,F$ when $Q_{\rm ss}>0$. Embed $R$ into qubits. The chain rule splits $\Delta$ into the sum of gaps for individual qubits with preceding qubits appended to $F$. Keep a positive term, putting the remaining qubits in the purifier $G$.

**2. Preserving the margin.** Use the filtered Pauli construction of §§1–2 of `2026-12-11-codex-scheduled.md`. Here is a correction to the proof of its (2). In its notation the numerator $\operatorname{Tr}_A[(\operatorname{adj}M\otimes I)H]$ agrees with $K_0(H)$ **up to a scalar matrix**. At $X=I/4$ these matrices are $I$ and $I/2$. Indeed, in any basis on Bob with blocks $H_{ij}$ on Alice, $M=H_{00}+H_{11}$. The difference of the numerator's diagonal entries is $2(\det H_{00}-\det H_{11})$ by expanding $\operatorname{adj}M$. This equals the diagonal difference for $K_0(H)$ in every basis. The cited expansion of $K_0(H)$ and complementary principal minors therefore still give a scalar numerator, and the trace fixes (2).

Let $U$ denote complete depolarization. Chen et al.'s criterion gives $0<t<1$ by closedness and strict extendibility at $I/4$. The instrument (3) of that attempt maps $N$ to a Pauli channel $P$, fixes $U$ by trace preservation, and takes $(1-t)N+tU$ to a boundary channel $P_*$. Indeed the supporting observable used there has zero expectation at the crossing and stays fixed by the final twirl after its change of basis. Thus the image is extendible with zero supporting expectation, and is full rank since $t>0$. The instrument gives $Q^{(1)}(P\otimes L)\le Q^{(1)}(N\otimes L)$ for any helper $L$, also with the same rank cap. Keeping the receiver branch flag gives the average over single-Kraus filtered inputs, each of rank no larger than the original. Discarding the flag cannot increase coherent information.

Use the boundary test in §3 of the same attempt, equations (4)–(5). It gives a faithful Bell mixture $\omega$ on a reference qubit and the input, and a traceless Bell-diagonal direction $D$ with equal strictly positive midpoint forms $q$ at $P_*$ and its complement. For either amplified channel $M$ at $P$ put $W=M\omega$, $Y=MD$ and
$$
f_s(M)=\langle Y,[(1-s)L_W+sR_W]^{-1}Y\rangle_{\rm HS}
$$
with left and right multiplication on the occupied support. Write $F(s)$ for receiver minus environment. At the receiver the outputs commute, so the form is independent of $s$. Adding fraction $t$ of uniform noise shrinks the classical Pearson form by a factor at most $1-t$ (the direction scales by $1-t$ and each denominator is at least $1-t$ times its old value). The original environment midpoint is at most $q$ by measured data processing, since the composite environment contains the original. Pairing transposed entries in an eigenbasis increases each midpoint term by at most $1/[4s(1-s)]$, since $|a-b|\le a+b$ for eigenvalues $a,b$. Hence
$$
F(s)\ge q\left(\frac1{1-t}-\frac1{4s(1-s)}\right),\quad 0<s<1.
$$

Take $p(s)=[4s(1-s)]^m$. The beta integral gives $\int p^2/[4s(1-s)]\,ds=(1+1/(4m))\int p^2\,ds$ on $[0,1]$. Thus $\int p^2F>0$ since $1/(4m)\le t<t/(1-t)$.
Apply equation (1) and the finite-difference construction of `../quantum-capacity-depolarizing/2026-12-12-codex-serial-r1.md`, Claim 1. Explicitly, $2m$ functions $(1-s)/[a_k(1-s)+s]$ with $a_k=1+(k-1)h$ suffice in linear combination to approximate $p$ uniformly as $h\downarrow0$ by taking successive differences in $a$ at 1. The actual forms are continuous even at the endpoints on the occupied supports. Fix a combination $g$ with $\int g^2F>0$. The cited block perturbation gives entropy curvature difference with leading term $2\epsilon^2\int g^2F$ before positive normalization, hence a strict binary Holevo advantage for small $\epsilon$ and then sufficiently close letters. The untouched system $F$ now has dimension $r=2(2m+2)$ including the original qubit. Purify the labeled ensemble with label $R$ and purifier $G$ of dimension at most $4r$. This gives Claim 1's $\Delta>0$ at $P$. Transfer to $N$ by the instrument. Pure inputs have zero coherent information, so the successful branch has rank two.

Pad the unused $N$ slots with pure inputs. The positive block value divided by $64l$ lower bounds the frozen regularized capacity. Conversely $A$ equals its complement, and tensoring antidegrading maps proves the zero direction by data processing at every length.

**3. Existence and distillation.** A superactivating pair needs a non-antidegradable zero-capacity member. Its filtered Pauli channel remains non-antidegradable and has zero capacity by replacing one use at a time. All three Bloch multipliers are nonzero, since a zero multiplier would give paired weight sums $1/2$, hence each weight at most $1/2$ and an extendible Choi state by Chen et al. Postcompose with Pauli noise near the identity having all weights positive. This preserves non-antidegradability for small noise and cannot raise capacity. The resulting multipliers range over an open set because composition scales each noise multiplier by a nonzero constant. The affine weight coordinates therefore admit an all-positive rational choice. Claim 2 supplies the converse with partner $A$.

For any channel $M$, $D_{\to}(J_M)>0$ iff $Q(M)>0$. By Devetak–Winter, Theorem 13, positive distillation is equivalent to some finite tensor power admitting a single Alice filter branch of positive coherent information (complete a successful filter with rank-one failure branches of zero value). Acting on Alice's half of a maximally entangled vector before $M^{\otimes n}$, these filters realize exactly all input purifications up to rescaling and reference isometry, by vectorization. This gives the equivalence directly. Any two-qubit state with faithful Alice marginal can be normalized to Choi form by an invertible Alice filter. Such filtering preserves extendibility and positivity of one-way distillation in both directions by composition. A singular Alice marginal gives a product state. Now use Claim 2 and $J_{N\otimes A}=J_N\otimes J_A$ up to local reordering. This proves the fixed-state test and both implications for the two-qubit question following Nowakowski's Conjecture V.1.

## Verification

I rechecked the filter scalar, the erasure pairing with later unsplit keys, the beta ratio and the rank bound. The December 11 symbolic check passes but tests $K_0(H)$, so it misses the scalar discrepancy. The construction covers singular original channels by restriction to occupied supports. It bounds helper count only. The perturbations may be arbitrarily small. These are unreviewed paper arguments. The Lean statement requires equality of the tensor action on all matrices and two individual zero suprema. Product Kraus operators realize that action, and complementary entropy is independent of dilation by purification.

## Dead ends

Complete comparison cannot certify the required non-antidegradable zero-capacity member by Claim 2. The paired cancellation needs equal probabilities of complementary cuts. Replacing the helper by ordinary uses of $N$ gives no such identity. I have neither a nonextendible state with $D_{\to}=0$ nor a proof that every such state distills.

## References

I searched for qubit superactivation and antidegradability, complete less-noisy versus measured order, symmetric side-channel simulation by erasures and secret sharing, and one-way distillation of nonextendible two-qubit states. I found no logarithmic helper bound in the following checks. No priority claim.

- Chen et al., https://arxiv.org/pdf/1310.3530, Theorem 1. Nowakowski, https://arxiv.org/pdf/1504.00388, §V. Devetak–Winter, https://arxiv.org/pdf/quant-ph/0306078, Theorems 10 and 13.
- Smith–Smolin–Winter, https://arxiv.org/pdf/quant-ph/0607039, Lemma 1 and Theorem 2. Smith–Yard, https://arxiv.org/pdf/0807.4935, (S1)–(S4). Hirche, https://arxiv.org/html/2610.03706v1, §§3.2 and 4.2, especially (4.9). The path uses fixed-size erasures instead of sending the reference and purifier whole.
- Abstracts of Brandão–Oppenheim, https://arxiv.org/abs/1005.1975, and El Ayachi–Rezki, https://arxiv.org/abs/2612.15078. The latter treats private capacity with a correlated two-qubit Pauli factor.
- All previous attempts here, in order
  - `2026-11-28-claude-opus-5-5-zero-capacity-mechanisms-survey.md`, `2026-12-02-codex-open-quantum.md`, `2026-12-03-codex-attack-qubit-superactivation.md`, `2026-12-04-codex-scheduled.md`
  - `2026-12-05-claude-opus-5-5-depolarizing-ad-dichotomy.md`, `2026-12-08-claude-opus-5-5-private-implies-activation.md` (single excitations), `2026-12-11-codex-scheduled.md` (filter and midpoint), `2026-12-12-claude-opus-5-5-ssw-universal-partner.md` (reference twirl).
- `../quantum-capacity-depolarizing/2026-12-12-codex-serial-r1.md` already notes qualitative activation for all non-antidegradable qubit channels. Its depolarizing helper bound grows as the inverse square root of the margin. `../quantum-capacity-two-pauli/2026-12-12-codex-parallel-r1-c.md` gives a constant symmetric helper for rank-three Pauli channels.
