---
problem: gaussian-line-relay-network
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Pooling the relays rules out cut-set equality for a range including all positive equal-gain two-relay points. For the related symmetric scaling question I obtain a bounded gap at fixed positive overheard SNR and an $O(\log\log K)$ gap uniformly over both SNRs. Exact two-relay capacity remains open.

## Approach

First reduce the converse to a scalar Gaussian relay channel. For achievability the difficulty is that a transmission meant for the destination also contaminates later relays. I use periodic functions to remove that interference exactly, or schedule the forwarding groups in decreasing node order when power is scarce.

## Claims

Write $F(x)=\tfrac12\log_2(1+x)$, $a=P h^2$, $s=P b^2$ for common power $P$, hop gain $h$ and overheard gain $b$. Let $B$ be the optimized cut-set bound and $G=B-C_K$ in bits per use.

1. **[proved]** For $K\ge2$ and $0<s\le a+a^2$, $B=F(a+Ks)$ and $G>0$.
2. **[proved]** For $s>0$, $G\le16+\tfrac12\log_2^+(1/s)$, where $\log^+ x=\max(0,\log x)$.
3. **[proved]** Uniformly for $a,s\ge0$,
   $$
   G\le\max\{16,\ 1+\tfrac12\log_2(1+16\lceil\log_2(1+K)\rceil)\}.
   $$

## Details

**Claim 1.** Always $B\le F(a+Ks)$ by the source cut. Use independent full-power Gaussian inputs. In the cut determinant $\det(I+HH^\top)$, with gains scaled by $\sqrt P$, count the direct edge and for each relay either its incoming source edge if on the destination side or its outgoing destination edge otherwise. Only the first and last hops can occur among these $K+1$ edges. If neither occurs add a crossing hop, which exists along the chain. With at most one counted hop originally, the constant and squared entries alone give $1+a+Ks$ or more. With both, add the squared minor on rows $1,K+1$ and columns $0,K$, giving at least $1+2a+(K-1)s+a^2$. This uses the expansion in squared minors and proves equality in the stated range.

Pool all relays. Subtracting their own transmissions leaves independent noisy source observations. Projection onto the gain direction gives a scalar relay observation, with the remaining independent noise simulated locally. Conversely the pooled relay can reconstruct the original observations recursively and send the weighted sum of the relay signals at the destination. By the triangle inequality in block mean square, the resulting single-relay SNRs in El Gamal–Gohari–Nair (EGN) notation are
$$
S_{12}=a+(K-1)s,\quad S_{13}=s,\quad S_{23}=(\sqrt a+(K-1)\sqrt s)^2
$$
after normalizing both inputs to unit power. To remove the private noise seed for error $\epsilon>0$, restrict to seeds of conditional error at most $\sqrt\epsilon$ and take one with relay power at most $1/(1-\sqrt\epsilon)$ by averaging. Padding with zeros restores power at vanishing rate cost. The source power is seed independent. EGN Theorem 2 now gives strict inequality below the scalar cut-set, which is $F(a+Ks)$ by (18) since $S_{23}\ge S_{12}$.

**Common setup for Claims 2 and 3.** We can achieve $F(a)$ by pipelined decoding. Node $j$ sends message $t-j$ in block $t$ with known boundary dummies and independent Gaussian books for every node and block. Receiver $k$ decodes message $u$ at the end of block $u+k-1$ using blocks $u+j$, $0\le j<k$. Subtract older messages from nodes beyond $j$ in that block and treat newer ones from nodes below $j$ as noise. With genie-correct prior decisions the ensemble gives independent parallel Gaussian channels for the target word, since books are fresh even for repeated interfering indices. Wrong target words are independent of those observations. Ordinary random coding gives the telescoping sum
$$
\sum_{j<k}F\left(\frac{P g_{kj}^2}{1+\sum_{i<j}P g_{ki}^2}\right)
=F(a+(k-1)s)
$$
or better with silent dummies. Use slightly reduced power and replace over-budget words by zeros, counting any replacement on the ideal finite frame as error (vanishing by concentration). Union bound over first errors, fix books and then grow the frame. Thus it suffices to approach $F(Ks)$ since $F(a+Ks)\le\max(F(a),F(Ks))+1/2$.

For the two forwarding schemes keep only even relays strictly below $K$, numbering $N=\lfloor(K-1)/2\rfloor$ in total. All surviving links have gain $b$. For $K\ge3$, $N\ge K/4$. Absorb $b$ into each transmission, giving unit gains and power $s$. For $K=2$ direct transmission alone achieves $F(s)$, sufficient for both gap estimates.

In both schemes use independent source symbols in a finite frame with one final source-silent slot, resetting relays between frames. Code across independent repetitions by the memoryless channel theorem. For data symbols $X_t$ the reverse chain rule gives a sum of lower bounds $I(X_t;Y_{t+1}\mid X_{t+1})$, where $Y$ denotes destination observations. Indeed one conditions on all future inputs and retains just the indicated output, subtracting the next input. We can also retain $Y_t$ for each term. This is an information inequality, requiring no future knowledge at relays.

**Claim 2.** Put $d=2\pi$, $q=\max(1,\lfloor\sqrt s/d\rfloor)$, $D=dq$, $w=\min(1,\sqrt s)$ and $m=\lfloor N\min(1,s/D^2)\rfloor$. Send
$$
X_t=dJ_t+V_t,\qquad J_t\sim\mathrm{Unif}\{0,\ldots,q-1\},\quad V_t\sim\mathrm{Unif}[0,w]
$$
independently. This is peak feasible since either $q=1$ or $X_t<D\le\sqrt s$. For $m\ge1$, rotate a set of $m$ active forwarders cyclically over a multiple of $N$ data slots. Each sends in slot $t+1$ either $+D$ or $-D$ according as the sine of its slot-$t$ observation exceeds its threshold or not. In each slot assign the $m$ midpoints of equal subintervals of $[-1,1]$ bijectively to the active relays. Other transmissions are zero. Average power is at most $mD^2/N\le s$.

All earlier relay contributions are multiples of $D$, so the sines are exactly $\sin(V_t+Z_{j,t})$. Conditional on $V_t=v$ the signs are independent. The average threshold response to any common argument $z\in[-1,1]$ differs from $z$ by at most $1/m$. Integrating over the common marginal noise gives conditional mean within $1/m$ of $e^{-1/2}\sin v$ for
$$
T=(Y_{t+1}-X_{t+1})/(mD).
$$
Its conditional variance is at most $1/m+1/(mD)^2$. Project onto the mean curve $e^{-1/2}\sin[0,w]$ and invert. Since $\cos 1>1/2$, the resulting mean squared error for $V_t$ is at most $12e/m$.

Meanwhile rounding $Y_t/d$ modulo $q$ yields $J_t+E$ modulo $q$, where $E=\mathrm{round}((V_t+Z_{D,t})/d)$ with destination noise $Z_{D,t}$. Thus the residual entropy of $J_t$ is at most $H(E)$ bits. Indeed $\mathbb E E^2\le1/2+4/d^2$, and adding independent uniform noise on $[-1/2,1/2]$ converts this entropy to differential entropy with variance increased by $1/12$, giving $H(E)<2$ by Gaussian maximum entropy. By independence of $J_t,V_t$, the joint mutual information dominates the sum of their individual informations with the two statistics. Gaussian maximum entropy for the fine estimation error gives, on letting frame length grow,
$$
C_K\ge \log_2(qw\sqrt m)-2-\tfrac12\log_2(24\pi e^2).
$$
With $r=\min(1,s)$ we have $qw\ge\sqrt s/(2d)$ and $m\ge Kr/(8d^2)$ when $m\ge1$. For $Ks\ge1$, substitute these and $F(Ks)\le\tfrac12+\tfrac12\log_2(Ks)$ to get Claim 2 since $3+\tfrac12\log_2(32d^4\cdot24\pi e^2)<16$ (use $d<7$, $\pi<7/2$, $e<3$). If $m=0$ then $s<d^2$ and $Ks<4d^2$. This and $Ks<1$ are covered by the hop rate alone.

**Claim 3.** Only $0<s<1$ needs work since $s=0$ is tandem. Set $L=\lceil\log_2(1+Ns)\rceil$. If $Ns<4L$, then $Ks<16L$ and the hop rate suffices. Otherwise split off $L$ consecutive groups of $m=\lfloor N/L\rfloor$ relays each, numbered in **decreasing** spatial order. In an $L+1$ slot frame group $t$ listens in slot $t$ and forwards that observation divided by $\sqrt m$ in slot $t+1$, remaining silent otherwise. The simultaneous transmitters are farther downstream, so every used observation is clean. Each relay needs at most $(1+s)/m\le s$ even in its active slot since $ms\ge Ns/(2L)\ge2$.

With Gaussian data of variance approaching $s$, subtracting $X_{t+1}$ leaves $\sqrt m X_t$ plus independent noise of variance two. With strict slack and finitely many slot positions, concentration lets us select a good book whose average power at each position is below $s$, hence meeting the relay budgets too. Hence
$$
C_K\ge\frac{L}{L+1}F(ms/2).
$$
Since $2K/m\le16L$ and $F(ms/2)\le L/2$, the loss from $F(Ks)$ is at most $\tfrac12\log_2(16L)+1/2$. This proves the uniform estimate.

## Verification

First attempt. The directory was absent, status open and `lean_status: pending`. No paired Lean statement exists, so verification is against the written model only. I checked non-prefix cuts, negative common gains, the silent final slot, duty cycling, and the small cases $K=2,3,4$. No numerical evidence or formal verification is used.

## Dead ends

For $K=2$ the cut with source side $\{0,2\}$ gives determinant $1+s+2a+a^2$ under independent inputs, below the source determinant when $s>a+a^2$. The pooled converse discards this cut and also allows coherent cooperation without conveying observations. Even at $a=s=1$ it gives no matching code. Ordinary simultaneous analog forwarding recirculates earlier relay noise. The periodic scheme avoids this but loses a fraction of active relays as $s\to0$, while reverse scheduling spends a group per data slot. Whether a uniform constant suffices, and exact capacity even at the equal-gain point, remain unresolved here.

## References

- No prior attempt filenames for this problem. Related checks included `attempts/gaussian-relay-channel-capacity/2026-12-12-codex-serial-r1.md` (one relay, total energy) and `attempts/diamond-relay-network-capacity/2026-12-12-codex-new-r1-g.md` (input pipes).
- El Gamal, Gohari and Nair, [strengthened cutset converse](https://arxiv.org/pdf/2101.11139), §2.1, (17)–(18) and Theorem 2. Claim 1 applies that strict scalar result.
- Kolte, Özgür and El Gamal, [capacity approximations](https://arxiv.org/pdf/1407.3841), Introduction, Fig. 1 and Theorems 1–2. Their introductory line is tandem. The bounds here improve on a generic linear guarantee for the two-gain forward topology.
- Niesen and Diggavi, [Gaussian diamond](https://arxiv.org/pdf/1008.3813), introduction and Fig. 1, and Gündüz, Yanxiao Liu and Yi Liu, [primitive diamond converse](https://arxiv.org/pdf/2610.12034), October 2026, abstract and §I. Neither model has these forward inter-relay links.
- Web searches included 2025–2026 Gaussian multirelay line capacity and cut-set gaps, symmetric full-duplex scaling with inter-relay interference, and modulo forwarding in dense Gaussian relay networks. I found no matching scaling argument in these checks. No priority claim.
