---
problem: half-duplex-gaussian-relay
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I get a strict finite-SNR improvement to the Gaussian moment bound that credits the full switch entropy. When both relay links dominate, I obtain the limiting capacity gain from switching and, on a range of scalings, the sharp leading loss from that bound. Exact finite-SNR capacity remains open.

## Approach

I tried to match the two cuts with partial decode-forward (PDF). Even the destination cut has a conflict between Gaussian conditional outputs and perfect mode recovery. A normalized maximum of two Gaussian densities quantifies the conflict. Removing a small central interval from the relay's transmit distribution attains the resulting penalty to first order.

## Claims

Use nats per real use, $c(z)=\frac12\log(1+z)$, binary entropy $H$, and $(a,d,r)=(S_{12},S_{13},S_{23})$. Write $C_1=C_{\rm rand}$ and $C_0=C_{\rm det}$. For listen fraction $s$, transmit fraction $t=1-s$, source energy fraction $u$ in listen slots, set $x=u/s$, $y=(1-u)/t$. For $0\le\rho\le1$ put
$$
V=1+dx,\quad W_\rho=1+dy+r/t+2\rho\sqrt{dy r/t},
$$
$$
F_\rho=s c((a+d)x)+t c(dy(1-\rho^2)),\qquad
G_{m,\rho}=\tfrac s2\log V+\tfrac t2\log W_\rho+m H(s).
$$
Let $U_m=\max_{s,u,\rho\in[0,1]}\min(F_\rho,G_{m,\rho})$. Terms multiplied by a vanishing phase fraction are zero. Write $\phi_v$ for the centered Gaussian density of variance $v$.

1. **[proved]** For $a,r>0$, $d\ge0$,
   $$
   C_1\le\max_{s,u,\rho}\min\{F_\rho,G_{1,\rho}+\log(1-J_\rho)\}<U_1,\qquad
   J_\rho=\int\min\{s\phi_V,t\phi_{W_\rho}\}.
   $$
   Also $C_0\le U_0$. The strict comparison is with the entropy-relaxed moment bound. The unrestricted cut-set functional already accounts for mode ambiguity.
2. **[proved]** Take $r=(1+d)R$, $a=(1+d)R^k$ for fixed $k>0$, $R\to\infty$, allowing $d\ge0$ to vary with $d/(1+d)\to b\in[0,1]$. Put $p=1/(1+k)$, $q=1-p$. Then
   $$
   C_1-C_0\longrightarrow q H(p).
   $$
   In particular equal relay SNRs give half a bit in the limit. For $k\ge1/2$ the sharper statement is
   $$
   U_m-C_m=m q^2\sqrt{\tfrac{2q}{\pi}(1-b+b u_*/p)}\,
   \sqrt{\tfrac{\log R}{R}}+o\left(\sqrt{\tfrac{\log R}{R}}\right),
   $$
   where $u_*$ is the unique maximizer on $[0,1]$ of
   $$
   p\left[p\log(u/p)+q\log(1-b+b(1-u)/q)\right]
   +q p\log(1-b+b u/p).
   $$

## Details

**Claim 1.** Apply the memoryless relay cut-set bound with relay input (mode, symbol), pooling times by concavity. For fixed schedules condition on the known time and pool within phases. Normalize input powers to one and absorb gain signs. In transmit slots take $\rho$ as the absolute uncentered correlation normalized by the two rms inputs (zero for zero rms). Linear prediction of the source from the relay gives residual second moment at most $y(1-\rho^2)$, and the destination second moment is at most $W_\rho$. Unused source energy can be added to the phase budgets. The independent listening observations have combined SNR $(a+d)x$. Gaussian entropy bounds now give $F_\rho$ and $G_{m,\rho}$, dropping the time conditioning for random switching.

For the pooled destination output use the test density
$$
Q=\max\{s\phi_V,t\phi_{W_\rho}\}/(1-J_\rho).
$$
Bound $h(Y)$ by $-\mathbb E\log Q(Y)$, retaining just the corresponding mode's term inside the maximum for each conditional expectation. Subtracting noise entropy gives the claimed correction. All objectives extend continuously to the compact cube since $J_\rho\le\min(s,t)$ and the log terms grow at most logarithmically at the phase endpoints.

Indeed $U_1>c(d)$ by $s=t=1/2,x=y=1,\rho=0$, while endpoints give at most $c(d)$. At any interior-phase maximizer the destination constraint must bind. Otherwise mix in a small fraction of all-listen uses at unit source power, keeping $y,\rho$ fixed and pooling listen power. By concavity $F_\rho$ increases strictly toward $c(a+d)$ (the original $F_\rho<c(a+d)$ by Jensen and $a>0$), and $G_{1,\rho}$ stays slack by continuity. Thus $J_\rho>0$ at every optimizer and compactness gives strictness.

**Claim 2, local bounds.** Set $L=\frac12\log R$, $D=c(d)$, $b_R=d/(1+d)$, $v(z)=1-b_R+b_R z$, $e_R=\sqrt{\log R/R}$. Use $F=F_0$ and $G_m=G_{m,0}$ (subscript zero here means zero correlation). Exactly,
$$
F=D+skL+f,\quad f=\tfrac s2\log(x+R^{-k}v(x))+\tfrac t2\log v(y),
$$
$$
G_m=D+tL+g_m,\quad
g_m=\tfrac s2\log v(x)+\tfrac t2\log(1/t+v(y)/R)+mH(s).
$$
Uniformly $F_\rho\le F$ and $0\le G_{m,\rho}-G_m=O(R^{-1/2})$ since $ty\le1$. Work first where $s,t,x,v(y)$ are bounded below by positive constants. Here
$$
J_\rho=K(s,u)e_R+o(e_R),\qquad K(s,u)=t\sqrt{2t v(x)/\pi},
$$
uniformly in $\rho$. Indeed the densities cross at absolute value
$$
z_0=\sqrt{\frac{\log(W_\rho/V)+2\log(s/t)}{1/V-1/W_\rho}}
=\sqrt{V(\log R+O(1))}.
$$
Inside, the broad Gaussian contributes $2t z_0/\sqrt{2\pi W_\rho}$ to leading order since $W_\rho/(1+d)\sim R/t$. Outside, the narrow tail is $O(1/\sqrt{R\log R})$ by the Gaussian tail bound. Thus Claim 1 allows destination rate at most $G_m-mK e_R+o(e_R)$ for either model at those parameters.

For a matching lower bound use independent centered Gaussian source symbols of phase powers $x,y$ and independent relay symbols conditional on mode. PDF takes the auxiliary equal to the source in listen slots and constant otherwise. Its first constraint is $s c(ax)+t c(dy)=F-O(R^{-k})$ since $d/a\le R^{-k}$. The second is $h(Y)-h(Z)$ for random switching, averaged conditional output entropy minus noise entropy for fixed switching.

In the standard PDF construction cited below, the previous common index selects an independent relay codeword including its mode sequence, known to the source. Given that index, a fresh common index selects the listen-slot source symbols and a private index selects the transmit-slot source symbols. The relay decodes the fresh common index below $s c(ax)$. Decoding backwards with that index known, the destination tests the previous common and private pair. Wrong private indices alone impose $t c(dy)$ on private rate. For a wrong previous common index the entire candidate is independent of the output, giving the second constraint on sum rate by random coding. Zero private rate needs no private test. For a fixed schedule one may group rational phase proportions into a supersymbol and pass to the limit. Power slack can be taken arbitrarily small at each fixed SNR.

For deterministic switching a Gaussian relay gives $G_0$. For random switching set $B=\sqrt{r/t}$ and transmit in received units $B N'/\sqrt{M}$, where $N'$ is standard normal conditioned on
$$
|N|>h,\qquad h=\sqrt V\,[\sqrt{\log R}+(\log R)^{1/4}]/B,\qquad M=\mathbb E[(N')^2].
$$
Write $w=\Pr(|N|\le h)$. Then $M=1+O(w)$ and $tw\sim K e_R$. The divergence of $N'/\sqrt M$ from standard normal by direct integration is
$$
-\log(1-w)+\tfrac12(\log M-M+1)\le w+O(w^2).
$$
Adding independent Gaussian source and noise cannot increase this divergence, so the weighted transmit entropy deficit is at most $K e_R+o(e_R)$.

The mode ambiguity costs $o(e_R)$ more. Decide listen for $|Y|\le T$ with
$T=\sqrt V[\sqrt{\log R}+\tfrac14(\log R)^{1/4}]$.
Now listen errors are $o(R^{-1/2}/\log R)$. The transmitted relay component has density bounded by $O(1/B)$ and absolute value at least $T+\tfrac12\sqrt V(\log R)^{1/4}$ for large $R$. The additive Gaussian has standard deviation $\sigma=\sqrt{1+dy}=O(\sqrt V)$. Integrating the crossing probability bounds transmit errors by
$$
O(\sigma/B)\int_{\sqrt V(\log R)^{1/4}/(2\sigma)}^\infty \Pr(N>z)\,dz
=o(R^{-1/2}/\log R).
$$
Binary Fano gives the assertion. This proves achievability of the minimum of $F-O(R^{-k})$ and $G_m-mK e_R-o(e_R)$ locally.

**Optimization.** The corrections $f,g_m$ are bounded above globally by $x\le1/s,y\le1/t$ and bounded binary entropy. Taking $s=p,u=p$ gives $D+qL+O(1)$ even for the lower bound. Hence every competitive choice (within a fixed constant of this rate or higher) has $s=p+O(1/L)$ by both cuts. Then $f$ must be bounded below, forcing $x,v(y)$ bounded away from zero. This justifies the local uniform estimates, also for $b=1$. The same localization applies to maximizing the minimum of $F$ and $G_m-mK e_R$ since $t\sqrt{v(x)}$ is locally bounded near $p$.

For clarity let $A_m(z)=\max_{s,u}\min(F,G_m-zK)$ for $z=0,e_R$, restricting $s$ to $[p/2,1-q/2]$ without loss for large $R$. Then $U_m=A_m(0)+O(R^{-1/2})$, and
$$
C_m=A_m(m e_R)+o(e_R)+O(R^{-k}).
$$
In the localized region $f,g_m,K$ have bounded $s$ derivatives at fixed $u$. Thus the maximizing $s$ at any competitive $u$ is the crossing of the two branches, with slopes $kL+O(1)$ and $-L+O(1)$, respectively. Indeed the bounds persist in a fixed neighborhood of $p$, and the crossing lies within $O(1/L)$ of $p$ by the opposite slopes.

At the crossing take weights $p,q$ to cancel the linear dependence on $s$. The value is
$$
D+qL+p f(p,u)+q g_m(p,u)+o(1).
$$
The limiting correction is half the displayed objective in Claim 2 plus $-q^2\log(q)/2+qmH(p)$. It is strictly concave from $\log u$, with $\log 0=-\infty$. Every optimizing $u$ therefore tends to $u_*$ by subsequences and comparison with the crossing at $u_*$ (allowed also when $u_*=1$ and $b<1$). This gives the switching limit.

Finally at fixed competitive $u$, changing $z$ from zero to $e_R$ moves the crossing by
$-e_R K(p,u)/((1+k)L)+o(e_R/L)$
by the mean value theorem. The first branch thus loses $q e_R K(p,u)+o(e_R)$. Evaluating at the two optimizing energy splits sandwiches the optimized loss between quantities with the same leading coefficient. Since $R^{-k}=o(e_R)$ for $k\ge1/2$, this proves the sharper formula.

## Verification

First attempt, no prior filenames in this directory. The problem is open with `lean_status: pending`. There is no frozen statement to check, so this uses the written real channel with whole-block powers only. No formal verification or numerical computation. I rechecked the entropy cost after variance normalization, the two distinct factors of $q$ (transmit probability and rebalancing), and the boundary $d=0$, where $u_*=1$. At $a=0$ or $r=0$ direct transmission is optimal by independence or silence, so a universal strict switching advantage would fail.

## Dead ends

Replacing $a+d$ by $a$ in the listening cut loses information for every positive $d,x$. Also, Gaussian transmit symbols leave mass near zero. Even the interval $|Y|\le\sqrt V\sqrt{\log R}/2$ has transmit probability of order $e_R$ locally, with posterior transmit probability $O(R^{-3/8})$ for Gaussian phase outputs. Thus conditional mode entropy alone costs at least order $e_R\log R$ there. The central exclusion fixes this asymptotically. The finite-SNR envelope cannot be attained by disjoint outputs under Gaussian noise, and the proof gives no exact positive-direct-link point.

## References

- Cardone, Tuninetti, Knopp and Salim, [ISIT paper](https://www.eurecom.fr/publication/4013/download/cm-publi-4013.pdf), (3)–(7), Theorems 1–3 and numerical discussion, plus [journal abstract](https://experts.umn.edu/en/publications/on-the-gaussian-half-duplex-relay-channel/). I use their cut/PDF construction with real scalar normalization. The comparison here adds a strict correction to their entropy relaxation and resolves a capacity difference beyond generalized degrees of freedom and constant gaps.
- Zlatanov, Jamali and Schober, [Theorem 1 and AWGN discussion](https://arxiv.org/abs/1510.03191), two hops without direct link. Zhang, Li and Guo, [Theorem 1](https://arxiv.org/pdf/1209.4687), discreteness for duty-constrained AWGN. The shaped continuous input here is only asymptotically sufficient.
- Checked [Jain, Cardone and Mohajer](https://par.nsf.gov/servlets/purl/10355735) abstract on deterministic approximations and [Kosut, Effros and Langberg](https://arxiv.org/abs/2401.15495) abstract on low-power linear relaying. Web searches included “Gaussian half-duplex relay random switch capacity improved gap 2025 2026”, “random switch high SNR half duplex Gaussian relay offset”, and “AWGN duty cycle capacity high SNR asymptotic expansion”. The [2025 hybrid-duplex result](https://ieeexplore.ieee.org/abstract/document/11113337/) surfaced only as a search excerpt and allows full duplex. I found no matching expansion in the material checked. No priority claim.
- Repository searches for half-duplex and duty cycle included `attempts/gaussian-relay-channel-capacity/2026-12-03-codex-attack-gaussian-relay.md` and `2026-12-05-sol-lit-audit.md` (low-energy regime). `attempts/gaussian-primitive-relay-finite-snr/2026-12-12-codex-new-r1-e.md` uses an orthogonal index link.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
