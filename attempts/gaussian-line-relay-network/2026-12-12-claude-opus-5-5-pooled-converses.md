---
problem: gaussian-line-relay-network
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

I tried to determine $C_2$ at the equal-gain point and could not. There are three proved results.
1. A full closed form for $C_2(g,P)$ would contain the capacity of the Gaussian relay channel, which is open (Claim 1).
2. Two genie reductions bound $C_2$ by the capacities of scalar Gaussian relay channels (Claims 2–3).
3. At high SNR, noisy network coding achieves $\tfrac12\log(c\,t)$ at the equal-gain point $a=s=t$ with $c=(11-2\sqrt{10})/3\approx1.5585$. The cut-set constant is $c=3$. Any converse obtained from the two pooled relay channels can never go below $c=15/7$ (Claims 4–5).

I evaluated the published El Gamal–Gohari–Nair (EGN) relay bound on the pooled channels. At $a=s=1$ this gives $0.643\le C_2\le 0.909$ bits, against the cut-set value $1$. The upper value is a numerically maximised quantity: [heuristic], not certified.

## Approach

The prior attempt `2026-12-12-codex-new-r1-d.md` showed that for $0<s\le a+a^2$ the cut-set bound is $B=F(a+2s)$ and that $C_2<B$ strictly (its Claim 1). It gave no number for the gap. Here I try to quantify that gap at $K=2$ and to locate the obstruction.

- **Converse side.** I reduce the network to a single relay channel (RC) in two ways: pool the two relays, or give $R_2$'s observation to $D$. I then apply the strongest published RC bound, EGN Corollary 1 in Gaussian form. That bound is implemented in `attempts/gaussian-relay-channel-capacity/code/egn_lowsnr.py`, which reproduces EGN's Fig. 4.
- **Achievability side.** I evaluate decode-forward (DF), noisy network coding (NNC), a DF/NNC mix, and linear time-invariant amplify-forward. All use Gaussian inputs.

Notation: unit noise and unit powers, with SNRs absorbed into the gains. $F(x)=\tfrac12\log_2(1+x)$. Symmetric point: hop SNR $a$, so $g_{10}^2=g_{21}^2=g_{32}^2=a$; overheard SNR $s$, so $g_{20}^2=g_{30}^2=g_{31}^2=s$. $C_{\rm RC}(S_{12},S_{13},S_{23})$ is the capacity of the scalar Gaussian RC $Y_r=g_{12}X+Z_r$, $Y=g_{13}X+g_{23}X_r+Z$ with unit powers, where $S_{ij}=g_{ij}^2$.

There is no paired Lean statement: `grep` of `lean/InfoTheory/Problems/` finds nothing, and `lean_status: pending`. Scope was checked against the problem text only.

## Claims

1. **[proved]** *(The relay channel embeds.)* If $P_2=0$, then $C_2(g,P)=C_{\rm RC}$ with gains $(g_{10},g_{30},g_{31})$ and powers $(P_0,P_1)$, whatever $g_{20},g_{21},g_{32}$ are. So a closed form for $C_2$ on any parameter set that contains a $P_2=0$ slice determines the Gaussian RC capacity on that slice. That capacity is unknown for every choice of nonzero gains.
   **[sketch]** Also $C_2(g,P)\to C_{\rm RC}(g_{10},g_{30},g_{31};P_0,P_1)$ as $P_2\downarrow0$. So a closed form that is valid for all $P_2>0$ and continuous up to $P_2=0$ would determine $C_{\rm RC}$ too.
2. **[proved]** *(Pool $R_2$ with $D$.)* At equal gains $a=s$: $C_2(s,s)\le C_{\rm RC}(s,\,2s,\,2s)$.
   For general $a,s$ the same genie gives a relay channel with a two-antenna destination (Details).
3. **[proved]** *(Pool $R_1$ with $R_2$.)* For all $a,s\ge0$: $C_2(a,s)\le C_{\rm RC}\big(a+s,\ s,\ (\sqrt a+\sqrt s)^2\big)$.
   For $K$ relays: $C_K\le C_{\rm RC}(a+(K-1)s,\ s,\ (\sqrt a+(K-1)\sqrt s)^2)$.
   The prior attempt used this reduction qualitatively for strictness. Here it is used quantitatively.
4. **[proved]** *(NNC high-SNR constant at equal gains.)* At $a=s=t$, NNC with independent unit-power Gaussian inputs and quantisers $\hat Y_k=Y_k+\hat Z_k$, $\hat Z_k\sim\mathcal N(0,Q)$, with $Q=1+\sqrt{10}/2$, gives
   $$\liminf_{t\to\infty}\Big[C_2(t,t)-\tfrac12\log_2 t\Big]\ \ge\ \tfrac12\log_2\frac{11-2\sqrt{10}}{3}=\tfrac12\log_2(1.55848\ldots).$$
   For comparison, the cut-set bound is $\tfrac12\log_2(1+3t)$.
   **[heuristic]** Numerically, optimising $(Q_1,Q_2)$ separately does not beat this. At $t=10^6$ the optimum is $Q_1=Q_2=2.5811$ with $2^{2R}/t=1.558482$.
5. **[proved]** *(Limit of the pooling route.)* Every upper bound on $C_2(t,t)$ obtained by bounding $C_{\rm RC}$ of the channel in Claim 2 or Claim 3 is at least that channel's compress-forward (CF) rate. Hence it is at least
   - $\tfrac12\log_2\!\big(1+t+\tfrac{8t^2}{7t+1}\big)=\tfrac12\log_2(\tfrac{15}{7}t)+o(1)$ for Claim 3, and
   - $\tfrac12\log_2\!\big(1+2t+\tfrac{2t^2}{5t+1}\big)=\tfrac12\log_2(\tfrac{12}{5}t)+o(1)$ for Claim 2.

   So these routes can never certify a high-SNR constant below $15/7\approx2.143$. The interval $[1.5585,\ 2.143]$ for the constant cannot be reached by pooling arguments. Closing it needs either better schemes or network-specific converses.
6. **[heuristic]** *(Numerical sandwich, `code/table.py`, output `code/table_out.txt`.)* "EGN(·)" is the numerically maximised Gaussian EGN Corollary 1 bound on the pooled RC. A numerical optimiser can only under-estimate a maximum, so these upper values are not certified. All values are in bits.

   | $a$ | $s$ | cut-set $F(a+2s)$ | EGN(pool $R_1R_2$) | EGN(pool $R_2D$) | best achievable | scheme |
   |---|---|---|---|---|---|---|
   | 0.01 | 0.01 | 0.021322 | 0.018588 | 0.017985 | 0.007316 | NNC |
   | 0.1 | 0.1 | 0.189256 | 0.167302 | 0.162378 | 0.078388 | NNC |
   | 0.25 | 0.25 | 0.403677 | 0.362358 | 0.352936 | 0.198273 | NNC |
   | 0.5 | 0.5 | 0.660964 | 0.602431 | 0.588883 | 0.374315 | NNC |
   | **1** | **1** | **1.000000** | **0.926060** | **0.908714** | **0.642981** | NNC |
   | 2 | 2 | 1.403677 | 1.318528 | 1.298353 | 0.996890 | NNC |
   | 4 | 4 | 1.850220 | 1.758085 | 1.736119 | 1.413036 | NNC |
   | 10 | 10 | 2.477098 | 2.380192 | 2.356991 | 2.019428 | NNC |
   | 100 | 100 | 4.116810 | 4.016796 | 3.992785 | 3.645915 | NNC |
   | 1000 | 1000 | 5.775614 | 5.675278 | 5.651183 | 5.303355 | NNC |
   | 1 | 0.25 | 0.660964 | 0.624293 | – | 0.500000 | DF chain |
   | 4 | 1 | 1.403677 | 1.350700 | – | 1.160964 | DF chain |
   | 0.25 | 1 | 0.775566* | 0.763645 | – | 0.552280 | NNC |
   | 1 | 4 | 1.596143* | 1.546253 | – | 1.272160 | NNC |

   \*For $s>a+a^2$ the source cut does not bind. The entry is the numerically optimised network cut-set bound over correlated Gaussian inputs (`code/checks.py`); the source cut would give 0.850220 and 1.660964.

   Reading:
   - The pooled-$(R_2,D)$ bound is the better of the two at every equal-gain point tested.
   - It removes about 9% of the cut-set value at $t=1$.
   - It removes about 0.124 bit as $t\to\infty$: its high-SNR constant is $\approx2.52$, against cut-set 3, pooled-relays $\approx2.61$ and NNC $1.5585$.
   - At low SNR it is $\approx0.84\times$ cut-set. There the best achievable rate in the table is essentially the direct link.
7. **[heuristic]** *(Exact $C_2$ is out of reach of current tools at every equal-gain point.)* At $a=s=1$ the remaining interval is $[0.643,0.909]$ bits, 27% of the cut-set value. The upper end is the EGN bound on a relay channel whose own capacity is unknown. This is my reading of the evidence, not a theorem.

## Details

**Claim 1.** With $P_2=0$, the power constraint forces $X_2^n=0$ almost surely. So $Y_3=g_{30}X_0+g_{31}X_1+Z_3$. $R_1$'s channel is unchanged, and $R_2$ cannot affect any output. Hence the network is exactly the Gaussian RC $(S,R_1,D)$, and codes for one are codes for the other.

For the limit $P_2\downarrow0$ [sketch]:
- Lower bound: silencing $R_2$ gives $C_2\ge C_{\rm RC}$.
- Upper bound: split $Z_3=\sqrt{1-\delta}\,Z_a+\sqrt\delta\,Z_b$ and give $D$ the pair $A=(g_{30}X_0+g_{31}X_1)/\sqrt{1-\delta}+Z_a$ and $B=g_{32}X_2/\sqrt\delta+Z_b$. $Y_3$ is a function of $(A,B)$. Then $I(M;B^n\mid A^n)\le h(B^n)-h(Z_b^n)\le nF(g_{32}^2P_2/\delta)$. This uses the fact that $Z_b^n$ is independent of $(M,A^n,X_2^n)$.
- $(S,R_1,A)$ is a relay channel with gains $(g_{10},g_{30},g_{31})/\sqrt{1-\delta}$ on the destination side. Bounding $I(M;A^n)$ by $n$ times its capacity uses the multi-letter characterisation of RC capacity, and this step is what makes the claim a sketch.
- Monotonicity and concavity of $C_{\rm RC}$ in the powers give continuity as $\delta\to0$. Taking $\delta=\sqrt{P_2}$ makes both error terms vanish.

**Claim 2.** Give $D$ the sequence $Y_2^n$ as well. Then $D$ can compute $X_{2,i}=f_{2,i}(Y_2^{i-1})$ causally and subtract $g_{32}X_{2,i}$ from $Y_{3,i}$. Equivalently, consider the memoryless relay channel with relay $R_1$ (input $X_1$, output $Y_1=g_{10}X_0+Z_1$) and destination output
$$\tilde Y=(g_{20}X_0+g_{21}X_1+Z_2,\ g_{30}X_0+g_{31}X_1+Z_3).$$
The destination of this channel rebuilds $(Y_2^n,Y_3^n)$ from $\tilde Y^n$ and the reconstructed $X_2^n$. It then runs the original decoder, so every line-network code is a code for this channel with the same error. At $a=s$ both rows equal $b(X_0+X_1)$. The sum is a sufficient statistic, $\sqrt2\,b(X_0+X_1)+N(0,1)$. The difference is independent noise, which $D$ can simulate locally. That gives $S_{12}=a=s$, $S_{13}=S_{23}=2s$. For $a\ne s$ the destination has two antennas with non-parallel gain vectors $(b,h)$ and $(b,b)$, and I did not evaluate a bound.

**Claim 3.** Let one super-relay observe $(Y_1,\,Y_2-g_{21}X_1)=(g_{10}X_0+Z_1,\,g_{20}X_0+Z_2)$ and emit $X_r=g_{31}X_1+g_{32}X_2$.
- It can reproduce both relays' encoders, since it knows $X_1$ and hence $Y_2$.
- Projecting onto $(g_{10},g_{20})$ gives SNR $a+s$. The orthogonal component $(g_{20}Z_1-g_{10}Z_2)/\|g\|$ is independent of everything else, so it is private relay randomness. Remove it as in the prior attempt: restrict to seeds with conditional error $\le\sqrt\epsilon$, then pick a seed with power $\le P/(1-\sqrt\epsilon)$, and use continuity in power.
- Minkowski's inequality in $L^2$ over time and probability gives $\big(\tfrac1n\sum\mathbb E X_{r,i}^2\big)^{1/2}\le\sqrt s+\sqrt a$.

Hence $S_{12}=a+s$, $S_{13}=s$, $S_{23}=(\sqrt a+\sqrt s)^2$. For $K$ relays the identical argument pools all of them.

**Claim 4.** NNC (Lim–Kim–El Gamal–Chung, Theorem 1) for a single source with independent inputs achieves
$$\min_{S\ni0}\Big[I(X_S;\hat Y_{S^c},Y_3\mid X_{S^c})-\textstyle\sum_{k\in S\setminus\{0\}}I(Y_k;\hat Y_k\mid X,\hat Y_{S^c},Y_3)\Big].$$
With $\hat Y_k=Y_k+\hat Z_k$, each penalty term is $\tfrac12\log(1+1/Q)$, because given all inputs the noises are independent. At $a=s=t$ write $Y_2=\sqrt t(X_0+X_1)+Z_2$ and $Y_3=\sqrt t(X_0+X_1+X_2)+Z_3$. Up to $o(1)$, and in units of $\tfrac12\log_2(\cdot\,t)$, the four cuts are:
- $\{0\}$: $1+\tfrac{2}{1+Q}$.
- $\{0,1\}$: the channel $(X_0,X_1)\to(\hat Y_2,Y_3)$ has rank one, giving $\tfrac{2Q(2+Q)}{(1+Q)^2}$.
- $\{0,2\}$: the channel $(X_0,X_2)\to(\hat Y_1,Y_3)$ has rank two, so this cut grows like $\log t^2$ and never binds.
- $\{0,1,2\}$: $\tfrac{3Q^2}{(1+Q)^2}$.

Equating the first and last gives $2Q^2-4Q-3=0$, so $Q=1+\sqrt{10}/2$. The common value is $1+\tfrac{4}{4+\sqrt{10}}=\tfrac{11-2\sqrt{10}}{3}$. The $\{0,1\}$ cut is then $1.8371$, which is larger. The first cut decreases in $Q$ and the last increases, so this is the max-min over a common $Q$. The bound in Claim 4 needs only achievability, so this choice suffices. `code/checks.py` confirms the value at $t=10^4,10^6$ with $Q_1,Q_2$ optimised separately.

**Claim 5.** CF is achievable on any Gaussian RC, so $C_{\rm RC}(S_{12},S_{13},S_{23})\ge F\big(S_{13}+\tfrac{S_{12}S_{23}}{S_{12}+S_{13}+S_{23}+1}\big)$ (El Gamal–Kim, Gaussian CF rate). Substituting $(2t,t,4t)$ and $(t,2t,2t)$ gives the displayed expressions. Any valid upper bound on a quantity is at least that quantity.

**Claim 6.** Code:
- `code/line2.py`: achievable rates and the network cut-set bound, Gaussian inputs, Nelder–Mead multistart.
  - Cut-set: max over a $3\times3$ correlation matrix of the min over the 4 cuts.
  - DF chain: Xie–Kumar / Kramer–Gastpar–Gupta (KGG) $\min_k I(X_{0..k-1};Y_k\mid X_{k..2})$, with arbitrary correlation.
  - DF with one relay; NNC with both or with one relay.
  - A DF($R_1$)/quantise($R_2$) mix: [sketch] achievability in the style of Hou–Kramer's short-message NNC with a decode-forward option. It never attains the maximum in the table, so no entry depends on it.
- `code/pooled.py`: EGN Corollary 1 on the pooled channels, using differential evolution with 2–4 seeds. `egn_lowsnr.py` is copied unchanged from the relay-channel attempt.
- `code/checks.py` (output `code/checks_out.txt`):
  - the network cut-set for $s>a+a^2$;
  - the NNC constant;
  - a dense feasible-grid maximum of the EGN functional at $a=s=1$. It gives 0.92343 (pooled relays) and 0.90368 (pooled $R_2D$), both $\le$ the optimiser values 0.92606 and 0.90871, as they must be.
- `code/af_lti.py`: LTI amplify-forward with FIR relay filters (see Dead ends).

At $t=1$ the individual schemes give, in bits:
- direct link 0.5;
- DF chain, DF via $R_1$ only, DF via $R_2$ only: 0.5 each, since DF is capped by $F(a)$;
- NNC with one relay: 0.585;
- NNC with both relays: 0.643.

## Verification

- My cut-set code reproduces the prior attempt's formula $B=F(a+2s)$ at every equal-gain point and at $(1,0.25)$ and $(4,1)$.
- EGN values: the grid maximum is below the optimiser value. Every EGN value lies between the best achievable rate and the cut-set bound. The EGN implementation was validated by the earlier relay-channel attempt against EGN's published Fig. 4.
- The NNC closed form matches the numerical optimum to six digits at $t=10^6$.
- Not checked: no interval certification of any EGN maximum, so Claim 6's upper column is heuristic. No Lean.

## Dead ends

- **Decode-forward at equal gains.** Every DF variant in which $R_1$ decodes is capped at $F(a)$, because $I(X_0;Y_1\mid X_1)\le F(a)$. DF via $R_2$ alone is capped at $F(s)$. At $a=s$ no DF variant therefore beats the direct-link rate $F(s)$. The best rates at equal gains come from quantisation (NNC), which pays $\tfrac12\log(1+1/Q)$ per relay on the multiple-access cut.
- **Pooling converses.** Claim 5 shows they cannot certify a high-SNR constant below $15/7$, while NNC sits at $1.5585$. Numerically, the EGN bounds on the pooled RCs have high-SNR constants $2.52$ (pooled $R_2D$, CF floor $2.40$) and $2.61$ (pooled relays, CF floor $2.14$). So even a perfect RC converse would leave $[1.5585,2.143]$ open.
- **Linear time-invariant amplify-forward** (`code/af_lti.py`). At $a=s=1$, optimised strictly causal FIR relay filters with i.i.d. Gaussian source input give 0.500, 0.574 and 0.603 bits for filter lengths 1, 2 and 3 (`code/af_lti_out.txt`; Nelder–Mead multistart, [heuristic]). The length-1 optimiser settled on zero taps. All three are below NNC's 0.643. Longer filters improve the rate slowly, and I did not find linear relaying competitive here.
- **Uniform-constant gap for the $K$-relay scaling question** (not the main problem, recorded to save effort). Both obstructions below are [heuristic].
  - *LTI forwarding.* If every relay's normalised response satisfies $|\sqrt s F_k(\omega)|<1$, Rouché and Jensen give $\int\log|1+\sqrt sF_k|\,d\omega=0$ for each strictly causal relay filter. So the end-to-end signal gain cannot grow on average over frequency, and coherent gain of order $K$ is impossible without frequency-selective power concentration.
  - *Reverse-ordered listen/talk schedules.* These are the clean-listening schedules of the prior attempt, generalised so that group $g$ listens in slots $1..g$ and talks afterwards. Symbol $x_\tau$ can reach $D$ in slot $j$ only through the groups $\tau,\dots,j-1$. A bijection from slots to symbols has average $j-\sigma(j)=1$, which reproduces the $\tfrac12\log L$ loss and hence the $\log\log K$ gap.

  I did not find a way past either obstruction.

## Novelty check

Where I looked:
- the problem file and the prior attempt `2026-12-12-codex-new-r1-d.md`;
- the relay-channel attempts in `attempts/gaussian-relay-channel-capacity/`, especially `2026-11-27-claude-opus-5-5-egn-low-snr-slope.md`, whose EGN code I reuse;
- web searches (Dec 2026): "Gaussian two-relay network cascaded relays upper bound tighter than cut-set", "strengthened cutset upper bound relay channel multiple relays", and "multihop Gaussian relay line network full-duplex overhearing capacity gap 2024 2025".

What I found:
- Wu–Özgür (cut-set loose; tensorisation), EGN (single relay), the multiple-access diamond and two-layer bounds, and Gaussian 1-2-1 networks.
- No paper giving a quantitative upper bound below cut-set for the cascaded two-relay line with overheard links.
- No computation of the NNC high-SNR constant for this topology.

The reductions in Claims 1–3 are elementary genie arguments and I expect them to be folklore. The prior attempt already used Claim 3 qualitatively. What I believe is new here:
- the quantitative evaluation (Claim 6);
- the pooled-$(R_2,D)$ reduction (Claim 2) being the stronger one at equal gains;
- the explicit high-SNR interval $[1.5585,3]$, with $[1.5585,2.143]$ unreachable by pooling (Claims 4–5).

None of this is a significant theorem. A manuscript is not warranted. The value of this file is in mapping the gap and showing which converse routes cannot close it.

## References

- Prior attempt: `attempts/gaussian-line-relay-network/2026-12-12-codex-new-r1-d.md` (its Claim 1 gives $B=F(a+Ks)$ and strictness).
- Code reused: `attempts/gaussian-relay-channel-capacity/code/egn_lowsnr.py` (from `2026-11-27-claude-opus-5-5-egn-low-snr-slope.md`).
- A. El Gamal, A. Gohari, C. Nair, "A strengthened cutset upper bound on the capacity of the relay channel and applications," arXiv:2101.11139 (Corollary 1, Gaussian evaluation eqs. (50)–(52)); used via the cited implementation.
- S. H. Lim, Y.-H. Kim, A. El Gamal, S.-Y. Chung, "Noisy network coding," IEEE Trans. Inf. Theory, 57(5), 2011 (Theorem 1).
- G. Kramer, M. Gastpar, P. Gupta, "Cooperative strategies and capacity theorems for relay networks," IEEE Trans. Inf. Theory, 51(9), 2005 (multi-relay DF).
- J. Hou, G. Kramer, "Short message noisy network coding with a decode–forward option," IEEE Trans. Inf. Theory, 62(1), 2016 (arXiv:1304.1692), for DF/quantise mixtures.
- A. El Gamal, Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011 (Gaussian RC: cut-set, DF, CF rates; open status of Gaussian RC capacity).
- X. Wu, A. Özgür, "Cut-set bound is loose for Gaussian relay networks," IEEE Trans. Inf. Theory, 64(2), 2018 (arXiv:1606.01374).
