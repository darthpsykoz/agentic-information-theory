---
problem: bsc-noisy-feedback-reliability
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain matching leading terms for the zero-rate gain as passive feedback becomes uninformative. The construction gives strict improvement for every fixed $q<1/2$ at sufficiently low positive rates, proving the zero-rate threshold asserted in Burnashev–Yamamoto (2012), Remark 2. The general subcritical exponent and fixed positive low-rate threshold remain open here.

## Approach

Under the geometric mean of two prefix likelihoods, the noisy echo has a small correlation with **both** codewords. Encode a quantized vector of rival correlations into the suffix so that overlooking the relevant rival costs as much in probability as it saves in distance. For the converse, couple two encoders to a common output while making their echo histories independent after averaging out that output.

## Claims

Use nats throughout, so multiply the problem's exponents and rate by $\ln 2$. Write $r=1-2q$, $a=1-2p$, $s=ar/2$, $L=s^2/2$, $B=-\ln(2\sqrt{p(1-p)})$. Let $F_-,F_+$ denote the $R\downarrow0$ limits of the liminf and limsup noisy exponents respectively. These one-sided limits exist by restriction to the messages with smallest errors.

1. **[proved]** For $0<r\le1$,
   $$F_-\ge B/2+\frac{L}{1+5\pi L/B}.$$
   In fact the liminf exponent at rate $R$ in nats is at least $B/2+(1-2\tau)L/(1+5\pi L/B)-O_{p,\tau}(\sqrt R)$ for each fixed reciprocal integer $0<\tau<1/2$, uniformly in $r$.
2. **[proved]** For $0\le r\le1/4$, even at any positive rate, the limsup exponent is at most
   $$B/2+\frac{L}{1-(r+s)^2}.$$
   Thus $F_\pm=B/2+(1-2p)^2(1-2q)^2/8+O_p((1-2q)^4)$. Both zero-rate bounds also apply along every $M_n\to\infty$ with $\ln M_n=o(n)$.
3. **[proved]** $q^*(0^+,p)=1/2$ for every allowed $p$, both for comparison of right limits and as the limit of positive-rate thresholds. More quantitatively, $1/2-q^*(R,p)=O_p(R^{1/4})$ as $R\downarrow0$. At and above the critical rate below capacity the gain set is empty.

## Details

**1. Prefix and suffix.** Use signs, $M$ messages, prefix length $m$, suffix length $l=n-m$, and $l/m\to5\pi L/B$ by rounding. Take prefix words $x_i$ with $|\langle x_i,x_j\rangle|/m\le\eta=O_p(\sqrt{\ln(2M)/n})$ for $i\ne j$. Independent fair signs work by Hoeffding and a union bound since $m/n$ is bounded below uniformly in $r$.

Given message $i$ and prefix echo $Z$, set $w_i=0$. For $k\ne i$ clip $\langle x_k,Z\rangle/(ms)$ to $[0,1]$ and round down to a multiple $w_k$ of $\tau$. Reset the whole vector to zero if $\|w\|^2>4$. There are at most $(2M)^{O_\tau(1)}$ possible states since the support has size at most $4/\tau^2$.

For each $(i,w)$ form the unit vector
$$u_{iw}=\tfrac45 e_i-\tfrac14 w+\text{padding},$$
where padding uses a separate orthogonal axis per state and message, possible since $16/25+4/16<1$. Encode by signs of $l$ independent standard Gaussian projections shared across the codebook, fixed before transmission. For $i\ne j$ and states $w,v$, put $T=w_j+v_i$, $H=\sum_{k\ne i,j}w_kv_k$. The inner product is $-T/5+H/16$. By planar rotational symmetry the expected mismatch fraction is the angle divided by $\pi$, hence at least
$$1/2+T/(5\pi)-H/32.$$
Indeed $\arcsin x\le x$ for $x\le0$ and $\arcsin x\le\pi x/2$ for $x\ge0$. By Hoeffding and a union bound, fix a realization with all suffix distances at least $l$ times this bound minus $O_\tau(\sqrt{n\ln(2M)})$.

**Cost of a state.** Fix $i\ne j$. For prefix output $y$, write $P_i(y)$ for its probability under $i$. Normalize $\sqrt{P_iP_j}$ to a law $Q$, with normalizer $\exp(-B d_H(x_i,x_j))$. Under $Q$ coordinates are independent, fair on disagreements and ordinary BSC outputs on agreements. Passing $y$ through the actual feedback channel gives independent signs of means $s(x_i+x_j)$ coordinatewise. Define
$$A_j(w)=(1-w_j-\tau)_+^2+\sum_{k\ne i,j}w_k^2.$$
Under this echo law the probability of state $w$ for encoder $i$ is at most
$$\exp\{-mL[A_j(w)-O_\tau(\eta)]+O_\tau(\ln(2M))\}.$$

To see this before reset, let $b_j=-(1-w_j-\tau)_+$, $b_i=0$, and $b_k=w_k$ otherwise. For $b_j<0$ the observed normalized score at $j$ is at most $1+b_j$, while every positive $b_k$ requires score at least $b_k$. The expected normalized scores differ from $\mathbf1_{k=j}$ by at most $2\eta$ for $k\ne i$. Thus for $h=\sum b_kx_k$, the event requires
$$\langle h,Z-EZ\rangle\ge ms(\|b\|^2-2\eta\|b\|_1),\qquad
\|h\|^2\le m(\|b\|^2+\eta\|b\|_1^2).$$
Apply the exponential Markov bound at parameter $s$, using $E\exp(s\langle h,Z-EZ\rangle)\le\exp(s^2\|h\|^2/2)$ and bounded $\|b\|_1=O_\tau(1)$. On reset the pre-reset squared mass outside $i,j$ exceeds 3. Select positive entries there until the mass first exceeds 1, hence is at most 2. The same estimate with just these entries and $b_j=0$ gives cost at least $1-O_\tau(\eta)$, enough for $A_j(0)$. Union over the polynomially many selections for fixed $\tau$.

**Hidden state and decoding.** Use maximum likelihood on the full output, marginalizing the state. Let $\alpha_{iw}(y)$ be its conditional probability given prefix $y$ and message $i$. Expanding the two mixtures using $\sqrt{\sum z_k}\le\sum\sqrt{z_k}$, their full Bhattacharyya coefficient is bounded by
$$e^{-B d_H(x_i,x_j)}\sum_{w,v} e^{-B d_H(c_{iw},c_{jv})}
 E_Q\sqrt{\alpha_{iw}(Y)\alpha_{jv}(Y)},$$
where $c$ denotes suffix words. Cauchy–Schwarz bounds the expectation by $\sqrt{E_Q\alpha_{iw}\,E_Q\alpha_{jv}}$, exactly the two state probabilities above under square roots.

Beyond $nB/2$, each term therefore gains at least
$$mL\left[T-\frac{5\pi}{32}H+\frac{A_j(w)+A_i(v)}2\right]
-O_{p,\tau}(\sqrt{n\ln(2M)}+\ln(2M)+1)$$
in negative log. The bracket is at least $1-2\tau$ since $5\pi/32<1$, $2H\le\sum_{k\ne i,j}(w_k^2+v_k^2)$ and $t+(1-t-\tau)_+^2/2\ge1/2-\tau$ for $0\le t\le1$. The state sums and union over rivals cost only $O_\tau(\ln(2M))$ more, as each pairwise ML error is bounded by its coefficient. Divide by $n$, then take the rate to zero before sending $\tau$ to zero.

**2. Coupled converse.** Draw ordered distinct messages uniformly. Under an auxiliary law $Q$ run their two causal encoders with separate echoes. Given the past and current signs $x_1,x_2$, draw one common forward sign $Y$ of mean $a(x_1+x_2)/2$. Conditional on $Y$, draw echoes $z_1,z_2\in\{\pm1\}$ with mass
$$\frac{1+z_1(rY-sx_2)+z_2(rY-sx_1)+z_1z_2s^2x_1x_2}{4}.$$
This is positive since $2(r+s)+s^2<1$. Averaging over $Y$ yields the product of sign laws with means $sx_1,sx_2$. Thus conditional on the labels the echo histories are independent by induction, each depending only on its own label in distribution. At each time the expected disagreement is at most $M/[2(M-1)]$. Indeed with independent labels sampled with replacement and independent histories the two signs are iid, and conditioning on distinctness costs at most $M/(M-1)$.

For $h=1,2$ let $P_h$ generate the same labels, then at each step the real forward and echo law for encoder $h$, followed by the other echo from its $Q$ conditional given past, $Y,z_h$. This extension leaves the true experiment for $h$ intact. For $D_h=\ln(dQ/dP_h)$ the conditional mean increment under $Q$ is bounded by
$$B\mathbf1_{x_1\ne x_2}+L/[1-(r+s)^2].$$
The forward divergence on disagreement is $D(1/2\|p)=B$. The echo mean shifts from $rY$ by $\pm s$. Sign divergence as a function of the first mean $u$ has second derivative $1/(1-u^2)$ and vanishing value and slope at the reference mean, giving the bound. Centered increments are bounded martingale differences, so each centered sum has expected absolute value $O_p(\sqrt n)$ by orthogonality. Both predictable sums have the same pathwise upper bound, whence
$$E_Q\max(D_1,D_2)\le n\left[\frac{BM}{2(M-1)}+\frac{L}{1-(r+s)^2}\right]+O_p(\sqrt n).$$
At least one label is decoded incorrectly on every common output. Changing measure separately and applying Jensen gives $2P_e\ge E_Q e^{-\max(D_1,D_2)}\ge e^{-E_Q\max(D_1,D_2)}$. This proves the converse and, by expansion with Claim 1, the stated asymptotics.

**3. Thresholds and high rates.** At $r=0$ the echo is private randomness, removable by fixing a seed with no higher average error. Claim 2 then bounds the ordinary exponent by $B/2$ at every positive rate. The near-orthogonal prefix construction used for all $n$ symbols with a pairwise union bound attains $B/2$ in the zero-rate limit. Fixing $\tau=1/4$ in Claim 1 gives strict gain whenever $r^2>C_p\sqrt R$ for a sufficiently large constant $C_p$, proving both threshold assertions.

For completeness let $h$ be binary entropy in nats, $h(d)=\ln2-R$, $p<d<1/2$. Replace the forward crossover by $t\in(d,1/2)$, preserving feedback. Then $I(M;Y^n)\le n(\ln2-h(t))$ by the chain rule and conditioning further on each input, so Fano gives error bounded away from zero. On the joint experiment including echoes the log likelihood ratio against the real law divided by $n$ converges in probability to $D(t\|p)$ by iid forward flips. Restricting error to this typical event and taking $t\downarrow d$ bounds the exponent by $D(d\|p)$. Without feedback iid fair random words and nearest decoding attain at least
$$\min_{0\le u\le1/2}\{D(u\|p)+[\ln2-h(u)-R]_+\}$$
by conditioning on the flip fraction, bounding a rival's ball probability by $e^{n(h(u)-\ln2)}$, and capping the union bound at one (larger fractions cost at least $D(1/2\|p)$). For $d\le\sqrt p/(\sqrt p+\sqrt{1-p})$ the minimum is at $d$ by differentiation. This corrects the problem file's sphere-packing and all-rates gap statements.

## Verification

First attempt, no prior filenames in this directory. The problem was open with `lean_status: pending`, so no frozen statement was available. These are unaudited mathematical proofs. I rechecked the reset case, the two different conditional echo laws, the direction of the mixture inequality and the order of limits. At literal $R=0$ the specified message count is one and error is zero. All threshold conclusions use $0^+$, and the empty high-rate gain set has no real supremum unless a convention is imposed.

## Dead ends

My single-rival analysis lost the sharp coefficient. With orthogonal prefixes the raw score difference between the rival and a third word has mean $ms$ and squared coefficient norm $2m$, so Hoeffding gives only $mL/2$ in negative log. Keeping several scores avoids this loss. The lower bound still spends a positive fraction of the block on the suffix, while the converse charges an echo divergence throughout. Their fourth-order terms do not match, leaving the exact exponent unresolved.

## References

- I searched the repository for passive/noisy BSC feedback and checked `problems/bsc-feedback-reliability-function.md` and `attempts/bsc-feedback-reliability-function/2026-12-12-codex-serial-r1.md` for related noiseless results. Web searches covered “BSC noisy passive feedback zero rate exponent”, “weak feedback” and “noisy feedback” with converse, Bhattacharyya, Burnashev, Yamamoto and 2025–2026, including arXiv and MathNet. I found no matching coefficient in the sources checked and make no priority claim.
- Burnashev and Yamamoto, [2008 author version](https://arxiv.org/pdf/0808.2092), §1, (6)–(7), small-noise condition.
- Same authors, [2010 author version](https://arxiv.org/pdf/1011.2180), Theorem 1, Corollary 1, Remark 4 and §4, especially (35). Remark 4 flags a miscalculation in the preliminary positive-rate claim.
- Same authors, [2012 author version](https://arxiv.org/pdf/1208.2786), §1, Remarks 1–3, [journal record](https://www.mathnet.ru/eng/ppi2082). Remark 2 already states the qualitative BSC conclusion in a Gaussian paper. The quantitative bounds and matching weak-feedback coefficient above go beyond that remark.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
