# The Sharp Minimax Constant for Bias-Dominated Shannon Entropy Estimation via Laguerre–Bessel Spectral Duality

**Plain-language summary:** Estimating the Shannon entropy of an unknown distribution over a huge alphabet of size $S$ from $n$ independent samples is possible with far fewer samples than $S$: earlier landmark results showed that the optimal root mean-square error scales like $S/(n\ln n)$ across the bias-dominated regime $S/\ln S \lesssim n \ll S^2/\ln^4 S$, but left the exact leading constant open because polynomial estimators and moment-matching lower bounds selected mismatched parameters. This paper determines the exact leading constant across the entire bias-dominated regime using a Laguerre–Bessel spectral duality that matches the frequency cutoff on both sides at the exact same threshold. The normalized root risk $\frac{n\ln n}{S}\sqrt{R^*(n,S)}$ converges to $\frac{\ln n}{\ln S} C(n\ln S / S)$, where $C(a)$ is a sample-independent Bessel-approximation constant. Consequently, there is no single universal limit unless the scaling $\ln n / \ln S \in [1,2]$ is specified: at $n=S$ the exact constant equals Bernstein's classical polynomial approximation constant $C(\infty) = \lim_{d\to\infty} d^2 E_d(x\ln x, [0,1])$, at $n=S^{3/2}$ it is $\frac{3}{2}C(\infty)$, and near $n \approx S^2/\ln^5 S$ it reaches $2C(\infty)$. A Fejér-weighted periodization and pushforward argument sandwiches $C(\infty)$ explicitly between finite-degree errors $d^2 E_d$ and $(d+1)^2 E_d + \frac{1}{2d(d+2)}$, and certified exact integer arithmetic at degree $1024$ proves $0.226884 < C(\infty) < 0.227329$ (in nats).

## Files

- `main.tex`: standalone manuscript (`IEEEtran` single-column draft format).
- `references.bib`: BibTeX bibliography.
- `REVIEW.md`: peer-review ledger, verification map, and primary-source log.
- `main.pdf`: compiled PDF (Tectonic).
