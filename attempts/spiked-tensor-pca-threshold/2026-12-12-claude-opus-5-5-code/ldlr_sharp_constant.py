"""Exact low-degree likelihood-ratio norm for order-k spiked tensor PCA.

Model (asymmetric iid noise): Y = lam * v^{(x)k} + W, W_{i1..ik} iid N(0, 1/n).
||L^{<=D}||^2 = sum_{d=0}^{D} (n lam^2)^d E[<v,v'>^{kd}] / d!      (KWB Thm 2.6)

Priors:
  sphere : E[<v,v'>^{2m}] = (2m-1)!! / prod_{j<m}(n+2j)   (exact, log-gamma)
  rad    : E[<v,v'>^{q}]  = n^{-q} 2^{-n} sum_j C(n,j)(n-2j)^q  (exact big-int)

lam = r * c_k * (n/D)^{(k-2)/4},  c_k = e^{(k-2)/4} k^{-k/4}  (claimed sharp constant).
Prints log10 ||L^{<=D}||^2 for a grid of ratios r = c/c_k.
Second block: linear-degree regime D = delta*n (sphere), with the claimed
c_k(delta)^2 = k^{-k/2} exp((1+k delta) log(1+k delta)/(2 delta) - 1).
Usage: python3 ldlr_sharp_constant.py      (pure stdlib, < 1 minute)
"""
from math import lgamma, log, exp, comb


def ck(k):
    return exp((k - 2) / 4) * k ** (-k / 4)


def logsumexp(xs):
    m = max(xs)
    return m + log(sum(exp(x - m) for x in xs))


def log_moment_sphere(n, q):
    if q % 2:
        return None
    m = q // 2
    # (2m-1)!! = Gamma(2m+1)/(2^m Gamma(m+1)); prod_{j<m}(n+2j) = 2^m Gamma(n/2+m)/Gamma(n/2)
    return (lgamma(2 * m + 1) - m * log(2) - lgamma(m + 1)
            - (m * log(2) + lgamma(n / 2 + m) - lgamma(n / 2)))


_rad_cache = {}


def log_moment_rad(n, q):
    if q % 2:
        return None
    key = (n, q)
    if key not in _rad_cache:
        s = sum(comb(n, j) * (n - 2 * j) ** q for j in range(n + 1))
        b = s.bit_length()
        sh = max(0, b - 60)
        ls = log(s >> sh) + sh * log(2)
        _rad_cache[key] = ls - n * log(2) - q * log(n)
    return _rad_cache[key]


def log_ldlr_sq(n, k, D, lam2, prior):
    terms = [0.0]
    for d in range(1, D + 1):
        lm = (log_moment_sphere if prior == "sphere" else log_moment_rad)(n, k * d)
        if lm is None:
            continue
        terms.append(d * log(n * lam2) + lm - lgamma(d + 1))
    return logsumexp(terms)


if __name__ == "__main__":
    ratios = [0.8, 0.9, 1.0, 1.1, 1.2]
    print("ratio grid r = c/c_k:", ratios)
    for prior, n, Ds in [("sphere", 10**8, [16, 64, 256, 1024]),
                         ("rad", 4000, [16, 32, 64])]:
        for k in (3, 4, 5):
            for D in Ds:
                row = []
                for r in ratios:
                    lam2 = (r * ck(k)) ** 2 * (n / D) ** ((k - 2) / 2)
                    row.append(log_ldlr_sq(n, k, D, lam2, prior) / log(10))
                print(f"{prior:6s} n={n:<9d} k={k} D={D:<5d} log10||L||^2: "
                      + "  ".join(f"{x:9.3f}" for x in row))
    print("\nlinear-degree regime, sphere, n=20000")
    for k in (3, 4):
        for delta in (0.01, 0.05):
            n = 20000
            D = int(delta * n)
            ckd = exp(0.5 * ((1 + k * delta) * log(1 + k * delta) / (2 * delta)
                             - 1 - (k / 2) * log(k)))
            row = []
            for r in ratios:
                lam2 = (r * ckd) ** 2 * (n / D) ** ((k - 2) / 2)
                row.append(log_ldlr_sq(n, k, D, lam2, "sphere") / log(10))
            print(f"k={k} delta={delta} c_k(delta)/c_k={ckd / ck(k):.4f} log10||L||^2: "
                  + "  ".join(f"{x:9.3f}" for x in row))
