import numpy as np, sys
from scipy.optimize import minimize

# laws on Z_m; objective (D+ + c)/(D- + c)


def cconv(a, b):
    return np.real(np.fft.ifft(np.fft.fft(a) * np.fft.fft(b)))


def rev(a):
    return np.roll(a[::-1], 1)  # rev(a)[k] = a[-k mod m]


def obj(theta, sign, c):
    t = theta - theta.max(); w = np.exp(t); p = w / w.sum()
    S = np.maximum(cconv(p, p), 1e-300)
    D = np.maximum(cconv(p, rev(p)), 1e-300)
    lp = np.log(np.maximum(p, 1e-300)); lS = np.log(S); lD = np.log(D)
    H = -np.sum(p * lp); HS = -np.sum(S * lS); HD = -np.sum(D * lD)
    a = HS - H + c; b = HD - H + c
    gH = -(lp + 1)
    # dHS/dp_i = -2 sum_j p_j (lS[i+j]+1) = -2 (corr) = -2 cconv(lS+1, rev(p))[i]
    gHS = -2 * cconv(lS + 1, rev(p))
    # D_k = sum_i p_i p_{i-k}; dHD/dp_i = -sum_j p_j (lD[i-j]+1) - sum_j p_j(lD[j-i]+1)
    L = lD + 1
    gHD = -(cconv(L, p) + cconv(rev(L), p))
    ga = gHS - gH; gb = gHD - gH
    r = a / b
    gr = (ga * b - a * gb) / b ** 2
    return -sign * r, -sign * p * (gr - np.dot(p, gr))


def ratio(p, c):
    S = cconv(p, p); D = cconv(p, rev(p))
    e = lambda q: -np.sum(q[q > 1e-15] * np.log(q[q > 1e-15]))
    return (e(S) - e(p) + c) / (e(D) - e(p) + c), e(S) - e(p), e(D) - e(p)


if __name__ == '__main__':
    sign = int(sys.argv[1]); c = float(sys.argv[2]); trials = int(sys.argv[3])
    for m in [int(x) for x in sys.argv[4].split(',')]:
        best = None
        for s in range(trials):
            th = np.random.default_rng(s).normal(size=m) * 3
            res = minimize(obj, th, args=(sign, c), jac=True, method='L-BFGS-B', options={'maxiter': 3000})
            if best is None or sign * (-sign * res.fun) > sign * best[0]:
                best = (-sign * res.fun, res.x)
        p = np.exp(best[1] - best[1].max()); p /= p.sum()
        print(m, ratio(p, c), np.round(p, 4).tolist(), flush=True)
