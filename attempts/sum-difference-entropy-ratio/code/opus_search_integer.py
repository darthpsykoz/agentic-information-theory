import numpy as np, sys
from scipy.optimize import minimize
from scipy.signal import fftconvolve


def conv(a, b):
    if len(a) * len(b) > 2e5:
        r = fftconvolve(a, b)
        r[r < 0] = 0
        return r
    return np.convolve(a, b)


def ent(q):
    q = q[q > 1e-300]
    return -np.sum(q * np.log(q))


def stats(p):
    S = conv(p, p)
    D = conv(p, p[::-1])
    return ent(p), ent(S), ent(D)


def corr_valid(L, p):
    # out[i] = sum_j L[i+j] p[j], i = 0..len(L)-len(p)
    return conv(L[::-1], p)[::-1][len(p) - 1:len(L)]


def obj(theta, sign):
    t = theta - theta.max()
    w = np.exp(t)
    p = w / w.sum()
    N = len(p)
    S = conv(p, p)
    D = conv(p, p[::-1])
    lp = np.log(np.maximum(p, 1e-300))
    lS = np.log(np.maximum(S, 1e-300))
    lD = np.log(np.maximum(D, 1e-300))
    H = -np.sum(p * lp)
    HS = -np.sum(S * lS)
    HD = -np.sum(D * lD)
    a = HS - H
    b = HD - H
    gH = -(lp + 1)
    gHS = -2 * corr_valid(lS + 1, p)
    L = lD + 1
    # D index k+N-1 for k = i-j
    c1 = corr_valid(L, p[::-1])  # sum_j' L[i+j'] p[N-1-j'] = sum_j L[i+N-1-j] p_j
    c2 = corr_valid(L[::-1], p[::-1])
    gHD = -(c1 + c2)
    ga = gHS - gH
    gb = gHD - gH
    r = a / b
    gr = (ga * b - a * gb) / b ** 2
    gtheta = p * (gr - np.dot(p, gr))
    return -sign * r, -sign * gtheta


def run(N, sign, seed, iters=5000, init=None, scale=2.0):
    rng = np.random.default_rng(seed)
    th = rng.normal(size=N) * scale if init is None else init
    res = minimize(obj, th, args=(sign,), jac=True, method='L-BFGS-B',
                   options={'maxiter': iters, 'maxfun': iters * 2})
    return -sign * res.fun, res.x


if __name__ == '__main__':
    N = int(sys.argv[1]); sign = int(sys.argv[2]); trials = int(sys.argv[3])
    scale = float(sys.argv[4]) if len(sys.argv) > 4 else 2.0
    best = None
    for s in range(trials):
        r, x = run(N, sign, s, scale=scale)
        if best is None or sign * r > sign * best[0]:
            best = (r, x)
        print(s, r, flush=True)
    r, x = best
    p = np.exp(x - x.max()); p /= p.sum()
    np.save(f'best_{N}_{sign}.npy', p)
    print('best', r)
    print(np.round(p * 1000, 1))
