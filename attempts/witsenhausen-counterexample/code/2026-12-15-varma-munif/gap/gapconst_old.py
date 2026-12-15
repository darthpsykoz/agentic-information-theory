import numpy as np
from scipy.stats import norm
from scipy.special import gamma
from scipy.integrate import quad

# ---------- exact quantities for a discrete law (atoms u, weights q) ----------
def stats(u, q, pad=9.0, dy=0.004):
    ys = np.arange(u.min()-pad, u.max()+pad, dy)
    p = np.zeros_like(ys); m1 = np.zeros_like(ys); m2 = np.zeros_like(ys)
    for i in range(0, len(u), 400):
        L = q[i:i+400,None]*norm.pdf(ys[None,:]-u[i:i+400,None])
        p += L.sum(0); m1 += (L*u[i:i+400,None]).sum(0); m2 += (L*u[i:i+400,None]**2).sum(0)
    ok = p > 1e-300
    v = np.where(ok, m2/np.maximum(p,1e-300) - (m1/np.maximum(p,1e-300))**2, 0.0)
    mmse = np.sum(v*p)*dy
    c2 = np.sum((1-v)**2*p)*dy          # E[(1 - v(Y))^2]
    return mmse, c2

def dither(u, q, h):
    """constant-variance 3-point rounding onto h*Z: mean 0, variance h^2/4, |e| <= 1.5h"""
    c = np.round(u/h); tau = u/h - c
    pm, p0, pp = (0.5-tau)**2/2, 0.75-tau**2, (0.5+tau)**2/2
    idx = np.concatenate([c-1, c, c+1]).astype(int); w = np.concatenate([q*pm, q*p0, q*pp])
    lo = idx.min(); out = np.bincount(idx-lo, weights=w)
    g = (np.arange(len(out))+lo)*h; keep = out > 0
    return g[keep], out[keep]

# ---------- provable constants ----------
def gm(p):  # E|N|^p
    return 2**(p/2)*gamma((p+1)/2)/np.sqrt(np.pi)
def c2_bound(m):   # E[(1-v)^2] <= 1 - 2m + min_p m^{2 theta} ||N||_{2p}^{4(1-theta)}
    best = 3.0
    for p in np.linspace(2.2, 12, 200):
        th = (p-2)/(2*(p-1)); best = min(best, m**(2*th)*gm(2*p)**(2*(1-th)/p))
    return 1 - 2*m + best
def Dnorm2a(m, a):  # bound on ||D||_{2a}^2 by interpolation between ||D||_2=sqrt(m) and ||D||_r<=2||N||_r
    best = np.inf
    for r in np.linspace(2*a+0.2, 40, 300):
        th = (1/(2*a)-1/r)/(0.5-1/r)
        best = min(best, (m**(th/2)*(2*gm(r)**(1/r))**(1-th))**2)
    return best
def K_bound(m, eta):
    a2 = lambda n: max((abs(n)+eta)**2-1, 1.0)
    a3 = lambda n: (abs(n)+eta)**3 + 3*(abs(n)+eta)
    L2 = lambda f: np.sqrt(2*quad(lambda n: f(n)**2*np.exp(2*eta*n)*norm.pdf(n), 0, 40)[0])
    t1 = 6*np.sqrt(m)*L2(a2) + 2*eta*np.sqrt(m)*L2(a3)
    best = np.inf
    for a in np.linspace(1.3, 4, 28):
        b = a/(a-1)
        nb = (2*quad(lambda n: a3(n)**b*np.exp(b*eta*n)*norm.pdf(n), 0, 40)[0])**(1/b)
        best = min(best, Dnorm2a(m, a)*nb)
    return t1 + best
tau = np.linspace(0, 0.5, 2001)
kappa3 = np.max((0.5-tau)**2/2*(1+tau)**3 + (0.75-tau**2)*tau**3 + (0.5+tau)**2/2*(1-tau)**3)
def eps(h, k, Jbar):
    return h*h/4*(k*k + c2_bound(Jbar)) + kappa3*h**3/6*K_bound(Jbar, 1.5*h)

if __name__ == "__main__":
    k, sig, Jbar = 0.2, 5.0, 0.167
    print("kappa3 = %.4f, c2 bound at m=%.3f: %.3f" % (kappa3, Jbar, c2_bound(Jbar)))
    print("\nprovable gap eps(h) at (k,sigma)=(0.2,5):")
    for h in [0.5, 0.25, 0.2, 0.15, 0.125, 0.1, 0.05]:
        print("  h=%.3f  main=%.5f  remainder=%.5f  eps=%.5f" % (h, h*h/4*(k*k+c2_bound(Jbar)), kappa3*h**3/6*K_bound(Jbar,1.5*h), eps(h,k,Jbar)))

    # ---------- test laws ----------
    xs = np.linspace(-8*sig, 8*sig, 6001); w = norm.pdf(xs, scale=sig); w /= w.sum()
    def law(f):
        uu, inv = np.unique(np.round(f, 7), return_inverse=True); return uu, np.bincount(inv, weights=w)
    c, s = 9.0, 0.12; base = c*np.round(xs/c)
    tests = {"slopey quantizer (step 9, slope .12)": law(base + s*(xs-base) + 0.0371),
             "pure quantizer, step 8 (off-grid)":     law(8*np.round(xs/8) + 0.0437),
             "two atoms +-1.3":                        (np.array([-1.3071, 1.3071]), np.array([0.5, 0.5])),
             "two atoms +-0.6":                        (np.array([-0.6071, 0.6071]), np.array([0.5, 0.5])),
             "Gaussian-like (linear f, gain .8)":      law(0.8*xs + 0.0113),
             "Gaussian-like (gain .1)":                law(0.1*xs + 0.0113)}
    print("\ncheck of mmse(Q_h) - mmse(Q) against the bound (transport adds exactly k^2 h^2/4):")
    for name, (u, q) in tests.items():
        m, c2 = stats(u, q)
        print(" %s: mmse=%.4f  E[(1-v)^2]=%.3f  (bound %.3f)" % (name, m, c2, c2_bound(m)))
        for h in [0.4, 0.2, 0.1]:
            uh, qh = dither(u, q, h); mh, _ = stats(uh, qh)
            pred = h*h/4*c2; bnd = h*h/4*c2_bound(m) + kappa3*h**3/6*K_bound(max(m,1e-9), 1.5*h)
            print("    h=%.2f  actual increase=%+.6f  leading term=%.6f  proven bound=%.6f  %s" % (h, mh-m, pred, bnd, "OK" if mh-m <= bnd+1e-9 else "VIOLATED"))
