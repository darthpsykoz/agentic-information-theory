"""Numerics for attempts/compute-and-forward-mac-capacity/2026-12-12-claude-opus-5-5-tangent-and-refined-converse.md

All quantities in nats unless printed as bits.
(1) inner bounds: decode-both f, lattice g, time-sharing envelope (1+2P)/(4e),
    and q-ary linear-code computation rates I(U1+U2 mod q; Y) for uniform PAM.
(2) outer bounds: cut-set C(P), codex-new-r1-a strict bound C(P)-gamma_codex,
    and the refined bound C(P)-gamma_new of this attempt (Claim 4).
"""
import numpy as np

C = lambda x: 0.5*np.log1p(x)
f = lambda P: 0.25*np.log1p(2*P)
g = lambda P: max(0.0, 0.5*np.log(0.5+P))
Pa, Pb = (np.e-1)/2, np.e-0.5

def env(P):
    if Pa <= P <= Pb:
        return (1+2*P)/(4*np.e)
    return max(f(P), g(P))

def Lfun(P, t):
    a, b = 1+t, 1-t
    return C(a*a*P/(1+b*b*P)) - C(P/(1+P)) - P*t*t

def gamma_codex(P, N=20000):
    best = 0.0
    for t in np.linspace(1e-6, 0.999, N):
        a, b = 1+t, 1-t
        if a*a > b*b*(1+P):
            break
        r = 1-b*b
        best = max(best, Lfun(P, t)/(1+4*a*a/r))
    return best

def gamma_new(P, N=4000, M=60):
    best, arg = 0.0, None
    for t in np.linspace(1e-6, 0.999, N):
        a, b = 1+t, 1-t
        r = 1-b*b
        zmin = max(0.0, a*a - b*b*(1+P))      # need a^2 - zeta <= b^2 B
        if zmin >= r:
            break
        for z in np.linspace(zmin, zmin + 0.999*(r-zmin), M) if zmin > 0 else [0.0]:
            K = (a*a - z)/(r - z)
            val = Lfun(P, t)/(2+K)
            if val > best:
                best, arg = val, (t, z)
    return best, arg

# ---------- q-ary PAM computation rates ----------
y = np.linspace(-30, 30, 60001); dy = y[1]-y[0]
phi = lambda x: np.exp(-x**2/2)/np.sqrt(2*np.pi)
def H(p):
    p = np.maximum(p, 1e-300); return -np.sum(p*np.log(p))*dy
def IW(q, pts):
    pw = [sum(phi(y-pts[u]-pts[(w-u) % q]) for u in range(q))/q for w in range(q)]
    return H(sum(pw)/q) - sum(H(m) for m in pw)/q
def pam(q, P):
    pts = np.arange(q)-(q-1)/2; return pts*np.sqrt(P/np.mean(pts**2))

if __name__ == "__main__":
    ln2 = np.log(2)
    print("tangent points Pa=%.6f Pb=%.6f slope=1/(2e)=%.6f" % (Pa, Pb, 1/(2*np.e)))
    print(" P     maxknown  envelope  PAMbest   cutset   codexUB   newUB   (bits)")
    for P in [0.1, 0.25, 0.5, 0.859, 1.0, 1.5, 2.0, 2.218, 3.0]:
        pamb = max(IW(q, pam(q, P)) for q in [2, 3, 5, 7])
        gc = gamma_codex(P); gn, arg = gamma_new(P)
        print("%5.3f  %.5f  %.5f  %.5f  %.5f  %.6f %.6f  gap-codex=%.2e gap-new=%.2e arg=%s" % (
            P, max(f(P), g(P))/ln2, env(P)/ln2, pamb/ln2, C(P)/ln2,
            (C(P)-gc)/ln2, (C(P)-gn)/ln2, gc/ln2, gn/ln2,
            None if arg is None else tuple(round(v, 5) for v in arg)))
    print("low-SNR scaling of gamma (nats): P, gamma_codex/P^3, gamma_new/P^3")
    for P in [0.2, 0.1, 0.05, 0.02]:
        print(P, gamma_codex(P, 200000)/P**3, gamma_new(P, 20000, 20)[0]/P**3)
