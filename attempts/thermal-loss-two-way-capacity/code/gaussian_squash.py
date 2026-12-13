"""Gaussian-squashing upper bounds on the squashed entanglement of the thermal-loss channel.

Conventions: vacuum covariance matrix = identity (shot-noise units), entropies in bits,
g(x) = (x+1)log2(x+1) - x log2 x.  Thermal-loss channel E_{eta,NB}.

Dilation (DSW 2018, Sec. VI): pure amplifier of gain G = eta/T followed by pure loss of
transmissivity T = eta - (1-eta) NB (valid for NB < eta/(1-eta)).
Modes: 0 = reference A, 1 = channel input A' -> output B, 2 = amplifier idler, 3 = loss
output, 4,5 = vacuum ancillas of the squashing unitary acting on modes 2..5.
E' = modes 2..(1+m) after the squashing unitary, E'' = the rest.
Bound value for thermal input of mean photon number N:  f(N) = I(A;B|E')/2.
By Lemma 1 of the attempt file, the unconstrained bound equals lim_{N->inf} f(N) and
f is nondecreasing in N, for EVERY Gaussian squashing unitary.

This script (i) reproduces the closed-form GEW/DSW bounds, (ii) checks the near-threshold
asymptotics of Claim 2, (iii) runs a time-capped, seeded local search over general 4-mode
Gaussian squashing unitaries.  Numerical evidence only (double precision, local search).
"""
import numpy as np, json, sys, time
from scipy.linalg import expm
from scipy.optimize import minimize

lg = np.log2
Z = np.diag([1., -1.]); I2 = np.eye(2)

def g(x):
    x = float(x)
    return 0.0 if x <= 0 else (x+1)*lg(x+1) - x*lg(x)

def Om(n):
    return np.kron(np.eye(n), np.array([[0., 1.], [-1., 0.]]))

class Unphysical(Exception):
    pass

def S_ent(cm):
    n = cm.shape[0]//2
    ev = np.sort(np.abs(np.linalg.eigvals(1j*Om(n) @ cm)))[::2]
    if np.any(ev < 1 - 1e-7):
        raise Unphysical
    return sum(g((v-1)/2) for v in ev)

def sub(cm, modes):
    idx = [2*k + j for k in modes for j in (0, 1)]
    return cm[np.ix_(idx, idx)]

def tmsv(v):
    c = np.sqrt(v*v - 1); return np.block([[v*I2, c*Z], [c*Z, v*I2]])

def bs(T):
    a, b = np.sqrt(T), np.sqrt(1-T); return np.block([[a*I2, b*I2], [-b*I2, a*I2]])

def tms(G):
    a, b = np.sqrt(G), np.sqrt(G-1); return np.block([[a*I2, b*Z], [b*Z, a*I2]])

def embed(S2, i, j, n):
    S = np.eye(2*n); idx = [2*i, 2*i+1, 2*j, 2*j+1]; S[np.ix_(idx, idx)] = S2; return S

def U_plob(eta, NB):
    return -lg((1-eta)*eta**NB) - g(NB)

def L_rci(eta, NB):
    return -lg(1-eta) - g(NB)

def gew_formula(T, G):
    return ((1-T**2)*G*lg((1+T)/(1-T)) - (G**2-1)*T*lg((G+1)/(G-1)))/(1-G**2*T**2)

def dsw_formula(eta, NB):
    T = eta - (1-eta)*NB; return gew_formula(T, eta/T)

def gew_thermal(eta, NB):
    G = (1-eta)*NB + 1; return gew_formula(eta/G, G)

def state(eta, NB, N):
    T = eta - (1-eta)*NB; G = eta/T
    cm = np.eye(12); cm[:4, :4] = tmsv(2*N+1)
    S = embed(bs(T), 1, 3, 6) @ embed(tms(G), 1, 2, 6)
    return S @ cm @ S.T

def S_dsw():
    return embed(bs(.5), 0, 2, 4) @ embed(bs(.5), 1, 3, 4)

def symp(p, n=4):
    H = np.zeros((2*n, 2*n)); iu = np.triu_indices(2*n); H[iu] = p
    H = H + H.T - np.diag(np.diag(H))
    return expm(Om(n) @ H)

def f_val(eta, NB, N, Ssq, m):
    St = np.eye(12); St[4:, 4:] = Ssq
    cm = St @ state(eta, NB, N) @ St.T
    Ep = list(range(2, 2+m))
    return 0.5*(S_ent(sub(cm, [0]+Ep)) + S_ent(sub(cm, [1]+Ep))
                - S_ent(sub(cm, Ep)) - S_ent(sub(cm, [0, 1]+Ep)))

def check_closed_forms():
    print("# (0) grid: U vs data-processing -log2(1-eta/G), GEW, DSW (bits)")
    dmin, dmax = 9, -9
    for eta in [0.1, 0.3, 0.5, 0.7, 0.9, 0.99]:
        for NB in [0.01, 0.1, 0.5, 1, 2, 5, 10]:
            if NB < eta/(1-eta):
                G = 1 + (1-eta)*NB; dp = -lg(1-eta/G); u = U_plob(eta, NB)
                assert dp > u and dsw_formula(eta, NB) > u and gew_thermal(eta, NB) > u
                dmin, dmax = min(dmin, dp-u), max(dmax, dp-u)
                print(f"{eta} {NB} U={u:.4f} DP={dp:.4f} GEW={gew_thermal(eta, NB):.4f} "
                      f"DSW={dsw_formula(eta, NB):.4f} RCI={L_rci(eta, NB):.4f}")
    print("DP - U range on grid:", round(dmin, 4), round(dmax, 4))
    print("# (i) DSW closed form vs numerical f(N=1e6) with balanced squashing")
    for eta, NB in [(0.7, 1.0), (0.5, 0.9), (0.9, 5.0)]:
        print(eta, NB, "numeric", round(f_val(eta, NB, 1e6, S_dsw(), 2), 7),
              "formula", round(dsw_formula(eta, NB), 7), "U", round(U_plob(eta, NB), 7))
    print("# (ii) near-threshold ratios: DSW*ln2/(eta t^2) -> 4/3, U*ln2/(eta t^2) -> 1/2")
    for eta in [0.2, 0.5, 0.9]:
        for t in [1e-1, 1e-2, 1e-3]:
            NB = eta*(1-t)/(1-eta)
            print(eta, t, dsw_formula(eta, NB)*np.log(2)/(eta*t*t),
                  U_plob(eta, NB)*np.log(2)/(eta*t*t), dsw_formula(eta, NB)/U_plob(eta, NB))

def optimize(eta, NB, m, seed, tcap, NBIG=1e5):
    S0 = S_dsw()
    def obj(p):
        if np.max(np.abs(p)) > 3: return 1e3
        try: return f_val(eta, NB, NBIG, S0 @ symp(p), m)
        except (Unphysical, np.linalg.LinAlgError, ValueError): return 1e3
    rng = np.random.default_rng(seed); bp = np.zeros(36); best = obj(bp); start = best
    t0 = time.time(); k = 0
    while time.time() - t0 < tcap:
        p0 = bp + (rng.normal(scale=0.3, size=36) if k > 0 else 0); k += 1
        r = minimize(obj, p0, method='Powell', options={'maxiter': 4000, 'xtol': 1e-6, 'ftol': 1e-10})
        if r.fun < best: best, bp = r.fun, r.x
    # monotonicity / convergence check of the best squashing
    S = S0 @ symp(bp)
    trail = []
    for N in (1e2, 1e3, 1e4, 1e5, 1e6):
        try: trail.append(f_val(eta, NB, N, S, m))
        except (Unphysical, np.linalg.LinAlgError): trail.append(float('nan'))  # ill-conditioned
    return start, best, bp, trail

if __name__ == "__main__":
    check_closed_forms()
    if len(sys.argv) > 1 and sys.argv[1] == "opt":
        tcap = float(sys.argv[2]) if len(sys.argv) > 2 else 60
        pts = [(0.5, 0.9, 2), (0.7, 1.0, 2), (0.9, 2.0, 2), (0.9, 5.0, 2), (0.3, 0.1, 2),
               (0.5, 0.0, 2), (0.5, 0.9, 1), (0.5, 0.9, 3), (0.7, 1.0, 3)]
        out = {}
        for eta, NB, m in pts:
            s, b, bp, trail = optimize(eta, NB, m, seed=1, tcap=tcap)
            u = U_plob(eta, NB)
            print(f"eta={eta} NB={NB} m={m} DSW-init={s:.6f} best={b:.6f} U={u:.6f} "
                  f"best/U={b/u:.4f} f(N=1e2..1e6)={np.round(trail, 6).tolist()}", flush=True)
            out[f"{eta}_{NB}_{m}"] = dict(eta=eta, NB=NB, m=m, dsw_init=s, best=b, U=u,
                                          trail=trail, params=bp.tolist())
            json.dump(out, open("gaussian_squash_results.json", "w"), indent=1)
