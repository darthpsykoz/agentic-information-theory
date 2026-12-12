"""Floating-point exploration of the binary cq low-rate window.

For a binary cq channel (rho0, rho1) that is swap-symmetric (a unitary
exchanges the two states), compute (bits throughout):
  z = Tr sqrt(rho0) sqrt(rho1), b = -log z, a = -log((1+z)/2), q = z/(1+z),
  R1 = h(tau(q)), tau(v) = 1/2 - sqrt(v(1-v)),
  kappa_u = max(1 + log B_u / b, 2 + (log B_u / 2 + log L_u) / b),
     B_u = max_x Tr rho_x^{1-2u} rho_xbar^{2u},  L_u = max_x Tr rho_x^{1-u} rho_xbar^{u},
  kappa_{1/3} (value used in 2026-12-12-codex-new-r1-h.md), kappa* = min over u in (0, 1/2],
  Rcr = d/ds E0(s) at s=1, E0(s) = -log Tr((rho0^{1/(1+s)}+rho1^{1/(1+s)})/2)^{1+s},
  C = Holevo capacity at uniform input,
  window endpoint Rright = a - kappa b q.
Exactness window (attempt Claim 3): E(R) = a - R on [R1, min(Rright, Rcr)] and
E = Esp on [Rcr, C) (Renes / Li-Yang).  Not a proof: double precision only.

Run:  python3 explore_binary_cq.py   (numpy only; ~10 s)
"""
import numpy as np


def mpow(r, t, tol=1e-13):
    w, v = np.linalg.eigh(r)
    w = np.where(w > tol, w, 0.0)
    if t == 0:
        d = (w > 0).astype(float)
    else:
        d = np.where(w > 0, np.abs(w) ** t, 0.0)
    return (v * d) @ v.conj().T


def f(rx, ry, s):
    """Tr rx^{1-s} ry^s, with X^0 := support projection."""
    return float(np.real(np.trace(mpow(rx, 1 - s) @ mpow(ry, s))))


def h(p):
    if p <= 0 or p >= 1:
        return 0.0
    return float(-(p * np.log2(p) + (1 - p) * np.log2(1 - p)))


def tau(v):
    return 0.5 - np.sqrt(v * (1 - v))


def S(r):
    w = np.linalg.eigvalsh(r)
    w = w[w > 1e-14]
    return float(-(w * np.log2(w)).sum())


def E0(r0, r1, s):
    m = (mpow(r0, 1 / (1 + s)) + mpow(r1, 1 / (1 + s))) / 2
    return -np.log2(float(np.real(np.trace(mpow(m, 1 + s)))))


def kappa_u(r0, r1, u, b):
    Bu = max(f(r0, r1, 2 * u), f(r1, r0, 2 * u))
    Lu = max(f(r0, r1, u), f(r1, r0, u))
    return max(1 + np.log2(Bu) / b, 2 + (np.log2(Bu) / 2 + np.log2(Lu)) / b)


def analyse(r0, r1, label, verbose=True):
    z = f(r0, r1, 0.5)
    b, a = -np.log2(z), -np.log2((1 + z) / 2)
    q = z / (1 + z)
    R1 = h(tau(q))
    k13 = kappa_u(r0, r1, 1 / 3, b)
    us = np.linspace(0.005, 0.5, 400)
    ks = [kappa_u(r0, r1, u, b) for u in us]
    i = int(np.argmin(ks))
    kst, ust = ks[i], us[i]
    eps = 1e-4
    Rcr = (E0(r0, r1, 1 + eps) - E0(r0, r1, 1 - eps)) / (2 * eps)
    ss = np.linspace(0.05, 4, 80)
    e = np.array([E0(r0, r1, s) for s in ss])
    conc = bool(np.all(np.diff(e, 2) <= 1e-9))
    C = S((r0 + r1) / 2) - (S(r0) + S(r1)) / 2
    Rr13, Rrst = a - k13 * b * q, a - kst * b * q
    w13 = (R1, min(Rr13, Rcr)) if R1 < min(Rr13, Rcr) else None
    wst = (R1, min(Rrst, Rcr)) if R1 < min(Rrst, Rcr) else None
    if verbose:
        fmt = lambda w: "empty" if w is None else "%.4f..%.4f" % w
        print(f"{label}: z={z:.5f} a={a:.5f} q={q:.5f} R1={R1:.5f} "
              f"k13={k13:.4f} k*={kst:.4f}(u={ust:.3f}) Rright13={Rr13:.5f} "
              f"Rright*={Rrst:.5f} Rcr={Rcr:.5f} C={C:.5f} E0concave={conc} "
              f"window13={fmt(w13)} window*={fmt(wst)}")
    return dict(z=z, a=a, b=b, q=q, R1=R1, Rr13=Rr13, Rrst=Rrst, Rcr=Rcr, C=C,
                k13=k13, kst=kst, ust=ust, w13=w13, wst=wst, conc=conc)


def ket(v):
    v = np.array(v, dtype=complex)
    return np.outer(v, v.conj()) / np.vdot(v, v).real


def pure(c):
    th = np.arccos(c)
    return ket([1, 0]), ket([np.cos(th), np.sin(th)])


if __name__ == "__main__":
    print("== pure qubit states, overlap c = |<psi0|psi1>|, z = c^2")
    for c in [0.3, 0.5, 0.6, 0.7, 0.75, 0.774597, 0.8, 0.85, 0.9, 0.95, 0.98]:
        analyse(*pure(c), f"pure c={c}")
    print("== qutrit example of the codex attempt, depolarized by eta")
    for eta in [0, 0.001, 0.01, 0.03, 0.05, 0.1]:
        c = np.sqrt(3 / 5)
        th = np.arccos(c)
        r0 = (ket([1, 0, 0]) + ket([0, 1, 0])) / 2
        r1 = (ket([1, 0, 0]) + ket([0, np.cos(th), np.sin(th)])) / 2
        I3 = np.eye(3) / 3
        analyse((1 - eta) * r0 + eta * I3, (1 - eta) * r1 + eta * I3, f"qutrit eta={eta}")
    print("== depolarized pure qubits (full rank)")
    for c in [0.6, 0.8, 0.9]:
        for eta in [0.001, 0.01, 0.05, 0.1, 0.2]:
            r0, r1 = pure(c)
            I2 = np.eye(2) / 2
            analyse((1 - eta) * r0 + eta * I2, (1 - eta) * r1 + eta * I2,
                    f"depol c={c} eta={eta}")
