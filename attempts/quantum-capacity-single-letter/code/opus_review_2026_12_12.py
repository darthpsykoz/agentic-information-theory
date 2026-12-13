"""Independent check of the 2026-12-11 log-determinant converse, written from the
attempt text (2026-12-11-codex-three.md) and not reusing its scripts.

Channel: N = Z_p o X_q on one qubit, p = 1/2 - delta, q = delta^2/gamma, s = 2 delta.
(codex-three uses gamma = 20; here gamma is a free parameter.)

Part A  For random inputs, k = 1, 2, 3, checks in nats:
  (A1) I_c computed from Kraus operators equals S(B) - S(A) + S(E|RY)  (Gram reduction);
  (A2) I_c <= S(B) - S(A) - L                                             (inequality (1));
  (A3) S(B) - S(A) <= QUAD + EXP3 + EXP4                                  (uniform expansion,
       pre-loosening constants (2/3)(J^3)_00 + (1/4)(J^4)_00 + (1/4)(J^4 K)_00/(1-s^2)^k);
  (A4) QUAD1 - L <= s^2 max(2, 1/u) sum_{x~y} W(d_x,d_y) b_x  whenever
       ln(1/u)(1-q)^(k-1)(1-u) >= 2 gamma                                 (edge step);
  (A5) s^2 max(2,1/u) sum W b_x <= z max(2,1/u) m (1 + ln(1 + 1/m))     (Jensen step).
Part B  Pure inputs: I_c = 0 exactly, but S(B) - S(A) - L > 0, so inequality (1) cannot
        certify Q^(k) = 0 (obstruction recorded in the attempt file).
Part C  Constants of the sharpened theorem (gamma = 8, A = 2, u = 2^-24, z0 = 2^-33),
        evaluated with Python decimal at 50 digits.

Run: python3 opus_review_2026_12_12.py   (numpy only; seed 20261212; < 1 min)
"""
import itertools
import numpy as np
from decimal import Decimal as Dec, getcontext

RNG = np.random.default_rng(20261212)
PAULI = {
    "I": np.eye(2, dtype=complex),
    "X": np.array([[0, 1], [1, 0]], dtype=complex),
    "Y": np.array([[0, -1j], [1j, 0]], dtype=complex),
    "Z": np.array([[1, 0], [0, -1]], dtype=complex),
}


def ent(m):
    v = np.linalg.eigvalsh((m + m.conj().T) / 2)
    v = v[v > 1e-300]
    return float(-(v @ np.log(v)))


def kraus_ic(psi, k, p, q):
    """psi: (r, 2^k) amplitudes of a purification. Returns I_c = S(Y) - S(RY) in nats."""
    probs = {"I": (1 - p) * (1 - q), "X": (1 - p) * q, "Z": p * (1 - q), "Y": p * q}
    r, n = psi.shape
    vec = psi.reshape(r * n)
    rho_ry = np.zeros((r * n, r * n), dtype=complex)
    for labels in itertools.product("IXYZ", repeat=k):
        op = np.array([[1.0 + 0j]])
        w = 1.0
        for a in labels:
            op = np.kron(op, PAULI[a])
            w *= probs[a]
        full = np.kron(np.eye(r), op)
        out = full @ vec
        rho_ry += w * np.outer(out, out.conj())
    rho_y = np.einsum("aiaj->ij", rho_ry.reshape(r, n, r, n))
    return ent(rho_y) - ent(rho_ry)


def gram_data(psi, k, delta, gamma):
    p, q, s = 0.5 - delta, delta**2 / gamma, 2 * delta
    r, n = psi.shape
    idx = np.arange(n)
    dist = np.array([bin(i).count("1") for i in range(n)])
    D = dist[np.bitwise_xor.outer(idx, idx)]
    K = s**D
    pe = q**dist * (1 - q) ** (k - dist)
    # v[y] in R (x) E : v_y[r, e] = sqrt(p_e) psi[r, y xor e]
    v = np.zeros((n, r, n), dtype=complex)
    for y in range(n):
        for e in range(n):
            v[y, :, e] = np.sqrt(pe[e]) * psi[:, y ^ e]
    vf = v.reshape(n, r * n)
    d = np.real(np.einsum("yi,yi->y", vf, vf.conj()))
    G = vf @ vf.conj().T  # G[x, y] = <v_y, v_x>
    C = G / np.sqrt(np.outer(d, d))
    A = np.sqrt(np.outer(d, d)) * K
    B = np.sqrt(np.outer(d, d)) * K * C
    P = np.real(np.einsum("ri,ri->i", psi, psi.conj()))
    L = 0.0
    for y in range(n):
        tau = v[y] @ v[y].conj().T / d[y]
        L += d[y] * ent(tau)
    # S(E|RY): state on R E Y after dephasing Y
    rho_rey = np.einsum("xy,xi,yj->xiyj", K, vf, vf.conj()).reshape(n * r * n, n * r * n)
    # reorder not needed for entropies of RY: trace out E
    t = np.einsum("xi,yj->xiyj", vf, vf.conj()).reshape(n, r, n, n, r, n)
    t = t * K[:, None, None, :, None, None]
    rho_ry = np.einsum("xaeybe->xayb", t).reshape(n * r, n * r)
    s_e_given_ry = ent(rho_rey) - ent(rho_ry)
    a = (1 - q) ** k * P / d
    b = 1 - a
    return dict(p=p, q=q, s=s, d=d, C=C, A=A, B=B, K=K, D=D, L=L, a=a, b=b,
                SEgRY=s_e_given_ry, n=n)


def W(x, y):
    if abs(x - y) <= 1e-15 * max(x, y):
        return x
    return x * y * (np.log(x) - np.log(y)) / (x - y)


def checks(psi, k, delta, gamma, u):
    g = gram_data(psi, k, delta, gamma)
    p, q, s, n = g["p"], g["q"], g["s"], g["n"]
    ic = kraus_ic(psi, k, p, q)
    SB, SA = ent(g["B"]), ent(g["A"])
    out = {}
    out["A1"] = abs(ic - (SB - SA + g["SEgRY"]))
    out["A2"] = ic - (SB - SA - g["L"])  # must be <= 0
    J = g["K"] - np.eye(n)
    quad = 0.0
    quad1 = 0.0
    for x in range(n):
        for y in range(n):
            if x != y:
                term = 0.5 * s ** (2 * g["D"][x, y]) * W(g["d"][x], g["d"][y]) * (1 - abs(g["C"][x, y]) ** 2)
                quad += term
                if g["D"][x, y] == 1:
                    quad1 += term
    J3 = J @ J @ J
    J4 = J3 @ J
    exp_err = 2 * J3[0, 0] / 3 + J4[0, 0] / 4 + (J4 @ g["K"])[0, 0] / (4 * (1 - s * s) ** k)
    out["A3"] = (SB - SA) - (quad + exp_err)  # must be <= 0
    cond = np.log(1 / u) * (1 - q) ** (k - 1) * (1 - u) >= 2 * gamma
    edge_rhs = 0.0
    for x in range(n):
        for y in range(n):
            if g["D"][x, y] == 1:
                edge_rhs += W(g["d"][x], g["d"][y]) * max(g["b"][x], 0.0)
    edge_rhs *= s * s * max(2, 1 / u)
    out["A4"] = (quad1 - g["L"]) - edge_rhs if cond else -np.inf  # must be <= 0
    z = k * s * s
    m = k * q
    out["A5"] = edge_rhs - z * max(2, 1 / u) * m * (1 + np.log(1 + 1 / m))  # must be <= 0
    out["ic"] = ic
    out["boundB"] = SB - SA - g["L"]
    return out


def random_purification(k, rng, kind):
    n = 2**k
    if kind == "haar":
        r = n
        psi = rng.normal(size=(r, n)) + 1j * rng.normal(size=(r, n))
    elif kind == "lowrank":
        r = 2
        psi = rng.normal(size=(r, n)) + 1j * rng.normal(size=(r, n))
    elif kind == "maxent":  # phi_x = |x>, all edges misaligned (g = 1)
        r = n
        psi = np.diag(np.exp(rng.uniform(-3, 0, n))).astype(complex)
    elif kind == "skew":  # masses spread over many orders of magnitude
        r = n
        psi = rng.normal(size=(r, n)) + 1j * rng.normal(size=(r, n))
        psi *= np.exp(rng.uniform(-25, 0, n))[None, :]
    elif kind == "pure":
        r = 1
        psi = rng.normal(size=(r, n)) + 1j * rng.normal(size=(r, n))
    elif kind == "nearpure":
        r = 2
        psi = rng.normal(size=(r, n)) + 1j * rng.normal(size=(r, n))
        psi[1] *= 1e-3
    psi /= np.linalg.norm(psi)
    return psi


def part_a():
    worst = {key: -np.inf for key in ("A1", "A2", "A3", "A4", "A5")}
    count = 0
    for k in (1, 2, 3):
        for (delta, gamma) in ((0.05, 2.0), (0.1, 1.0), (0.02, 3.0), (0.2, 0.5)):
            u = 0.25
            while np.log(1 / u) * (1 - delta**2 / gamma) ** (k - 1) * (1 - u) < 2 * gamma:
                u /= 1.5
            for kind in ("haar", "lowrank", "maxent", "skew", "nearpure"):
                for _ in range(3 if k == 3 else 6):
                    psi = random_purification(k, RNG, kind)
                    o = checks(psi, k, delta, gamma, u)
                    for key in worst:
                        worst[key] = max(worst[key], o[key])
                    count += 1
    print(f"Part A: {count} inputs; max of (lhs - rhs) per step (<= ~1e-12 means pass):")
    for key, val in worst.items():
        print(f"  {key}: {val:.3e}")


def part_b():
    print("Part B: pure inputs (I_c = 0) versus the inequality-(1) bound S(B)-S(A)-L")
    for k in (1, 2, 3):
        for delta, gamma in ((0.05, 2.0), (0.02, 8.0)):
            vals = []
            for _ in range(5):
                psi = random_purification(k, RNG, "pure")
                o = checks(psi, k, delta, gamma, 0.25)
                vals.append((o["ic"], o["boundB"]))
            ics = max(abs(v[0]) for v in vals)
            bmin = min(v[1] for v in vals)
            print(f"  k={k} delta={delta} gamma={gamma}: max|I_c|={ics:.1e}, min bound={bmin:.3e}")


def part_c():
    getcontext().prec = 50
    ln2 = Dec(2).ln()
    h = lambda x: (-x * x.ln() - (1 - x) * (1 - x).ln()) / ln2
    gamma, A = Dec(8), Dec(2)
    dmax2 = Dec(2) ** -20  # delta <= 2^-10
    lb = 1 - h((-2 * A).exp()) - h((A + dmax2) / gamma)
    c = lb / (A + dmax2)
    print(f"Part C: repetition-code bits/use/delta^2 lower bound: {c:.12f} (claimed >= 0.028)")
    u = Dec(2) ** -24
    cred = (1 / u).ln() * (1 - Dec(2) ** -30) * (1 - u)
    print(f"  credit ln(1/u)(1-m)(1-u) at u=2^-24, m<=2^-30: {cred:.10f} (needs >= 2*gamma = 16)")
    E = 2 * Dec("4.5").exp() / 3 + Dec(8).exp() / 4 + Dec("12.5").exp() / 2 + 1
    print(f"  expansion constant E = {E:.6f}")
    z0 = Dec(2) ** -33
    m = z0 / (4 * gamma)
    F = E * z0**2 + z0 * (1 / u) * m * (1 + (1 + 1 / m).ln())
    target = ln2 * Dec("0.028") * z0 / 8
    print(f"  z0=2^-33: converse/z0 = {F / z0:.8e}; target/z0 = ln2*0.028/8 = {target / z0:.8e}; ok={F <= target}")
    kappa = Dec("0.014") * z0 / 4
    print(f"  gap constant kappa = 0.014*z0/4 = {kappa:.6e} = 2^{kappa.ln() / ln2:.4f}")
    print(f"  codex-three constant e^-128/72 = 10^{(Dec(-128).exp() / 72).log10():.4f}")


def part_d():
    """Grid search (floats, heuristic only) over gamma, A for the gap constant
    kappa = c * z0 / 8, with u = exp(-2 gamma/(1-1e-3)(1-1e-4)) and z0 the largest z with
    E z + (2+1/u) m (1+ln(1+1/m)) <= ln2 c/8, m = z/(4 gamma)."""
    from math import exp, log
    hb = lambda x: -x * np.log2(x) - (1 - x) * np.log2(1 - x)
    E = 2 * exp(4.5) / 3 + exp(8) / 4 + exp(12.5) / 2 + 1
    best = None
    for gamma in np.arange(4, 30, 0.25):
        u = exp(-2 * gamma / ((1 - 1e-3) * (1 - 1e-4)))
        for A in np.arange(0.5, 6, 0.05):
            qj = A / gamma
            if qj >= 0.5:
                continue
            c = (1 - hb(exp(-2 * A)) - hb(qj)) / A
            if c <= 0:
                continue
            f = lambda z: E * z + (2 + 1 / u) * (z / (4 * gamma)) * (1 + log(1 + 4 * gamma / z)) - log(2) * c / 8
            lo, hi = 1e-300, 1e-1
            for _ in range(200):
                mid = (lo * hi) ** 0.5
                lo, hi = (mid, hi) if f(mid) <= 0 else (lo, mid)
            if best is None or c * lo / 8 > best[0]:
                best = (c * lo / 8, gamma, A, c, lo)
    print(f"Part D (heuristic grid): best kappa={best[0]:.3e} at gamma={best[1]}, A={best[2]:.2f}, c={best[3]:.4f}, z0={best[4]:.3e}")


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    part_d()
