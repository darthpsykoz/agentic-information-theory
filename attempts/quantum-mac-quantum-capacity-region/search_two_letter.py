"""Search for two-letter superadditivity of the rate triple of degradable QMACs.

For a weight w >= 0 we compare g1(w) = max w.(F1,F2,F12) over one-use product inputs
with g2(w)/2, the same maximum over two-use inputs rho1^(2) (x) rho2^(2) where each sender
may entangle its two uses.  g2(w)/2 > g1(w) for some w would show that the two-letter
triple lies outside the convex hull of one-letter triples (minus the orthant).

Usage: python3 search_two_letter.py SEED NCHANNELS
Families (all degradable, two qubit senders):
  had4 : Hadamard QMAC, orthonormal measurement basis of C^4, qubit environment states
  had6 : Hadamard QMAC, 6-outcome rank-one POVM on C^4, qutrit environment states
  adU  : (AD_g1 (x) AD_g2) o U, U Haar on C^4, g1,g2 in [0, 1/2]
  adph : (AD_g (x) Deph_p) o U
"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from qmac_triples import iso_from_kraus_env, opt_w

seed = int(sys.argv[1]); nch = int(sys.argv[2])
rng = np.random.default_rng(seed)


def haar(d):
    Z = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    Q, R = np.linalg.qr(Z)
    return Q * (np.diag(R) / abs(np.diag(R)))


def randpsi(d):
    v = rng.normal(size=d) + 1j * rng.normal(size=d)
    return v / np.linalg.norm(v)


def ad_kraus(g):
    return [np.array([[1, 0], [0, np.sqrt(1 - g)]]), np.array([[0, np.sqrt(g)], [0, 0]])]


def deph_kraus(p):
    return [np.sqrt(1 - p) * np.eye(2), np.sqrt(p) * np.diag([1, -1])]


def iso_from_kraus(Ks, U):
    """V[b, e, a] = (K_e U)[b, a]."""
    return np.array([K @ U for K in Ks]).transpose(1, 0, 2)


def make(fam):
    if fam == 'had4':
        return iso_from_kraus_env(haar(4), [randpsi(2) for _ in range(4)])
    if fam == 'had6':
        W = haar(6)[:, :4]          # isometry C^4 -> C^6
        M = W.conj().T              # columns m_k = W^dag e_k
        return iso_from_kraus_env(M, [randpsi(3) for _ in range(6)])
    U = haar(4)
    if fam == 'adU':
        K1, K2 = ad_kraus(rng.uniform(0, .5)), ad_kraus(rng.uniform(0, .5))
    else:
        K1, K2 = ad_kraus(rng.uniform(0, .5)), deph_kraus(rng.uniform(0, 1))
    Ks = [np.kron(a, b) for a in K1 for b in K2]
    return iso_from_kraus(Ks, U)


ws = [np.array(w, float) for w in [(1, 0, 0), (0, 1, 0), (1, 1, 0), (1, 0, 1), (2, 1, 0), (1, 2, 0), (1, 1, 1)]]
ws += [rng.dirichlet([1, 1, 1]) for _ in range(3)]
worst = 0
for c in range(nch):
    for fam in ['had4', 'had6', 'adU', 'adph']:
        V = make(fam)
        # degradability check is by construction; check isometry
        assert np.allclose(np.einsum('bea,bec->ac', V.conj(), V), np.eye(4))
        for w in ws:
            g1, T1, a1, a2 = opt_w(V, w, 2, 2, 1, restarts=12, rng=rng)
            g2, T2, r1, r2 = opt_w(V, w, 2, 2, 2, restarts=4, rng=rng)
            gap = g2 / 2 - g1
            worst = max(worst, gap)
            flag = ' <<<' if gap > 1e-5 else ''
            print(f'{c} {fam} w={np.round(w,3)} g1={g1:.6f} g2/2={g2/2:.6f} gap={gap:.2e}{flag}', flush=True)
print('max gap', worst)
