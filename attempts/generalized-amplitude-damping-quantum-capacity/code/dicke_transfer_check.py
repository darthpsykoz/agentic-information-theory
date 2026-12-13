"""Sanity check of the Dicke/LAN correspondence GADC_{g,p} -> thermal attenuator E_{T,N},
T=(1-g)/(1-2gp), N=p/(1-2p).

Input: R-purified state sqrt(1-w)|0>_R|D_0^n> + sqrt(w)|1>_R|D_1^n> (D_1 = W state).
Qubit side: exact coherent information of GADC^{otimes n} (n <= 11).
Bosonic side: same input on Fock levels {0,1}, channel Amp_G o Loss_tau,
tau=(1-g)/(1-gp), G=(1-gp)/(1-2gp), Fock cutoff 60.
Also prints the coherent information for the naive identification
(transmissivity 1-g, same N) to show it is NOT the limit.
Exact parameters: (g,p,w) as in the __main__ block. Run: python3 dicke_transfer_check.py
"""
import numpy as np
from math import comb

def H(rho):
    ev = np.linalg.eigvalsh((rho+rho.conj().T)/2)
    ev = ev[ev > 1e-14]
    return float(-(ev*np.log2(ev)).sum())

def gadc_kraus(g, p):
    return [np.sqrt(1-p)*np.array([[1,0],[0,np.sqrt(1-g)]]),
            np.sqrt((1-p)*g)*np.array([[0,1],[0,0]]),
            np.sqrt(p)*np.array([[np.sqrt(1-g),0],[0,1]]),
            np.sqrt(p*g)*np.array([[0,0],[1,0]])]

def apply_on_qubit(rho, Ks, k, nq):
    # rho on nq qubits (qubit 0 = reference); apply channel to qubit k
    d = 2**nq
    r = rho.reshape([2]*(2*nq))
    out = np.zeros_like(r)
    for K in Ks:
        t = np.tensordot(K, r, axes=([1],[k]))
        t = np.moveaxis(t, 0, k)
        t = np.tensordot(t, K.conj(), axes=([nq+k],[1]))
        t = np.moveaxis(t, -1, nq+k)
        out += t
    return out.reshape(d, d)

def qubit_side(g, p, w, n):
    nq = n+1
    psi = np.zeros(2**nq)
    # basis index: bit for qubit j is (idx >> (nq-1-j)) & 1 ; qubit 0 = R ; 0 = ground |0>
    # GADC convention: |0> is the ground/decay target (K1 = sqrt(g(1-p))|0><1|)
    psi[0] = np.sqrt(1-w)                       # |0>_R |0...0>
    for j in range(1, nq):
        idx = (1 << (nq-1)) | (1 << (nq-1-j))  # |1>_R, excitation on qubit j
        psi[idx] = np.sqrt(w/n)
    rho = np.outer(psi, psi)
    Ks = gadc_kraus(g, p)
    for k in range(1, nq):
        rho = apply_on_qubit(rho, Ks, k, nq)
    rB = rho.reshape(2, 2**n, 2, 2**n).trace(axis1=0, axis2=2)
    return H(rB) - H(rho)

def destroy(L):
    return np.diag(np.sqrt(np.arange(1, L)), 1)

def loss_kraus(tau, L):
    Ks = []
    for k in range(L):
        K = np.zeros((L, L))
        for m in range(k, L):
            K[m-k, m] = np.sqrt(comb(m, k)*tau**(m-k)*(1-tau)**k)
        Ks.append(K)
    return Ks

def amp_kraus(G, L):
    Ks = []
    for k in range(L):
        K = np.zeros((L, L))
        for m in range(L-k):
            K[m+k, m] = np.sqrt(comb(m+k, k)*(1/G)**(m+1)*(1-1/G)**k)
        Ks.append(K)
    return Ks

def boson_side(tau, G, w, L=60):
    psi = np.zeros(2*L)
    psi[0] = np.sqrt(1-w)          # |0>_R |0>
    psi[L+1] = np.sqrt(w)          # |1>_R |1>
    rho = np.outer(psi, psi)
    def apply(rho, Ks):
        out = np.zeros_like(rho)
        for K in Ks:
            KK = np.kron(np.eye(2), K)
            out += KK@rho@KK.T
        return out
    rho = apply(rho, loss_kraus(tau, L))
    rho = apply(rho, amp_kraus(G, L))
    tr = np.trace(rho)
    rB = rho.reshape(2, L, 2, L).trace(axis1=0, axis2=2)
    return H(rB) - H(rho), tr

if __name__ == '__main__':
    for (g, p, w) in [(0.30, 0.20, 0.5), (0.15, 0.30, 0.4)]:
        c = g*p
        tau, G = (1-g)/(1-c), (1-c)/(1-2*c)
        T, N = tau*G, p/(1-2*p)
        ib, tr = boson_side(tau, G, w)
        # naive identification: thermal attenuator with transmissivity 1-g, same N
        Tn = 1-g; Gn = 1 + (1-Tn)*N; taun = Tn/Gn
        ibn, _ = boson_side(taun, Gn, w)
        print(f"g={g} p={p} w={w}: T={T:.5f} N={N:.5f}  bosonic Ic={ib:.6f} (trace kept {tr:.8f}); naive Ic={ibn:.6f}")
        for n in range(1, 12):
            print(f"   n={n:2d} qubit Ic={qubit_side(g, p, w, n):.6f}")
