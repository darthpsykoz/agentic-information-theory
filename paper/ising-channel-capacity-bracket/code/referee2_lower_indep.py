# Independent float evaluation of H(Y_{k+1}|Y_2^k,S_1) - P(flip) for a stationary order-mu chain.
# State-space forward recursion over (S_t) with output-prefix probabilities kept per initial context.
import sys, numpy as np
K = np.load(sys.argv[1]); mu = int(sys.argv[2]); k = int(sys.argv[3])
D = 2**24; a = np.round(K*D); print("already on 2^-24 grid:", np.all(a == K*D), "min/max K:", K.min(), K.max())
K = a/D; n = 2**mu
T = np.zeros((n, n))
for s in range(n):
    T[s, ((s<<1)|1) % n] += K[s]; T[s, (s<<1) % n] += 1-K[s]
# stationary via power + solve
A = T.T - np.eye(n); A[-1] = 1; rhs = np.zeros(n); rhs[-1] = 1; pi = np.linalg.solve(A, rhs)
pf = sum(pi[s]*(K[s] if s % 2 == 0 else 1-K[s]) for s in range(n))
def Hcond_given_s1(s1):
    # alpha[y_prefix, state] probabilities
    al = np.zeros((1, n)); al[0, s1] = 1.0
    Hs = []
    for t in range(k):
        new = np.zeros((al.shape[0]*2, n))
        for s in range(n):
            col = al[:, s]
            if not col.any(): continue
            for b, p in ((1, K[s]), (0, 1-K[s])):
                if p == 0: continue
                s2 = ((s<<1)|b) % n
                if (s & 1) == b: new[b::2, s2] += p*col
                else: new[0::2, s2] += 0.5*p*col; new[1::2, s2] += 0.5*p*col
        al = new
        if t >= k-2:
            pm = al.sum(1); pm = pm[pm > 0]; Hs.append(-(pm*np.log2(pm)).sum())
    return Hs[1]-Hs[0]
tot = sum(pi[s]*Hcond_given_s1(s) for s in range(n) if pi[s] > 0)
print(f"mu={mu} k={k}: pf={pf:.12f}  Birch lower (float) = {tot-pf:.10f}")
