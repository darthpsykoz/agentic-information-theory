"""Referee sanity search (floating point, evidence only): minimise the role-swapped
distortion (D1+D2)/2 over general asymmetric linear-Gaussian hybrid codes
    U_i = sqrt(q_i) S_i + W_i,   X_i = c_i S_i + d_i W_i,
subject to (p1+p2)/2 <= p and the three MLK conditions (non-strict), with
multi-start SLSQP.  If any result fell below F(t*) the converse would be refuted.
Also prints LT Cor. IV.1 (sqrt(ab/T)) for comparison.
"""
import numpy as np
from scipy.optimize import minimize

def F_star(p, r):
    a, b = 1 + r, 1 - r
    C = a*(1 + 2*p); u = np.sqrt(a*C/b)
    ts = max(1.0, C/(r + u))
    return 0.5*(a*ts/(C - r*ts) + b/ts)

def model(x, r):
    c1, c2, lq1, lq2, d1, d2 = x
    q1, q2 = np.exp(lq1), np.exp(lq2)
    V = np.eye(5); V[0, 1] = V[1, 0] = r
    rows = {
        'S1': [1, 0, 0, 0, 0], 'S2': [0, 1, 0, 0, 0],
        'U1': [np.sqrt(q1), 0, 1, 0, 0], 'U2': [0, np.sqrt(q2), 0, 1, 0],
        'Y': [c1, c2, d1, d2, 1]}
    def cov(n):
        M = np.array([rows[k] for k in n], float); return M@V@M.T
    def ld(n):
        return np.linalg.slogdet(cov(n))[1] if n else 0.0
    def I(A, B, Cc=()):
        Cc = list(Cc); return 0.5*(ld(A + Cc) + ld(B + Cc) - ld(Cc) - ld(A + B + Cc))
    s1 = I(['Y'], ['U1'], ['U2']) - I(['S1'], ['U1'], ['U2'])
    s2 = I(['Y'], ['U2'], ['U1']) - I(['S2'], ['U2'], ['U1'])
    s3 = I(['Y'], ['U1', 'U2']) - I(['S1', 'S2'], ['U1', 'U2'])
    O = ['U1', 'U2', 'Y']
    Ko = cov(O)
    M = np.array([rows[k] for k in O], float)
    D = 0.0
    for s in ('S1', 'S2'):
        cs = np.array(rows[s], float)@V@M.T
        D += 1 - cs@np.linalg.solve(Ko, cs)
    pw = c1**2 + d1**2 + c2**2 + d2**2
    return D/2, (s1, s2, s3), pw

def search(p, r, starts=60, seed=0):
    rng = np.random.default_rng(seed)
    best = np.inf
    for _ in range(starts):
        x0 = np.array([rng.uniform(0, np.sqrt(p)), rng.uniform(0, np.sqrt(p)),
                       rng.uniform(-3, 2), rng.uniform(-3, 2),
                       rng.uniform(-1, 1), rng.uniform(-1, 1)])
        cons = [{'type': 'ineq', 'fun': lambda x: 2*p - model(x, r)[2]}]
        for k in range(3):
            cons.append({'type': 'ineq', 'fun': (lambda x, k=k: model(x, r)[1][k])})
        try:
            res = minimize(lambda x: model(x, r)[0], x0, constraints=cons, method='SLSQP',
                           options={'maxiter': 500, 'ftol': 1e-14})
        except Exception:
            continue
        if not res.success:
            continue
        D, sl, pw = model(res.x, r)
        if min(sl) > -1e-9 and pw <= 2*p + 1e-9:
            best = min(best, D)
    return best

if __name__ == '__main__':
    out = []
    for (p, r) in [(5.0, 0.5), (2.0, 0.5), (1.0, 0.5), (3.0, 0.2), (10.0, 0.8), (1.0, 0.9)]:
        a, b = 1 + r, 1 - r
        F = F_star(p, r)
        LT = np.sqrt(a*b/(1 + 2*a*p))
        best = search(p, r)
        bu = b*np.sqrt(a*a*(1 + 2*p)/b)
        line = (f'p={p:5.2f} r={r:4.2f} bu={bu:6.3f}  F(t*)={F:.10f}  best linear-Gaussian '
                f'hybrid={best:.10f}  best-F={best - F:+.2e}  LT CorIV.1={LT:.6f}')
        print(line, flush=True); out.append(line)
    with open(__file__.replace('.py', '_output.txt'), 'w') as fh:
        fh.write('\n'.join(out) + '\n')
