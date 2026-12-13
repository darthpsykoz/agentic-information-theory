"""For every 1-perfect parameter set (q not a prime power, 6 <= q <= QMAX, n <= NMAX) passing
sphere packing and Lloyd, report: HR-excluded, or 'relaxation feasible' with the certificate used
at each prime (symmetric phi, or two-block psi from topblock.py), or 'uncertified'.
Usage: python3 certify_all.py QMAX NMAX"""
import sys
from scan import factor, sym_ok
from topblock import solve, verify, vp

QMAX, NMAX = int(sys.argv[1]), int(sys.argv[2])
cnt = {'adm': 0, 'hr': 0, 'feas': 0, 'unc': []}
for q in range(6, QMAX+1):
    f = factor(q)
    if len(f) < 2: continue
    for n in range(2, NMAX+1):
        V = 1 + n*(q-1)
        if V % q or pow(q, n, V): continue
        x = V // q; cnt['adm'] += 1
        if pow(q, n-x+1, V):
            cnt['hr'] += 1; print(q, n, x, V, 'HR-excluded'); continue
        certs = []
        for p, e in f.items():
            if sym_ok(n, x, p, e): certs.append(f'{p}:sym'); continue
            found = None
            for L in (12, 16, 20):
                if L > x - 1: break
                for a in range(1, 41):
                    (v, psi), A, _ = solve(n, x, p, e, L, [a, n-a])
                    if v <= e*L - vp(x, p):
                        mod = p**(e*L + 64)
                        psi = [c if c <= mod//2 else c - mod for c in psi]
                        assert verify(n, x, p, e, L, [a, n-a], psi, A)
                        found = (L, a); break
                if found: break
            certs.append(f'{p}:block(L={found[0]},a={found[1]})' if found else f'{p}:NONE')
        if any(c.endswith('NONE') for c in certs):
            cnt['unc'].append((q, n)); tag = 'UNCERTIFIED'
        else:
            cnt['feas'] += 1; tag = 'relaxation feasible'
        print(q, n, x, V, tag, ' '.join(certs), flush=True)
print('admissible', cnt['adm'], 'HR-excluded', cnt['hr'], 'feasible', cnt['feas'], 'uncertified', cnt['unc'])
