import sys
import numpy as np
from math import comb as C
from scipy.optimize import linprog
A = 249849; E = 2310*A
D0 = 2**35 - sum(C(72, j) for j in (1, 3, 5, 7)); L0 = C(72, 7)
L1 = A*C(16, 7); L2 = 8*E
D1 = C(72, 9) - L1; D2 = 56*A*C(16, 8) - L2
T3 = 560*E
base = 7569175455000
U6 = 11*28*E + 91*(A*(34496+28*2310) - 24*A*C(16, 6) + 156*C(72, 6))
def ff(a, k):
    r = 1
    for i in range(k): r *= (a-i)
    return r
Dmax = int(sys.argv[1]) if len(sys.argv) > 1 else 73
Lmax = int(sys.argv[2]) if len(sys.argv) > 2 else 65
use_U6 = (sys.argv[3] == '1') if len(sys.argv) > 3 else True
da = range(Dmax+1); la = range(Lmax+1)
nD, nL = len(da), len(la)
U = 1e6         # coset counts in millions
nv = nD+nL+1; i8 = nD+nL   # N8 in units of E
def row(fd, fl, n8=0.0):
    c = np.zeros(nv)
    c[:nD] = [fd(a)*U for a in da]; c[nD:nD+nL] = [fl(a)*U for a in la]; c[i8] = n8*E
    return c
eqs = []
for k, Dk in ((0, D0), (1, D1), (2, D2)):
    eqs.append((row(lambda a: ff(a, k), lambda a: 0), Dk))
for k, Lk in ((0, L0), (1, L1), (2, L2)):
    eqs.append((row(lambda a: 0, lambda a: ff(a, k)), Lk))
eqs.append((row(lambda a: ff(a, 3), lambda a: ff(a, 3)), T3))
ubs = []
# N7 = L3 - 8 N8 >= 0
ubs.append((row(lambda a: 0, lambda a: -ff(a, 3), 8), 0))
# N6 = (DL4 - 28 N7 - 40 N8)/8 >= 0  <=>  -DL4 + 28 L3 - 224 N8 + 40 N8 <= 0
ubs.append((row(lambda a: -ff(a, 4), lambda a: -ff(a, 4) + 28*ff(a, 3), -184), 0))
# N6 + 7N7 + 28N8 <= U6 ; N6+7N7+28N8 = DL4/8 + 3.5 L3 - 5 N8
if use_U6:
    ubs.append((row(lambda a: ff(a, 4)/8, lambda a: ff(a, 4)/8 + 3.5*ff(a, 3), -5), U6))
bounds = [(0, None)]*(nD+nL) + [(0, 4)]
def norm(lst):
    M = np.array([r for r, _ in lst]); b = np.array([float(v) for _, v in lst])
    s = np.abs(M).max(axis=1); return M/s[:, None], b/s
Aeq, beq = norm(eqs); Aub, bub = norm(ubs)
obj = row(lambda a: ff(a, 4)/8, lambda a: ff(a, 4)/8 + 3.5*ff(a, 3)) / E   # T4 - base, in units of E
W = lambda t: (256*t-715)**4
for sgn, nm in ((1, 'min'), (-1, 'max')):
    r = linprog(sgn*obj, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=bounds, method='highs',
                options=dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10))
    if r.status != 0:
        print(nm, r.message); continue
    x = r.x; d = x[:nD]*U; l = x[nD:nD+nL]*U
    tot = sum(C(72, j)*W(k) for j, k in ((1, 545), (3, 154), (5, 38))) + sum(W(a)*d[a] for a in da) + sum(W(a+7)*l[a] for a in la)
    print(nm, 'excess/E', sgn*r.fun, 'T4', base + sgn*r.fun*E, 'direct', tot/2**35 - A*A, 'N8/E', x[i8])
    print('   D supp', [(a, round(d[a])) for a in da if d[a] > 1], 'L supp', [(a, round(l[a])) for a in la if l[a] > 1])
print('codex', 7629528979440, 7861612716144)
