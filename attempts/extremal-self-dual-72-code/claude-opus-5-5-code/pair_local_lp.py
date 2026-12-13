import numpy as np
from math import comb as C
from scipy.optimize import linprog
B = 249849
lam = [B*C(16, s)//C(72, s) for s in range(6)]
ok = set(range(0, 9, 2))
pats = []
for p in range(9):
    for u in range(9):
        for v in range(9):
            o = 16-p-u-v
            if o < 0 or o > 48: continue
            if p+u in ok and p+v in ok and u+v in ok:
                pats.append((p, u, v, o))
fixed = [(8, 8, 0, 0), (8, 0, 8, 0), (0, 8, 8, 0)]
rows = [(a, b, c, d) for a in range(6) for b in range(6) for c in range(6) for d in range(6) if a+b+c+d <= 5]
def val(pat, r):
    return C(pat[0], r[0])*C(pat[1], r[1])*C(pat[2], r[2])*C(pat[3], r[3])
Aeq = np.array([[val(pt, r) for pt in pats] for r in rows], dtype=float)
beq = np.array([lam[sum(r)]*C(8, r[0])*C(8, r[1])*C(8, r[2])*C(48, r[3]) - sum(val(f, r) for f in fixed) for r in rows], dtype=float)
sc = np.abs(Aeq).max(axis=1); sc[sc == 0] = 1
Aeq /= sc[:, None]; beq /= sc
print(len(pats), 'patterns', len(rows), 'rows')
w = {6: 1, 7: 7, 8: 33}
cobj = np.zeros(len(pats))
for t, k in w.items():
    cobj[pats.index((t, 8-t, 8-t, t))] = k
for sign, name in ((-1, 'max'), (1, 'min')):
    res = linprog(sign*cobj, A_eq=Aeq, b_eq=beq, bounds=(0, None), method='highs')
    print(name, res.status, sign*res.fun if res.status == 0 else res.message)
    if res.status == 0:
        for t in range(4, 9):
            print('  tau', t, res.x[pats.index((t, 8-t, 8-t, t))])
# individual tau ranges
for t in range(4, 9):
    c = np.zeros(len(pats)); c[pats.index((t, 8-t, 8-t, t))] = 1
    lo = linprog(c, A_eq=Aeq, b_eq=beq, bounds=(0, None), method='highs')
    hi = linprog(-c, A_eq=Aeq, b_eq=beq, bounds=(0, None), method='highs')
    print('tau', t, lo.fun, -hi.fun)
ub = [None]*len(pats)
bnds = [(0, None)]*len(pats)
bnds[pats.index((8,0,0,8))] = (0, 4)
res = linprog(-cobj, A_eq=Aeq, b_eq=beq, bounds=bnds, method='highs')
print('max with tau8<=4', -res.fun, [round(res.x[pats.index((t,8-t,8-t,t))],3) for t in range(4,9)])
# add degree-6..12 inequalities: number of blocks through any s-set <= M[s]
M = {6: 78, 7: 65, 8: 6, 9: 1, 10: 1, 11: 1, 12: 1}
Aub=[]; bub=[]
for s, m in M.items():
    for a in range(min(s,8)+1):
        for b in range(min(s-a,8)+1):
            for c in range(min(s-a-b,8)+1):
                d = s-a-b-c
                if d > 48: continue
                r = (a,b,c,d)
                row = [val(pt, r) for pt in pats]
                rhs = m*C(8,a)*C(8,b)*C(8,c)*C(48,d) - sum(val(f, r) for f in fixed)
                sc_ = max(max(row),1)
                Aub.append([x/sc_ for x in row]); bub.append(rhs/sc_)
Aub=np.array(Aub,dtype=float); bub=np.array(bub,dtype=float)
for bd in ((0,None),(0,4)):
    bnds = [(0, None)]*len(pats); bnds[pats.index((8,0,0,8))] = bd
    res = linprog(-cobj, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=bnds, method='highs')
    print('with deg6-12 ineq, tau8 bound', bd, res.status, -res.fun, [round(res.x[pats.index((t,8-t,8-t,t))],3) for t in range(4,9)])
