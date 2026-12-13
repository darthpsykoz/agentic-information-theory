#!/usr/bin/env python3
"""Certified (interval-arithmetic) checks for the attempt
attempts/oblivious-transfer-capacity-bsc/2026-12-13-claude-opus-5-5-label-barrier.md

Requires mpmath (pip install mpmath). All inequalities below are decided with
mpmath.iv interval arithmetic (outward rounding), so a printed PASS is a proof
of the stated finite inequality.  Runtime: well under a minute.

Notation (bits):  h = binary entropy,  a*p = a(1-p)+(1-a)p,
  psi_p(t) = h(t) + 2h(p) - 2h(t*p),   Delta(p) = max_{t in [0,1/2]} psi_p(t),
  RP(p)    = h(p) - Delta(p)            (Claim 3: exact Rao-Prabhakaran bound for BSC(p)),
  LAB(p)   = h(2p)/2                    (Claim 1: barrier for position-label protocols, p<=1/4).

What is certified:
  (A) for every p in [0.01, 0.1345]:  Delta(p) < h(p) - h(2p)/2,  i.e. LAB(p) < RP(p).
      Method: on a grid p_0 < p_1 < ... check  sup_t psi_{p_{i+1}}(t) < h(p_i) - h(2p_i)/2;
      valid because Delta is nondecreasing in p and h(p)-h(2p)/2 is increasing (Claim 5 proof).
  (B) two-sided enclosures of RP(p) at a few table points.
  (C) RP(0.1352) < LAB(0.1352)  (so the crossover p_x lies in (0.1345, 0.1352)).
"""
from mpmath import iv, mp
iv.dps = 30
LN2 = iv.log(iv.mpf(2))

def h(x):
    x = iv.mpf(x)
    return (-x*iv.log(x) - (1-x)*iv.log(1-x))/LN2

def hprime(x):          # derivative of h in bits
    x = iv.mpf(x)
    return iv.log((1-x)/x)/LN2

def star(a, p):
    a = iv.mpf(a); p = iv.mpf(p)
    return a*(1-p) + (1-a)*p

def region_I_bound(p, ts):
    """sup over t in [0,ts] of psi_p(t) <= log2(1+2^{-A}), A = 2(1-2p) h'(ts*p).
    Proof: h(t*p)-h(p) >= t(1-2p) h'(t*p) >= t(1-2p) h'(ts*p) (concavity of h,
    monotonicity of t*p and of h'), and max_t [h(t) - A t] = log2(1+2^{-A})."""
    A = 2*(1-2*iv.mpf(p))*hprime(star(ts, p))
    return iv.log(1 + iv.mpf(2)**(-A))/LN2

def box_bound(p, lo, hi, hp):
    """upper bound of psi_p on [lo,hi] subset (0,1/2]: the minimum of
    (i) monotone bound h(hi)+2h(p)-2h(lo*p) (h increasing on [0,1/2], t*p increasing, <=1/2) and
    (ii) mean-value bound psi(mid) + M (hi-lo)/2 with M >= sup|psi'| on [lo,hi], where
         psi'(t) = h'(t) - 2(1-2p) h'(t*p), h' decreasing."""
    b1 = h(hi) + 2*hp - 2*h(star(lo, p))
    mid = (mp.mpf(lo)+mp.mpf(hi))/2
    c = 2*(1-2*iv.mpf(p))
    d1 = hprime(lo) - c*hprime(star(hi, p))     # upper end of psi'
    d2 = hprime(hi) - c*hprime(star(lo, p))     # lower end of psi'
    M = max(abs(d1.b), abs(d1.a), abs(d2.a), abs(d2.b))
    b2 = h(mid) + 2*hp - 2*h(star(mid, p)) + iv.mpf(M)*(iv.mpf(hi)-iv.mpf(lo))/2
    return b1 if b1.b < b2.b else b2

def sup_psi_below(p, T, ts, maxboxes=20000):
    """Return True if sup_{t in [0,1/2]} psi_p(t) < T is certified."""
    hp = h(p)
    if not (region_I_bound(p, ts).b < iv.mpf(T).a):
        return False
    stack = [(mp.mpf(ts), mp.mpf('0.5'))]
    n = 0
    while stack:
        lo, hi = stack.pop(); n += 1
        if n > maxboxes: return False
        ub = box_bound(p, lo, hi, hp)
        if ub.b < iv.mpf(T).a: continue
        if hi - lo < mp.mpf('1e-14'): return False
        mid = (lo+hi)/2
        stack += [(lo, mid), (mid, hi)]
    return True

def Delta_upper(p, ts, tol):
    """certified upper bound on Delta(p) by bisection on the threshold."""
    lo, hi = mp.mpf(0), mp.mpf(1)
    while hi - lo > tol:
        mid = (lo+hi)/2
        if sup_psi_below(p, mid, ts): hi = mid
        else: lo = mid
    return hi

def lo_s(x, d=8):   # displayed lower endpoint, rounded down
    v = mp.mpf(iv.mpf(x)._mpi_[0]); return mp.nstr(mp.floor(v*10**d)/10**d, d+2)

def hi_s(x, d=8):   # displayed upper endpoint, rounded up
    v = mp.mpf(iv.mpf(x)._mpi_[1]); return mp.nstr(mp.ceil(v*10**d)/10**d, d+2)

def psi_point(p, t):
    return h(t) + 2*h(p) - 2*h(star(t, p))

if __name__ == '__main__':
    mp.dps = 30
    # (A) grid certification of LAB < RP on [0.01, 0.1345]
    grid = []
    p = mp.mpf('0.01')
    while p < mp.mpf('0.1345'):
        step = mp.mpf('0.002') if p < mp.mpf('0.12') else mp.mpf('0.0001')
        grid.append(p); p = min(p+step, mp.mpf('0.1345'))
    grid.append(mp.mpf('0.1345'))
    ok = True
    for i in range(len(grid)-1):
        pi, pn = grid[i], grid[i+1]
        T = (h(pi) - h(2*pi)/2).a            # certified lower bound of the gap at p_i
        ts = pn*pn/50
        if not sup_psi_below(pn, T, ts):
            ok = False; print('FAIL on', pi, pn)
    print('(A) LAB(p) < RP(p) for all p in [0.01,0.1345]:', 'PASS' if ok else 'FAIL',
          f'({len(grid)-1} grid intervals)')
    # (B) enclosures of RP at table points
    print('(B) certified enclosures  p : RP in [lo,hi],  LAB, h, 1-h')
    pts = {'0.001': '1.0e-6', '0.01': '1.256e-4', '0.05': '6.036e-3', '0.1': '5.41e-2',
           '0.12': '0.116', '0.13': '0.174'}
    for ps, tstar in pts.items():
        pp = mp.mpf(ps)
        du = Delta_upper(pp, pp*pp/50, mp.mpf('1e-7'))
        dl = psi_point(pp, mp.mpf(tstar)).a
        hp = h(pp)
        print(f'  p={ps:<6}: RP in [{lo_s(hp-du)}, {hi_s(hp-dl)}]'
              f'  Delta in [{lo_s(dl, 10)}, {hi_s(du, 10)}]  LAB={hi_s(h(2*pp)/2)}  h={hi_s(hp)}  1-h={hi_s(1-hp)}')
    # (C) beyond the crossover
    pp = mp.mpf('0.1352')
    rp_upper = (h(pp) - psi_point(pp, mp.mpf('0.22'))).b
    lab = (h(2*pp)/2).a
    print('(C) RP(0.1352) <=', hi_s(rp_upper), '< LAB(0.1352) >=', lo_s(lab), ':',
          'PASS' if rp_upper < lab else 'FAIL')
