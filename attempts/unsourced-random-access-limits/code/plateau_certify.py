"""Certified (Arb ball arithmetic) enclosures for the many-user Gaussian MAC
plateau at payload k bits, per-user error eps.

Quantities (real AWGN, unit noise variance, A = codeword energy = nP,
Eb/N0 = A/(2k)):

  Pc_orth(a) = E[ Phi(Z + sqrt(a))^(M-1) ],  Z ~ N(0,1)
      = success probability of M-ary orthogonal signalling with energy a
        (optimal ML decoder).  The regular simplex of circumradius sqrt(A)
        has success Pc_orth(A*M/(M-1)).
  A0     : Pc_orth(A0*M/(M-1)) = 1 - eps   (simplex plateau energy)
  A_PPV  : (Qinv(1/M) + Qinv(eps))^2      (meta-converse, Polyanskiy-Poor-Verdu)
  Fano   : mu*R(eps) <= (1/2) ln(1 + 2 mu k E),
           R(eps) = ln M - eps ln(M-1) - h(eps)  (nats)
  mu_x   : density where the Fano branch equals the plateau E0.

Rigor: Pc is computed with Arb's rigorous integrator on [-9,9] plus an
explicit tail bound (see pc_bounds); all arithmetic is ball arithmetic and
we use the lower (upper) endpoint of each ball for lower (upper) bounds.  Pc_orth is strictly
increasing in a, so certified Pc_up(a_lo) < 1-eps < Pc_lo(a_hi) brackets A0.

Usage:  PYTHONPATH=<dir with python-flint 0.9> python plateau_certify.py
"""
from flint import arb, acb, ctx
import math, sys

ctx.prec = 320
SQ2 = arb(2).sqrt()

def Q(x):
    return (arb(x) / SQ2).erfc() / 2

def Phi(x):
    return 1 - Q(x)

def pc_bounds(a, M, N=None):
    """Certified [lower, upper] bound on Pc_orth(a).

    Pc = int phi(z) Phi(z+sqrt a)^(M-1) dz.  On [-9, 9] the integral is
    computed by Arb's rigorous adaptive integrator (acb.integral, analytic
    integrand; the branch of log is certified by checking Re Phi > 0 on
    every complex ball).  The two tails contribute a value in
    [0, Phi(-9) + Q(9)], which is added to the upper bound.
    """
    sa = arb(a).sqrt()
    Mm1 = arb(M) - 1
    c = 1 / (2 * arb.pi()).sqrt()
    def f(z, analytic):
        v = (-(z + sa) / SQ2).erfc() / 2
        if analytic and not (v.real > 0):
            return acb(arb('nan'))
        return c * (-z * z / 2).exp() * (Mm1 * v.log()).exp()
    I = acb.integral(f, -9, 9, rel_tol=arb(2) ** -80).real
    tail = Phi(arb(-9)) + Q(arb(9))
    return I.lower(), (I + tail).upper()

def lower_end(x):  # arb -> python float rounded down (safe)
    return float(x.lower()) if hasattr(x, 'lower') else float(x)

def bracket_A0(k, eps, rel=2e-7, N=18000):
    M = 2 ** k
    fac = arb(M) / (arb(M) - 1)
    # float search for the centre using a coarse version
    lo_a, hi_a = 1.0, 2000.0
    target = 1 - eps
    for _ in range(60):
        mid = 0.5 * (lo_a + hi_a)
        l, u = pc_bounds(arb(mid) * fac, M, N=None)
        c = 0.5 * (float(l.mid()) + float(u.mid()))
        if c < target: lo_a = mid
        else: hi_a = mid
    A = 0.5 * (lo_a + hi_a)
    Alo, Ahi = A * (1 - rel), A * (1 + rel)
    l1, u1 = pc_bounds(arb(Alo) * fac, M, N=N)
    l2, u2 = pc_bounds(arb(Ahi) * fac, M, N=N)
    ok = (u1 < target) and (l2 > target)
    return Alo, Ahi, ok, (l1, u1, l2, u2)

def qinv(p):
    # Qinv(p) = sqrt(2) erfcinv(2p)
    return SQ2 * (arb(2) * arb(p)).erfcinv()

def h_nats(e):
    e = arb(e)
    return -(e * e.log() + (1 - e) * (1 - e).log())

def dB(x):
    return 10 * math.log10(x)

def main():
    for (k, eps_s) in [(100, "0.05"), (100, "0.001")]:
        eps = arb(eps_s)
        M = 2 ** k
        Alo, Ahi, ok, raw = bracket_A0(k, eps)
        print(f"k={k} eps={eps_s}: A0 in [{Alo:.9f}, {Ahi:.9f}] certified={ok}")
        print(f"   Pc bounds at A_lo: {raw[0]} .. {raw[1]}")
        print(f"   Pc bounds at A_hi: {raw[2]} .. {raw[3]}")
        E0lo, E0hi = Alo / (2 * k), Ahi / (2 * k)
        print(f"   E0 = Eb/N0 in [{E0lo:.9f}, {E0hi:.9f}]  = [{dB(E0lo):.6f}, {dB(E0hi):.6f}] dB")
        sA = qinv(arb(1) / M) + qinv(eps)
        Appv = sA * sA
        print(f"   A_PPV = {Appv.str(10)}  ->  Eb/N0 >= {(Appv/(2*k)).str(10)} = {dB(float((Appv/(2*k)).mid())):.4f} dB")
        # Fano crossing: mu R = 1/2 ln(1 + 2 mu k E0); solve f(mu)=0, f concave, f(0)=0
        R = arb(M).log() - eps * (arb(M) - 1).log() - h_nats(eps)
        print(f"   R(eps) = {R.str(12)} nats")
        def f(mu, A):  # positive => Fano branch below plateau (not binding)
            mu = arb(mu)
            return (1 + mu * arb(A)).log() / 2 - mu * R
        # Fano binding iff f(mu, A0) < 0.  find mu_x for A=Alo and A=Ahi
        for A in (Alo, Ahi):
            lo, hi = 1e-6, 1.0
            for _ in range(80):
                mid = 0.5 * (lo + hi)
                if f(mid, A) > 0: lo = mid
                else: hi = mid
            print(f"   A={A:.6f}: mu_x in [{lo:.8f}, {hi:.8f}]  (f(lo)>0: {f(lo,A)>0}, f(hi)<0: {f(hi,A)<0})")
        print(f"   one-estimate threshold 1/(M-1) = {1/(2.0**k-1):.4e}")

if __name__ == "__main__":
    main()
