"""Certified TDMA (orthogonalization) upper bounds on E*(mu, k, eps).

Each user gets d private real dimensions (possible iff K d <= n, i.e. mu <= 1/d)
and uses a spherical code of M = 2^k codewords of energy A.  Random-coding
(codewords i.i.d. uniform on the sphere of radius sqrt(A) in R^d, decoder
argmax <c_m, Y>, which is ML for equal-energy codewords) gives the RCU bound

  Pe <= Q(sqrt A) + E[ G(X) ],   G(x) = min(1, (M-1)/2 * I_x(a, 1/2)),
  a = (d-1)/2,  X = S/(V^2+S),  V ~ N(sqrt A, 1),  S ~ chi^2_{d-1} indep.

[ (M-1)/2 I_{1-rho^2}(a,1/2) = (M-1) P[U_1 >= rho], U uniform on S^{d-1},
  rho = cos angle(c_1, Y) >= 0; the event V <= 0 is charged in full to
  Q(sqrt A); including it again in E[G(X)] only enlarges the bound. ]

1 - X = V^2/(V^2+S) is noncentral Beta(1/2, a; noncentrality A), so
  P[X > x] = sum_j Pois(j; A/2) I_{1-x}(1/2 + j, a).
We upper-bound it by truncating to j in [J0, J1] and adding the missing
Poisson mass (I <= 1).  Then, with 0 = x_0 < ... < x_N,
  E[G(X)] = int P[X > x] dG(x)
          <= sum_{i<N} P[X > x_i] (G(x_{i+1}) - G(x_i)) + P[X > x_N](1 - G(x_N)),
because P[X > x] is nonincreasing.  All quantities are Arb balls; the upper
endpoint of the final ball is reported.  A random code meeting the bound in
average implies a deterministic code with Pe <= bound, so for every mu <= 1/d,
E*(mu, k, eps) <= A/(2k) whenever the certified bound is <= eps.

Usage: PYTHONPATH=<python-flint 0.9> python tdma_certify.py
"""
from flint import arb, ctx
import math

SQ2 = None

def setprec(p):
    global SQ2
    ctx.prec = p
    SQ2 = arb(2).sqrt()

def Qf(x):
    return (arb(x) / SQ2).erfc() / 2

def G(x, a, Mm1):
    v = Mm1 / 2 * arb(x).beta_lower(a, arb(1) / 2, regularized=1)
    return v

def tail_X(x, A, a, J0, J1, w):
    """sum_{j=J0}^{J1} w_j I_y(j+1/2, a), y = 1-x, via the exact recurrence
    I_y(p+1, q) = I_y(p, q) - Gamma(p+q)/(Gamma(p+1)Gamma(q)) y^p (1-y)^q."""
    y = 1 - arb(x)
    half = arb(1) / 2
    p = arb(J0) + half
    I = y.beta_lower(p, a, regularized=1)
    c = ((p + a).lgamma() - (p + 1).lgamma() - a.lgamma() + p * y.log() + a * (1 - y).log()).exp()
    s = arb(0)
    for j in range(J0, J1 + 1):
        s += w[j - J0] * I
        I = I - c
        c = c * (p + a) / (p + 1) * y
        p = p + 1
    return s

def rcu_bound(k, d, A, N):
    M = 2 ** k
    Mm1 = arb(M) - 1
    a = arb(d - 1) / 2
    A = arb(A)
    lam = A / 2
    lf = float(lam.mid())
    J0 = max(0, int(lf - 10 * math.sqrt(lf)))
    J1 = int(lf + 10 * math.sqrt(lf)) + 1
    w = []
    for j in range(J0, J1 + 1):
        w.append((-lam + j * lam.log() - arb(j + 1).lgamma()).exp())
    missing = 1 - sum(w, arb(0))
    # grid: x_N = point where G reaches 1 (bisection), then step down with
    # x_{i-1} = x_i - (1/N)/G'(x_i); G' is increasing, so every increment of G
    # is <= 1/N.  Grid placement only affects tightness, never validity.
    lo, hi = 0.0, 1.0
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        if float(G(mid, a, Mm1).mid()) < 1:
            lo = mid
        else:
            hi = mid
    af = (d - 1) / 2.0
    lnc = math.log(float(Mm1.mid()) / 2) - (math.lgamma(af) + math.lgamma(0.5) - math.lgamma(af + 0.5))
    def dG(x):
        return math.exp(lnc + (af - 1) * math.log(x) - 0.5 * math.log1p(-x))
    xs = [hi]
    while len(xs) < 4 * N:
        x = xs[-1] - (1.0 / N) / dG(xs[-1])
        if x <= 0:
            break
        xs.append(x)
    xs.append(0.0)
    xs = sorted(set(xs))
    Gs = [arb(0)] + [G(x, a, Mm1) for x in xs[1:]]
    Gs = [arb(1) if g > 1 else g for g in Gs]
    total = arb(0)
    for i in range(len(xs) - 1):
        inc = Gs[i + 1] - Gs[i]
        if inc.upper() <= 0:
            continue
        P = arb(1) if xs[i] == 0.0 else tail_X(xs[i], A, a, J0, J1, w) + missing
        if not P.is_finite() or not (P < 1):
            P = arb(1)  # a probability; Arb may return nan for hard beta calls
        total += P * inc
    lastG = Gs[-1]
    if not (lastG >= 1):
        P = tail_X(xs[-1], A, a, J0, J1, w) + missing
        if not P.is_finite() or not (P < 1):
            P = arb(1)
        total += P * (1 - lastG)
    total += Qf(A.sqrt())
    return total.upper()

def search(k, d, eps, N_search=400, N_final=3000, prec=192):
    setprec(prec)
    lo, hi = 100.0, 1200.0
    for _ in range(18):
        mid = 0.5 * (lo + hi)
        if float(rcu_bound(k, d, mid, N_search)) > eps:
            lo = mid
        else:
            hi = mid
    # certify at a slightly larger energy using the fine grid
    A = hi * 1.0005
    b = rcu_bound(k, d, A, N_final)
    while not (b <= eps):
        A *= 1.0005
        b = rcu_bound(k, d, A, N_final)
    return A, b

if __name__ == "__main__":
    import sys
    k = 100
    eps = arb(sys.argv[1]) if len(sys.argv) > 1 else arb("0.05")
    ds = [int(t) for t in sys.argv[2].split(",")] if len(sys.argv) > 2 else [201, 501, 1001, 2001, 5001, 20001]
    for d in ds:
        A, b = search(k, d, eps)
        E = A / (2 * k)
        print(f"k={k} eps={eps.str(5)} d={d} (mu<=1/d={1/d:.3e}): certified Pe <= {b.str(8)} at A={A:.4f}; "
              f"E*(mu) <= {E:.6f} = {10*math.log10(E):.4f} dB", flush=True)
