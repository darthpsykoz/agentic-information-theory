"""Second, independently written certification of Proposition 3 and of kappa.

Written without reference to poisson_certify.py.  It uses python-flint (Arb
midpoint-radius ball arithmetic, 256 bits) instead of mpmath.iv, and different
verification schemes:
  * G_f >= 0: (0,0.6] via G_f/k_1 with e^x E_1(x) decreasing; [0.6,120] via
    adaptive order-2 Taylor cells with a rigorous ball bound on |G_f'''|, plus
    one convex cell centred at each numerically located local minimum;
    [120,400] by cells; x >= 400 by dominance of the leading coefficient f_68;
  * sum_s (d_s - q_s): tail s > 8000 from explicit second-order envelopes
    e_s/c_s = -1/(24s) + (1/72-1/128)/s^2 + theta/s^3, theta in [-0.00633, 0.0118]
    (derived from (12) with e^{-a} in [1-a+a^2/2-a^3/6, 1-a+a^2/2]);
  * F(sigma_up): exact positive recurrences for Gamma(s+1/2,T)/s! and k_s(x_i);
  * u_0 minimised by bisection; tail |g_s| (s > 68) bounded by
    max(ln(e-1+B/d_s), (s-1)ln20 + ln25 + ln s!).
It reads only the witness numbers (decimal strings -> exact rationals).
Soundness smoke test: flipping the sign of the 1e-11 dual shift makes the
centred cell at x ~ 2.4424 fail, as it must.
Usage: python3 -I independent_certify_arb.py witness_m68_K14.json   (~1 s)
"""
import json, sys, time
from fractions import Fraction
from flint import arb, arb_poly, ctx, fmpq

ctx.prec = 256
T0 = time.time()

def Q(s):  # exact decimal string -> fmpq
    fr = Fraction(s)
    return fmpq(fr.numerator, fr.denominator)

W = json.load(open(sys.argv[1]))
m = W["dual_m"]
shift = Q(W["dual_shift"])
f = [Q(W["dual_f"][0])] + [Q(t) + shift for t in W["dual_f"][1:]]
assert f[0] == 0 and len(f) == m + 1

E = arb.const_e()
PI = arb.pi()
GAM = arb.const_euler()
c = 1 / (2 * PI * E).sqrt()          # (2 pi e)^{-1/2}

def ball(lo, hi):
    return arb(lo).union(arb(hi))

# ---------------------------------------------------------------- d_s, q_s
N = 8000
d = [arb(1)]
q = [1 / (2 * E).sqrt()]
H = arb(0)          # H_{s-1}
lfac = arb(0)
for s in range(1, N + 1):
    if s >= 2:
        H += arb(1) / (s - 1)
    lfac += arb(s).log()
    d.append((s * H - (1 + GAM) * s - lfac).exp())
    q.append(q[-1] * fmpq(2 * s - 1, 2 * s))

# ---------------------------------------------------------------- A: sum e_s
def tail_pow(N, p):
    """enclosure of sum_{s>N} s^{-p} (convex decreasing): [trapezoid, midpoint]."""
    p = arb(p)
    lo = (arb(N + 1)) ** (1 - p) / (p - 1) + arb(N + 1) ** (-p) / 2
    hi = (arb(N) + arb(1) / 2) ** (1 - p) / (p - 1)
    return lo, hi

S_head = sum((d[s] - q[s] for s in range(N + 1)), arb(0))
K2 = arb(1) / 72 - arb(1) / 128
t32 = tail_pow(N, fmpq(3, 2)); t52 = tail_pow(N, fmpq(5, 2)); t72 = tail_pow(N, fmpq(7, 2))
th_lo = -(arb(1) / 1296 + arb(1) / 180)
th_hi = arb(1) / 90 + arb(1) / 2880 + arb(1) / 3000
tail_lo = c * (-t32[1] / 24 + K2 * t52[0] + th_lo * t72[1])
tail_hi = c * (-t32[0] / 24 + K2 * t52[1] + th_hi * t72[1])
SIGE = ball((S_head + tail_lo).lower(), (S_head + tail_hi).upper())
print("sum e_s   ", SIGE.lower(), SIGE.upper(), "  t=%.1fs" % (time.time() - T0))

# ---------------------------------------------------------------- r and derivatives
def r0(x):
    return x * x.expint(1) if not x.is_zero() else arb(0)
def r1(x):
    return x.expint(1) - (-x).exp()
def r2(x):
    return (-x).exp() * (1 - 1 / x)
def r3(x):
    return (-x).exp() * (-1 + 1 / x + 1 / (x * x))

# P(x) = sum_{s=1}^m f_s x^s / s!
P = arb_poly([arb(0)] + [arb(f[s]) / arb.fac_ui(s) for s in range(1, m + 1)])
P1 = P.derivative(); P2 = P1.derivative(); P3 = P2.derivative()
Qk1 = arb_poly([arb(f[s]) / arb.fac_ui(s) for s in range(1, m + 1)])  # sum f_s x^{s-1}/s!

def G(x, j=0):
    ex = (-x).exp()
    if j == 0:
        return r0(x) + ex * P(x)
    if j == 1:
        return r1(x) + ex * (P1(x) - P(x))
    if j == 2:
        return r2(x) + ex * (P2(x) - 2 * P1(x) + P(x))
    if j == 3:
        return r3(x) + ex * (P3(x) - 3 * P2(x) + 3 * P1(x) - P(x))

# ---------------------------------------------------------------- B lower bound (dual)
DUAL = sum((d[s] * (1 - arb(f[s]).exp()) for s in range(m + 1)), arb(0))
print("dual value", DUAL.lower(), DUAL.upper())

def cell_lower(lo, hi):
    """rigorous lower bound of G_f on [lo,hi] (lo >= 0.5) by order-2 Taylor + G''' remainder."""
    lo, hi = F2arb(lo), F2arb(hi)
    cc = (lo + hi) / 2
    h = (hi - lo) / 2
    g0, g1, g2 = G(cc, 0), G(cc, 1), G(cc, 2)
    M3 = arb(G(ball(lo, hi), 3).abs_upper())
    m2 = g2 - M3 * h
    if m2 > 0:
        # convex on the cell: G(x) >= g0 + g1 t + m2 t^2/2 ; minimise over |t|<=h
        tstar = -g1 / m2
        if tstar.abs_upper() <= h:
            return g0 - g1 * g1 / (2 * m2)
        return min_arb(g0 + g1 * h + m2 * h * h / 2, g0 - g1 * h + m2 * h * h / 2)
    return g0 - g1.abs_upper() * h - (-g2).nonnegative_part() * h * h / 2 - M3 * h ** 3 / 6

def min_arb(a, b):
    return a if a.lower() < b.lower() else b

def certify_interval(lo, hi, func, minw=1e-7, init=None):
    """split [lo,hi] (Fractions) adaptively until func(lo,hi) > 0. returns #cells."""
    stack = [(lo, hi)] if init is None else list(init)
    n = 0
    while stack:
        a, b = stack.pop()
        v = func(a, b)
        if v > 0:
            n += 1
            continue
        if b - a < minw:
            raise RuntimeError("cannot certify near %s: %s" % (float(a), v))
        mid = (a + b) / 2
        stack += [(a, mid), (mid, b)]
    return n

def F2arb(x):
    return arb(fmpq(x.numerator, x.denominator))

# region (0, 0.6]: G_f/k_1 = e^x E_1(x) + Qk1(x), e^x E_1 decreasing
def small_cell(a, b):
    A, Bb = F2arb(a), F2arb(b)
    return Bb.exp() * Bb.expint(1) + Qk1(ball(A, Bb))

# locate local minima of G_f on [0.6, 120] (floating, only used to place cells)
import mpmath as mp
mp.mp.dps = 40
ff = [mp.mpf(W["dual_f"][s]) + (mp.mpf('1e-11') if s else 0) for s in range(m + 1)]
def Gm(x, j):
    x = mp.mpf(x)
    if j == 0: return x * mp.e1(x) + sum(ff[s] * mp.exp(-x) * x**s / mp.factorial(s) for s in range(1, m + 1))
    return mp.diff(lambda y: Gm(y, 0), x, j)
def G1m(x):
    x = mp.mpf(x)
    ex = mp.exp(-x)
    Pv = sum(ff[s] * x**s / mp.factorial(s) for s in range(1, m + 1))
    P1v = sum(ff[s] * x**(s - 1) / mp.factorial(s - 1) for s in range(1, m + 1))
    return mp.e1(x) - ex + ex * (P1v - Pv)
mins = []
for t in W["dual_touch_points"]:
    x0 = mp.findroot(G1m, mp.mpf(t))
    if all(abs(x0 - y) > 1e-6 for y in mins):
        mins.append(x0)
mins.sort()
cells_centered = []
for x0 in mins:
    xc = Fraction(mp.nstr(x0, 30))
    g2 = float(Gm(x0, 2))
    print("touch %.10f  G_f=%.3e  G_f''=%.4e" % (float(x0), float(Gm(x0, 0)), g2))
    cells_centered.append(xc)

# build the partition of [0.6, 120] : centred cells of half-width hw around minima
X0, X1 = Fraction(3, 5), Fraction(120)
pieces = []
cur = X0
nconv = 0
for xc in cells_centered:
    hw = Fraction(1, 200)
    while True:
        a, b = xc - hw, xc + hw
        v = cell_lower(a, b)
        if v > 0:
            break
        hw /= 2
        if hw < Fraction(1, 10**9):
            raise RuntimeError("centred cell fails at %s" % float(xc))
    nconv += 1
    pieces.append((cur, a))
    cur = b
pieces.append((cur, X1))
nb = 0
for a, b in pieces:
    init = []
    k = int((b - a) / Fraction(1, 20)) + 1
    for i in range(k):
        init.append((a + (b - a) * i / k, a + (b - a) * (i + 1) / k))
    nb += certify_interval(a, b, lambda u, v: cell_lower(u, v), init=init)
ns = certify_interval(Fraction(0), Fraction(3, 5), small_cell,
                      init=[(Fraction(i, 200), Fraction(i + 1, 200)) for i in range(120)])
print("G_f>=0: small cells", ns, " taylor cells", nb, " centred cells", nconv, "  t=%.1fs" % (time.time() - T0))

# x >= 120:
#   (i) cells on [120, XB] with Taylor bound; (ii) for x >= XB, P(x) > 0 by dominance of the
#   leading term f_m x^m/m!, so G_f = r + e^{-x} P > 0.
fm = arb(f[m])
assert fm > 0
def dominance_ok(XB):
    XB = arb(XB)
    tot = arb(0)
    for s in range(1, m):
        tot += arb(f[s]).abs_upper() * arb.fac_ui(m) / arb.fac_ui(s) * XB ** (s - m)
    return tot < fm
XB = 400
while not dominance_ok(XB):
    XB *= 2
def P_cell(a, b):  # for large x: e^x G_f >= P(x) since r>0 ; certify P>0
    return P(ball(F2arb(a), F2arb(b)))
nl = certify_interval(Fraction(120), Fraction(XB), lambda u, v: cell_lower(u, v) if v <= 200 else P_cell(u, v),
                      init=[(Fraction(120 + i), Fraction(121 + i)) for i in range(XB - 120)])
print("G_f>0 on [120,%d]: %d cells; P>0 beyond by leading-term dominance" % (XB, nl))
B_LO = DUAL.lower()

# ---------------------------------------------------------------- B upper bound (primal)
w0p = Q(W["primal_w0"]); xs = [Q(t) for t in W["primal_x"]]; ws = [Q(t) for t in W["primal_w"]]
T = arb(Q(W["primal_T"]))
# K sigma(s) for s <= N via recurrences
Ks = []
katom = [(-arb(x)).exp() for x in xs]          # k_0(x_i)
Gup = PI.sqrt() * T.sqrt().erfc()               # Gamma(1/2, T)
dens = c * Gup                                   # c * Gamma(s+1/2,T)/s!
kT = (-T).exp()                                  # k_s(T)
for s in range(N + 1):
    a = dens + sum((arb(ws[i]) * katom[i] for i in range(len(xs))), arb(0))
    if s == 0:
        a += arb(w0p)
    Ks.append(a)
    # advance
    dens = (dens * (s + fmpq(1, 2)) + c * kT * T.sqrt()) / (s + 1)
    kT = kT * T / (s + 1)
    katom = [katom[i] * arb(xs[i]) / (s + 1) for i in range(len(xs))]
def Hf(a, b):
    return a * (a / b).log() - a + b
SH = sum((Hf(Ks[s], d[s]) for s in range(N + 1)), arb(0))
pen = sum((arb(ws[i]) * r0(arb(xs[i])) for i in range(len(xs))), arb(0)) + c * T.rsqrt() * (-T).exp()
# tail s>N: H <= (a-d)^2/d,  a-d = -(e_s) - eps_s, |e_s| <= c_s(1/(24s)+0.00633/s^3), |eps_s| tiny
# eps_s <= c T^{s+1/2}/((s+1/2) s!) + sum w_i k_s(x_i): bound at s=N+1 times geometric factor
epsN = (c * T.sqrt() * T ** (N + 1) / arb.fac_ui(N + 1) + sum((arb(ws[i]) * arb(xs[i]) ** (N + 1) / arb.fac_ui(N + 1) for i in range(len(xs))), arb(0)))
assert epsN < arb(10) ** -1000
# |e_s|+|eps_s| <= c s^{-3/2}(1/24 + 0.00633/N^2 + 1e-900);  d_s >= c s^{-1/2} e^{-1/(6s)}
coef = (arb(1) / 24 + arb('0.00633') / N**2 + arb(10) ** -900) ** 2 * (arb(1) / (6 * N)).exp()
tailH = c * coef * tail_pow(N, fmpq(5, 2))[1]
FUP = SH + pen + tailH
B_UP = FUP.upper()
print("F(sigma_up) <=", B_UP, "  penalty", pen.mid(), " tail<=", tailH.upper(), "  t=%.1fs" % (time.time() - T0))
Bint = ball(B_LO, B_UP)
DELTA = arb(B_UP) - arb(B_LO)
print("B in [", B_LO, ",", B_UP, "]  delta <=", DELTA.upper())
KAPPA = ball(((8 * E / PI).sqrt() * (arb(SIGE.lower()) - arb(B_UP))).lower(),
             ((8 * E / PI).sqrt() * (arb(SIGE.upper()) - arb(B_LO))).upper())
print("kappa in [", KAPPA.lower(), ",", KAPPA.upper(), "]")
KB = KAPPA / arb(2).log()
print("kappa/ln2 in [", KB.lower(), ",", KB.upper(), "]")
print("Remark: sqrt(8e/pi)*sum e =", ((8 * E / PI).sqrt() * SIGE).str(10), "  -sqrt(8e/pi) B =", (-(8 * E / PI).sqrt() * Bint).str(10))

# ---------------------------------------------------------------- error control for G_* = G_f + sum u_s k_s + sum_{s>m} g_s k_s
b = [d[s] * arb(f[s]).exp() for s in range(m + 1)]
dl = arb(DELTA.upper())
u0 = fmpq(27, 10000)
assert all(b[s] * (-arb(u0)).exp() * arb(u0) ** 2 / 2 > dl for s in range(1, m + 1))
# refine u0 downward (any valid u0 works; smaller is better)
lo_u, hi_u = fmpq(0), u0
for _ in range(40):
    mid = (lo_u + hi_u) / 2
    if all(b[s] * (-arb(mid)).exp() * arb(mid) ** 2 / 2 > dl for s in range(1, m + 1)):
        hi_u = mid
    else:
        lo_u = mid
u0 = hi_u
U0 = arb(u0)
L2 = 2 * U0.exp() * dl          # sum_{s=1}^m b_s u_s^2 <= L2
print("u0 =", float(u0.p) / float(u0.q))
a_lo = lambda s: b[s] * (-U0).exp()
a_hi = lambda s: b[s] * U0.exp()
# tail |g_s| for s>m : g_s <= ln(e-1 + B/d_s) ;  g_s >= ln a_s >= -( (s-1) ln 20 + ln 25 + ln s! )
k1mass = a_lo(1) - arb(1) / 20 - a_hi(2) / 5
assert k1mass > arb(1) / 25, k1mass
def gbound(s):
    up = (E - 1 + arb(B_UP) / (c / arb(s).sqrt() * (-arb(1) / (6 * s)).exp())).log()
    lo = (s - 1) * arb(20).log() + arb(25).log() + arb(s + 1).lgamma()
    return max(up.upper(), lo.upper())
XMAX = 6
def tailj(j):   # sum_{s>m} |g_s| sup_{x<=XMAX} |k_s^{(j)}(x)|  with |k_s^{(j)}| <= 2^j X^s/(s-j)!
    tot = arb(0)
    for s in range(m + 1, m + 200):
        tot += arb(gbound(s)) * 2**j * arb(XMAX) ** s / arb.fac_ui(s - j)
    return tot * 2  # remainder after m+200 terms is < the sum itself (super-geometric decay)
TAIL = [tailj(j).upper() for j in range(3)]
print("series tails (j=0,1,2):", [float(t) for t in TAIL])
def Ebound(x, j):
    """bound on |d^j/dx^j (G_* - G_f)| at x (ball)."""
    ex = (-x).exp()
    S = arb(0)
    for s in range(1, m + 1):
        # k_s^{(j)} = e^{-x} sum_i (-1)^{j-i} C(j,i) x^{s-i}/(s-i)!
        v = arb(0)
        for i in range(j + 1):
            if s - i >= 0:
                v += (-1) ** (j - i) * [1, j, j * (j - 1) // 2][i] * x ** (s - i) / arb.fac_ui(s - i)
        S += (ex * v) ** 2 / b[s]
    return (L2 * S).sqrt() + TAIL[j]
def Ebound_over_k1(x):
    """bound on |G_*-G_f|/k_1 at x (ball, x>0 allowed to touch 0)."""
    S = arb(0)
    for s in range(1, m + 1):
        S += (x ** (s - 1) / arb.fac_ui(s)) ** 2 / b[s]
    return (L2 * S).sqrt()
# tail/k1 on (0,1.9]: |g_s| k_s/k_1 = |g_s| x^{s-1}/s!
tail_k1 = sum((arb(gbound(s)) * arb(fmpq(19, 10)) ** (s - 1) / arb.fac_ui(s) for s in range(m + 1, m + 200)), arb(0)) * 2

def chk_a(a, bb):
    xb = ball(F2arb(a), F2arb(bb)); B_ = F2arb(bb)
    return B_.exp() * B_.expint(1) + Qk1(xb) - Ebound_over_k1(xb) - tail_k1
na = certify_interval(Fraction(0), Fraction(19, 10), chk_a, init=[(Fraction(i, 100), Fraction(i + 1, 100)) for i in range(190)])
def chk_b(a, bb):
    xb = ball(F2arb(a), F2arb(bb))
    return G(xb, 2) - Ebound(xb, 2)
nb2 = certify_interval(Fraction(19, 10), Fraction(29, 10), chk_b, init=[(Fraction(190 + i, 100), Fraction(191 + i, 100)) for i in range(100)])
gl = G(arb(fmpq(24285, 10000)), 1) + Ebound(arb(fmpq(24285, 10000)), 1)
gr = G(arb(fmpq(24575, 10000)), 1) - Ebound(arb(fmpq(24575, 10000)), 1)
assert gl < 0 and gr > 0, (gl, gr)
def chk_d(a, bb):
    xb = ball(F2arb(a), F2arb(bb))
    return G(xb, 0) - Ebound(xb, 0)
nd = certify_interval(Fraction(29, 10), Fraction(56, 10), chk_d, init=[(Fraction(290 + i, 100), Fraction(291 + i, 100)) for i in range(270)])
print("G_*: (0,1.9] %d cells; G_*''>0 on [1.9,2.9] %d cells; G_*'(2.4285)<=%s, G_*'(2.4575)>=%s; G_*>0 on [2.9,5.6] %d cells"
      % (na, nb2, gl.upper(), gr.lower(), nd))
# existence: G_f >= 1e-5 k_1 on (0,2.3] u [2.6,5]
eps5 = arb(10) ** -5
def chk_e(a, bb):
    xb = ball(F2arb(a), F2arb(bb)); B_ = F2arb(bb)
    return B_.exp() * B_.expint(1) + Qk1(xb) - eps5
ne = certify_interval(Fraction(0), Fraction(23, 10), chk_e, init=[(Fraction(i, 100), Fraction(i + 1, 100)) for i in range(230)])
ne += certify_interval(Fraction(26, 10), Fraction(5), chk_e, init=[(Fraction(260 + i, 100), Fraction(261 + i, 100)) for i in range(240)])
outside = arb(10) ** 5 * dl + arb(120) / 625 * a_hi(5)
print("k1-mass outside (2.3,2.6) <=", outside.upper(), " a_1 >=", a_lo(1).lower(), " cells", ne)
assert outside < a_lo(1)

# ---------------------------------------------------------------- w_0
xc, x2c, zeta = fmpq(244245, 100000), fmpq(72524, 10000), fmpq(56, 10)
from flint import fmpq_poly
X = fmpq_poly([0, 1])
Pi = (X - xc) ** 2 * (X - x2c) ** 2 / (xc * x2c) ** 2
plo = 1 - Pi
pup = 1 + Pi * (X - zeta) / zeta
assert plo(0) == 0 and pup(0) == 0
# p_lo <= 1 everywhere (Pi >= 0). p_up >= 1 on [zeta, inf) (Pi>=0, x-zeta>=0).
def integ(p):
    co = [p.coeffs()[t] if t < len(p.coeffs()) else 0 for t in range(p.degree() + 1)]
    val = sum((arb(co[t]) * arb.fac_ui(t) * b[t] for t in range(1, len(co))), arb(0))
    err = U0.exp() * (L2 * sum(((arb(co[t]) * arb.fac_ui(t)) ** 2 * b[t] for t in range(1, len(co))), arb(0))).sqrt()
    return val, err
vlo, elo = integ(plo)
vup, eup = integ(pup)
# eps = max_{[2.4285,2.4575]} (1 - p_up) = max Pi (zeta - x)/zeta
epsw = arb(0)
for i in range(200):
    a = fmpq(24285, 10000) + fmpq(290, 10000) * i / 200
    bb = a + fmpq(290, 10000) / 200
    xb = ball(arb(a), arb(bb))
    val = (xb - arb(xc)) ** 2 * (xb - arb(x2c)) ** 2 / arb(xc * x2c) ** 2 * (arb(zeta) - xb) / arb(zeta)
    epsw = epsw if epsw.upper() > val.upper() else arb(val.upper())
Llo = (vlo - elo).lower()
Lup = (vup + eup + epsw * a_hi(1) / arb(fmpq(24285, 10000))).upper()
w0lo, w0hi = (1 - arb(Lup)).lower(), (1 - arb(Llo)).upper()
print("w0 in [", w0lo, ",", w0hi, "]  eps=", epsw.upper())
sc = (2 * E / PI).sqrt()
print("w0 sqrt(2e/pi) in [", (arb(w0lo) * sc).lower(), ",", (arb(w0hi) * sc).upper(), "]")

# ---------------------------------------------------------------- printed decimals: outward-rounding check
def chk(name, lo, hi, plo_, phi_):
    ok = arb(Q(plo_)) <= arb(lo) and arb(Q(phi_)) >= arb(hi)
    print("  %-22s printed [%s, %s]  %s" % (name, plo_, phi_, "OK" if ok else "FAIL"))
    return ok
allok = True
allok &= chk("B", B_LO, B_UP, "0.057634956761", "0.057635058971")
allok &= chk("sum e_s", SIGE.lower(), SIGE.upper(), "0.5476103848", "0.5476103864")
allok &= chk("kappa", KAPPA.lower(), KAPPA.upper(), "1.289114545", "1.289114818")
allok &= chk("kappa bits", KB.lower(), KB.upper(), "1.85979916", "1.85979956")
allok &= chk("w0", w0lo, w0hi, "0.947470", "0.948078")
allok &= chk("w0 sqrt(2e/pi)", (arb(w0lo) * sc).lower(), (arb(w0hi) * sc).upper(), "1.24638", "1.24719")
print("delta <= 1.0221e-7:", DELTA.upper() <= arb('1.0221e-7'))
print("ALL OK" if allok else "SOME FAIL", "  total %.1fs" % (time.time() - T0))
