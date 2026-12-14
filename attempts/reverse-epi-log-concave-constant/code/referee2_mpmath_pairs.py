"""Referee-2: high-precision (mpmath) entropy-power ratios for adversarial log-concave pairs.

ratio(X,Y) = N(X+Y) / (N(X)+N(Y)) = e^{2h(S)} / (e^{2h(X)} + e^{2h(Y)}).
The claim under review says ratio <= 2 with equality only for X=E, Y=-E' (equal scales).
"""
import mpmath as mp

mp.mp.dps = 30


def ent(f, pts):
    return -mp.quad(lambda z: (lambda w: w * mp.log(w) if w > 0 else mp.mpf(0))(f(z)), pts)


def ratio(hS, hX, hY):
    return mp.e**(2 * hS) / (mp.e**(2 * hX) + mp.e**(2 * hY))


out = []
# 1. opposite exponentials, scales 1 and b: closed form (1+b)^2/(1+b^2)
for b in ['1', '0.9', '0.5', '2']:
    b = mp.mpf(b)
    out.append((f'Exp(1) - Exp({b})  closed form', (1 + b)**2 / (1 + b**2)))
    # quadrature cross-check for b != 1
    f = lambda z, b=b: mp.e**(-z) / (1 + b) if z > 0 else mp.e**(z / b) / (1 + b)
    out.append((f'Exp(1) - Exp({b})  quadrature', ratio(ent(f, [-mp.inf, 0, mp.inf]), 1, 1 + mp.log(b))))

# 2. Exp(1) + (+/-) Uniform[0,w]
for w in ['0.5', '1', '2', '3', '5']:
    w = mp.mpf(w)
    fS = lambda z, w=w: (mp.e**(-max(0, z - w)) - mp.e**(-z)) / w if z > 0 else mp.mpf(0)
    hS = ent(fS, [0, w, mp.inf])
    out.append((f'Exp(1) + U[0,{w}]', ratio(hS, 1, mp.log(w))))
    # Exp(1) - U[0,w]: density at z = int_{max(0,z)}^{z+w} e^{-x}/w
    fD = lambda z, w=w: (mp.e**(-max(0, z)) - mp.e**(-(z + w))) / w if z > -w else mp.mpf(0)
    hD = ent(fD, [-w, 0, mp.inf])
    out.append((f'Exp(1) - U[0,{w}]', ratio(hD, 1, mp.log(w))))

# 3. U[0,1] + U[0,b] closed form: ratio = e^{b} / (1+b^2) (b<=1), max e/2 at b=1
for b in ['1', '0.5']:
    b = mp.mpf(b)
    out.append((f'U[0,1] + U[0,{b}] closed form', mp.e**b / (1 + b**2)))

# 4. Gamma(k) - Gamma(k)' (k>=1), and Exp(1) - Gamma(k)
for k in ['1', '1.05', '1.2', '2']:
    k = mp.mpf(k)
    g = lambda x, k=k: x**(k - 1) * mp.e**(-x) / mp.gamma(k) if x > 0 else mp.mpf(0)
    hG = ent(g, [0, 1, mp.inf])
    fD = lambda z, g=g: mp.quad(lambda x: g(x) * g(x - z), [max(0, z), max(0, z) + 1, mp.inf])
    mp.mp.dps = 15
    hD = ent(fD, [-mp.inf, -1, 0, 1, mp.inf])
    mp.mp.dps = 30
    out.append((f'Gamma({k}) - Gamma({k})', ratio(hD, hG, hG)))

# 5. opposite truncated exponentials: density e^{-x}/(1-e^{-T}) on [0,T]
for T in ['0.5', '2', '5']:
    T = mp.mpf(T)
    Z = 1 - mp.e**(-T)
    f = lambda x: mp.e**(-x) / Z if 0 <= x <= T else mp.mpf(0)
    hX = ent(f, [0, T])
    # D = X - X'; density at z>=0: int_z^T f(x) f(x-z) dx ; symmetric
    fD = lambda z: (mp.e**(-abs(z)) * (1 - mp.e**(-2 * (T - abs(z))))) / (2 * Z**2) if abs(z) <= T else mp.mpf(0)
    hD = ent(fD, [-T, 0, T])
    out.append((f'TruncExp[0,{T}] - TruncExp[0,{T}]', ratio(hD, hX, hX)))

# 6. asymmetric Laplace (left scale a, right scale 1) minus an independent copy reflected
for a in ['0.01', '0.1', '0.3']:
    a = mp.mpf(a)
    f = lambda x, a=a: mp.e**(-x) / (1 + a) if x >= 0 else mp.e**(x / a) / (1 + a)
    hX = 1 + mp.log(1 + a)
    g = lambda x, f=f: f(-x)
    fS = lambda z, f=f, g=g, a=a: mp.quad(lambda x: f(x) * g(z - x), sorted({-mp.inf, 0, z, mp.inf}, key=lambda q: q))
    mp.mp.dps = 15
    hS = ent(fS, [-mp.inf, -1, 0, 1, mp.inf])
    mp.mp.dps = 30
    out.append((f'AsymLaplace(a={a}) + reflected copy', ratio(hS, hX, hX)))

for name, val in out:
    print(f'{name:42s} {mp.nstr(val, 15)}')
print('max over listed pairs:', mp.nstr(max(v for _, v in out), 15))
