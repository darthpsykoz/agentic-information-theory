"""Exact (sympy) check: V B_q(V^dag rho V) V^dag = GAD_{gamma, N=1/2}(rho) with
gamma = 4q(1-q) and V = exp(-i pi X / 4) (maps Y-axis to Z-axis)."""
import sympy as sp

q = sp.symbols('q', positive=True)
r00, r11 = sp.symbols('r00 r11')
r01 = sp.symbols('r01')
rho = sp.Matrix([[r00, r01], [sp.conjugate(r01), r11]])
I2 = sp.eye(2)
X = sp.Matrix([[0, 1], [1, 0]])
Y = sp.Matrix([[0, -sp.I], [sp.I, 0]])
Z = sp.Matrix([[1, 0], [0, -1]])


def bb84(r):
    return ((1 - q) ** 2 * r + q * (1 - q) * (X * r * X + Z * r * Z) + q ** 2 * Y * r * Y)


V = (I2 - sp.I * X) / sp.sqrt(2)  # exp(-i pi X/4)
lhs = V * bb84(V.H * rho * V) * V.H

g = 4 * q * (1 - q)
N = sp.Rational(1, 2)
K = [sp.sqrt(1 - N) * sp.Matrix([[1, 0], [0, sp.sqrt(1 - g)]]),
     sp.sqrt(1 - N) * sp.Matrix([[0, sp.sqrt(g)], [0, 0]]),
     sp.sqrt(N) * sp.Matrix([[sp.sqrt(1 - g), 0], [0, 1]]),
     sp.sqrt(N) * sp.Matrix([[0, 0], [sp.sqrt(g), 0]])]
rhs = sp.zeros(2, 2)
for k in K:
    rhs += k * rho * k.H
diff = (lhs - rhs).applyfunc(lambda e: sp.simplify(sp.expand(e)))
print("difference matrix:", diff)
# sqrt(1-g) = 1-2q for q < 1/2: substitute and re-simplify
diff2 = diff.applyfunc(lambda e: sp.simplify(e.subs(sp.sqrt(1 - g), 1 - 2 * q).subs(sp.sqrt(4*q**2 - 4*q + 1), 1 - 2*q)))
print("after sqrt(1-gamma) = 1-2q:", diff2)
# The residual above is 2q r (1 - q - |sqrt(1-q)|^2) = 0 for real q < 1. Exact spot checks:
for qq in [sp.Rational(1, 10), sp.Rational(16, 125), sp.Rational(3, 14)]:
    print(qq, diff.subs(q, qq).applyfunc(sp.simplify))
