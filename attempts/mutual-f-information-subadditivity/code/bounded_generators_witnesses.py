"""Explicit product-channel counterexamples for bounded smooth generators
(squared Hellinger, Jensen-Shannon, Le Cam / triangular discrimination,
power divergences with 0 < alpha < (sqrt5-1)/2), found by the referee
through the four-atom criterion (R) of the codex attempts.

Run:  python3 bounded_generators_witnesses.py      (pure stdlib, < 1 min)

Witness family (two input states, two identical binary observations):
    P(X=1) = eps,  P(Y=1|X=0) = lam*(1-s)/(1-eps),  P(Y=1|X=1) = lam*s/eps,
    Z an independent copy of Y given X.
So Y is a binary channel whose rare output has likelihood column
A = ((1-s)/(1-eps), s/eps).  The script prints
    gap = I_f(X;YZ) - I_f(X;Y) - I_f(X;Z)
computed directly from the joint law.  Le Cam uses exact rational arithmetic.
The others use 80-digit decimal arithmetic: about 10^2 operations on numbers
of size <= 10^4 give an absolute error far below 1e-60, while every gap
reported is >= 1e-17.
It also prints the (R) violation of the 2-atom pair (A, A) divided by
d = E[A^2]-1, and the predicted eps->0, s->0 limit  f~(0) + f''(1) - f~'(inf),
where f~ = f - f'(1)(x-1).
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as Fr

getcontext().prec = 80
L = lambda x: x.ln()


def If(f, p, W):
    m = len(W[0])
    q = [sum(p[i] * W[i][y] for i in range(len(p))) for y in range(m)]
    return sum(p[i] * q[y] * f(W[i][y] / q[y]) for i in range(len(p)) for y in range(m))


def gap(f, p, W, V):
    J = [[a * b for a in W[i] for b in V[i]] for i in range(len(p))]
    return If(f, p, J) - If(f, p, W) - If(f, p, V)


def Rviol(f, fp, k, w, A, B):
    E = lambda u: sum(a * b for a, b in zip(w, u))
    c = E([a * b for a, b in zip(A, B)]); d = c - 1
    F = c * E([f(a * b / c) for a, b in zip(A, B)]) - E([f(a) for a in A]) - E([f(b) for b in B])
    T = lambda U, V: E([u * (v - 1) * fp(u) for u, v in zip(U, V)]) + d * E([f(u) - u * fp(u) for u in U])
    return F - (T(A, B) + T(B, A) - k * d), d


def power(al):
    al = D(al)
    return (lambda x: (x**al - 1) / (al * (al - 1)), lambda x: x**(al - 1) / (al - 1), D(1))


GENS = {
    # name: (f, f', f''(1), predicted limit f~(0)+f''(1)-f~'(inf), [(eps, s, lam*M), ...], exact?)
    "squared Hellinger 2(sqrt x-1)^2": (lambda x: 2 * (x.sqrt() - 1)**2, lambda x: 2 - 2 / x.sqrt(), D(1),
                                        "2+1-2 = 1", [("0.01", "0.3", "0.1"), ("0.001", "0.1", "0.1")], False),
    "Jensen-Shannon": (lambda x: x * L(x) - (1 + x) * L((1 + x) / 2), lambda x: L(x) - L((1 + x) / 2), D("0.5"),
                       "ln2+1/2-ln2 = 1/2", [("0.01", "0.25", "0.1"), ("0.0001", "0.0625", "0.1")], False),
    "power alpha=1/4": (*power("0.25"), "(1-a-a^2)/(a(1-a)) = 3.67", [("0.01", "0.3", "0.1")], False),
    "power alpha=0.6": (*power("0.6"), "(1-a-a^2)/(a(1-a)) = 0.167", [("1e-12", "0.001", "0.01")], False),
    "Le Cam (x-1)^2/(x+1)": (lambda x: (x - 1)**2 / (x + 1), lambda x: (x - 1) * (x + 3) / (x + 1)**2, 1,
                             "1+1-1 = 1", [("1/100", "1/5", "1/10"), ("1/1000", "1/5", "1/10")], True),
}

if __name__ == "__main__":
    for name, (f, fp, k, pred, params, exact) in GENS.items():
        print(f"== {name}   predicted limit of (R)-violation/d: {pred}")
        for (e, s, lm) in params:
            N = Fr if exact else D
            eps, s, lm = N(e), N(s), N(lm)
            p = [1 - eps, eps]
            A = [(1 - s) / (1 - eps), s / eps]
            lam = lm / A[1]
            W = [[lam * a, 1 - lam * a] for a in A]
            g = gap(f, p, W, W)
            v, d = Rviol(f, fp, k, p, A, A)
            tag = "EXACT" if exact else "80-digit"
            print(f"   eps={e:>6s} s={str(s):>6s} lam*M={lm}:  P(Y=1|X)=({float(W[0][0]):.6g}, {float(W[1][0]):.6g})"
                  f"  gap={float(g):+.6e} ({tag})   (R)-viol/d={float(v / d):+.4f}")
            if exact:
                print(f"      exact gap = {g}")
