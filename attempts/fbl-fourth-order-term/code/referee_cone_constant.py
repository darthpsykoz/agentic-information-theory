#!/usr/bin/env python3
"""Referee check of the cone-bound expansion used in
attempts/fbl-fourth-order-term/2026-12-14-codex-scheduled.md:

    j_n = L_n + U(P, eps) + o(1),         sqrt(n) F_n'(j_n) -> phi(z)/sqrt(V),

where j_n is the eps-quantile of J = -ln v_n(S), S = cosine between the received vector and
the transmitted direction (equal power nP), v_n(s) = Pr(U.x >= s) for U uniform on S^{n-1}.

Independent implementation (mpmath, 40 digits): not a proof, a high-precision numerical
check at finite n with extrapolation in n^{-1/2}.  This checks the constant U that fixes
the absolute bracket [U - gamma, U - Delta]; the improvement Delta itself does not depend on U.

  Pr(S <= s) = E_H Phi(t sqrt(H) - sqrt(nP)),  t = s / sqrt(1 - s^2),  H ~ chi^2_{n-1}
  v_n(s)     = (1/2) I_{1-s^2}((n-1)/2, 1/2)   (s > 0)
"""
import mpmath as mp

mp.mp.dps = 40


def chi2_expect(fun, k):
    """E fun(H), H ~ chi^2_k, by quadrature over the bulk (mass outside < 1e-40)."""
    sd = mp.sqrt(2 * k)
    lo = max(mp.mpf(0), k - 25 * sd)
    hi = k + 30 * sd
    logc = -(mp.mpf(k) / 2) * mp.log(2) - mp.loggamma(mp.mpf(k) / 2)

    def dens(h):
        return mp.exp(logc + (mp.mpf(k) / 2 - 1) * mp.log(h) - h / 2)

    pts = [lo + (hi - lo) * i / 16 for i in range(17)]
    return mp.quad(lambda h: fun(h) * dens(h), pts)


def cdf_S(s, n, P):
    t = s / mp.sqrt(1 - s * s)
    R = mp.sqrt(n * P)
    return chi2_expect(lambda h: mp.ncdf(t * mp.sqrt(h) - R), n - 1)


def pdf_S(s, n, P):
    t = s / mp.sqrt(1 - s * s)
    R = mp.sqrt(n * P)
    dtds = (1 - s * s) ** mp.mpf(-1.5)
    return dtds * chi2_expect(lambda h: mp.sqrt(h) * mp.npdf(t * mp.sqrt(h) - R), n - 1)


def logv(s, n):
    return mp.log(mp.betainc(mp.mpf(n - 1) / 2, mp.mpf(1) / 2, 0, 1 - s * s, regularized=True) / 2)


def cos_density(s, n):
    # density of U.x on (-1,1)
    logc = mp.loggamma(mp.mpf(n) / 2) - mp.loggamma(mp.mpf(n - 1) / 2) - mp.log(mp.pi) / 2
    return mp.exp(logc + (mp.mpf(n - 3) / 2) * mp.log(1 - s * s))


def U_const(P, eps):
    z = mp.sqrt(2) * mp.erfinv(2 * eps - 1)
    return ((6 + 6 * P + 4 * P**2 + P**3) / (6 * (1 + P) ** 2 * (2 + P)) * z**2
            + P * (5 * P + 9) / (6 * (1 + P) * (2 + P))
            + mp.log(2 * mp.pi * P / (1 + P) ** 2) / 2)


def run(P, eps, ns):
    P = mp.mpf(P)
    eps = mp.mpf(eps)
    z = mp.sqrt(2) * mp.erfinv(2 * eps - 1)
    C = mp.log(1 + P) / 2
    V = P * (P + 2) / (2 * (1 + P) ** 2)
    a = mp.sqrt(P / (1 + P))
    B = mp.sqrt(1 + P / 2)
    rows = []
    for n in ns:
        # starting guess from the normal approximation of t = S/sqrt(1-S^2)
        t_guess = mp.sqrt(P) + B * z / mp.sqrt(n)
        # solve in t = s/sqrt(1-s^2) > 0 (keeps s in (0,1)); bracketed Illinois solver
        st = lambda t: t / mp.sqrt(1 + t * t)
        w = 8 * B / mp.sqrt(n)
        t = mp.findroot(lambda t: cdf_S(st(t), n, P) - eps, (t_guess - w, t_guess + w),
                        solver='illinois', tol=mp.mpf(10) ** -28)
        s = st(t)
        j = -logv(s, n)
        L = n * C + mp.sqrt(n * V) * z + mp.log(n) / 2
        dens_J = pdf_S(s, n, P) / (cos_density(s, n) / mp.exp(logv(s, n)))
        rows.append((n, j - L, mp.sqrt(n) * dens_J))
    U = U_const(P, eps)
    kappa = mp.npdf(z) / mp.sqrt(V)
    print(f"P={mp.nstr(P,4)} eps={mp.nstr(eps,4)}  U={mp.nstr(U,10)}  kappa={mp.nstr(kappa,10)}")
    for n, r, d in rows:
        print(f"   n={n:6d}  j_n-L_n={mp.nstr(r,12)}  diff to U={mp.nstr(r-U,4)}  sqrt(n)F'={mp.nstr(d,10)}")
    # Richardson in n^{-1/2} using the last two rows (n ratio 4)
    (n1, r1, d1), (n2, r2, d2) = rows[-2], rows[-1]
    ext = (2 * r2 - r1)
    extd = (2 * d2 - d1)
    print(f"   extrapolated j_n-L_n = {mp.nstr(ext,10)} (U-diff {mp.nstr(ext-U,3)}); "
          f"extrapolated sqrt(n)F' = {mp.nstr(extd,10)} (kappa-diff {mp.nstr(extd-kappa,3)})")
    return ext - U, extd - kappa


if __name__ == "__main__":
    worst = 0
    for P, eps in [(1, 1e-3), (1, 0.1), (0.1, 0.01), (10, 0.5), (3, 0.9)]:
        du, dk = run(P, eps, [2000, 8000, 32000])
        worst = max(worst, abs(du))
    print("max |extrapolated (j_n - L_n) - U| =", mp.nstr(worst, 3))
