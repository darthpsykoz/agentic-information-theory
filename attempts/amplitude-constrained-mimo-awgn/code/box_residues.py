"""Numerical regression for the inner integral of (5), extended to the full line.

Requires mpmath 1.3.0. This tests signs, normalization, cancellations and
split poles on examples. No quadrature result is used in the proof.
"""
from mpmath import mp

mp.dps = 65
height = mp.pi / 2 + 6
root = mp.sqrt(2 * mp.pi)


def check(a, offset, r):
    # M(z,w) = cosh(z) cosh(w-a) cosh(w+a) + 1/2, up to normalization.
    t = offset + 1j * height
    eps = 1 / mp.cosh(r)
    c = mp.cosh(2 * a) + eps
    split = mp.acosh(c) / 2

    def density(w):
        return mp.exp(-(w-t)**2 / 2) / root

    def integrand(w, normal):
        den = mp.cosh(2*w) + c
        if normal:
            mean = mp.tanh(r) * (1 - eps / den)
        else:
            mean = 2 * mp.sinh(2*w) / den
        return density(w) * mean

    def poles(b):
        # Only heights pi/2 and 3*pi/2 lie below height here.
        for k in (1, 3):
            for sign in (-1, 1):
                yield sign*b + 1j*k*mp.pi/2

    # At a=0 repeated locations correctly count multiplicity two.
    edge = 2j * mp.pi * sum(density(w) for w in poles(a))
    scale = 2 * mp.pi * max(abs(density(w)) for w in poles(a))
    residuals = []
    errors = []
    for normal in (False, True):
        def integral(h):
            return mp.quad(lambda x: integrand(x + 1j*h, normal),
                           [-20, -10, -4, -1, 0, 1, 4, 10, 20])

        direct = integral(0)
        shifted = integral(height)
        residues = 0
        for w in poles(split):
            coefficient = (-mp.tanh(r)*eps / (2*mp.sinh(2*w))
                           if normal else 1)
            residues += 2j * mp.pi * density(w) * coefficient
        residuals.append(abs(direct - shifted - residues))
        errors.append(abs(residues - (0 if normal else edge)) / scale)

    assert max(residuals) < mp.mpf('1e-38')
    assert max(errors) < 100*eps
    if a and not offset:
        # Two poles at height pi/2 have opposite phases since 6*a=3*pi/2.
        assert abs(edge) / scale < mp.mpf('1e-5')
    return max(residuals), max(errors), abs(edge) / scale


if __name__ == '__main__':
    print('a, Re t, r | contour residual, scaled residue error, |B|/A')
    for location, shift in [(0, 0), (mp.pi/4, 0), (mp.pi/4, mp.mpf('0.2'))]:
        for real_part in (12, 24):
            row = check(location, shift, real_part)
            print(mp.nstr(location, 5), shift, real_part, '|',
                  *(mp.nstr(x, 6) for x in row))
