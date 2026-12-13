"""Referee sanity check of R2 (attempt 2026-12-13-claude-opus-5-5-mmse-orthogonality.md, Claim 3),
POINTWISE version: checks E[Dhat - D | X=x, J=j, A=a] = 0 for every (x, j, a) on a grid, not only the
inner product <X, Dhat - D>.  1-D toy, different from the attempt's: 3-point input, 3-cell relay
quantizer, parameters below.  Grid quadrature; this is a sanity check, not part of any proof.

Control: replacing E[Z|B,J,A] by E[Z|B,A] (i.e. forgetting the relay index) breaks the identity,
showing that the check is sensitive.
Usage: python3 referee_orthogonality_toy.py   (numpy; ~10 s)
"""
import numpy as np

s, t, w, sig2 = 0.8, 1.1, 0.4, 0.55          # S12, t, w, sigma^2 (any constant works for the identity)
xs = np.array([-1.2, 0.3, 1.0]); px = np.array([0.3, 0.45, 0.25])
cuts = [-0.5, 0.8]
q = sig2 + w
rs = np.sqrt(s)

z = np.linspace(-9, 9, 1801); dz = z[1] - z[0]
a = np.linspace(-9, 9, 121)
b = np.linspace(-11, 11, 1101); db = b[1] - b[0]
phi = lambda u, v: np.exp(-u ** 2 / (2 * v)) / np.sqrt(2 * np.pi * v)
jz = np.digitize(z, cuts)                     # relay index J = f(Z)

# p(z|x) [3,Z], p(a|z) [A,Z], p(b|x,z) [3,B,Z]
pzx = phi(z[None, :] - rs * xs[:, None], 1.0)
paz = phi(a[:, None] - np.sqrt(t) * z[None, :], 1.0)
pbxz = phi(b[None, :, None] - z[None, None, :] - w * rs * xs[:, None, None], w)

maxerr, ctrl = 0.0, 0.0
for j in range(3):
    mask = (jz == j).astype(float)
    for ia in range(len(a)):
        # joint weight over (x, z) given (j, a): p(x) p(z|x) 1{f(z)=j} p(a|z)
        wxz = px[:, None] * pzx * mask[None, :] * paz[ia][None, :]           # [3, Z]
        # E[Z | B=b, J=j, A=a]: posterior over (x,z) given b
        num = np.einsum('xz,xbz,z->b', wxz, pbxz, z)
        den = np.einsum('xz,xbz->b', wxz, pbxz)
        EzB = num / np.maximum(den, 1e-300)
        Dhat = (q / w) * (EzB - sig2 / q * b)                               # [B]
        # control: E[Z | B, A] ignoring J
        wxz_all = px[:, None] * pzx * paz[ia][None, :]
        EzB_noJ = np.einsum('xz,xbz,z->b', wxz_all, pbxz, z) / np.maximum(np.einsum('xz,xbz->b', wxz_all, pbxz), 1e-300)
        Dhat_c = (q / w) * (EzB_noJ - sig2 / q * b)
        for ix in range(3):
            pz = pzx[ix] * mask * paz[ia]
            if pz.sum() * dz < 1e-12:
                continue
            pz = pz / (pz.sum() * dz)
            M = (pz * z).sum() * dz                                         # E[Z|x,j,a]
            D = M - sig2 * rs * xs[ix]
            pb = (pbxz[ix] * pz[None, :]).sum(axis=1) * dz                  # p(b|x,j,a)
            E_Dhat = (pb * Dhat).sum() * db / ((pb.sum()) * db)
            E_Dc = (pb * Dhat_c).sum() * db / ((pb.sum()) * db)
            maxerr = max(maxerr, abs(E_Dhat - D))
            ctrl = max(ctrl, abs(E_Dc - D))
print(f"max_(x,j,a) |E[Dhat|X,J,A] - D|            = {maxerr:.3e}   (identity R2; should be ~quadrature error)")
print(f"control, J dropped from the shift estimator = {ctrl:.3e}   (should be clearly nonzero)")
