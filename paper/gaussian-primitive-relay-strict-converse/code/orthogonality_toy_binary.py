"""Numerical sanity check (n = 1, not a proof) of the two exact identities used by the refined
converse:  (i) Z indep X given (B,J,A);  (ii) E[X (Dhat - D)] = 0  and  E[X (B - E[B|S,A])] = 0.
Toy: X uniform on {-1,+1}, S12 = s, Z = sqrt(s) X + N, J = 1{Z > 0.3}, A = sqrt(t) Z + G0,
B = Z + w sqrt(s) X + sqrt(w) G3, sigma2 arbitrary constant, q = sigma2 + w,
D = E[Z|X,J,A] - sigma2 sqrt(s) X,  Dhat = (q/w)(E[Z|B,J,A] - sigma2 B / q).  Grid quadrature."""
import numpy as np
s, t, w, sigma2 = 1.3, 0.7, 0.25, 0.5
q = sigma2 + w
z = np.linspace(-9, 9, 721); a = np.linspace(-12, 12, 481); b = np.linspace(-12, 12, 481)
dz, da, db = z[1]-z[0], a[1]-a[0], b[1]-b[0]
phi = lambda u, v=1.0: np.exp(-u*u/(2*v))/np.sqrt(2*np.pi*v)
Z, A = np.meshgrid(z, a, indexing='ij')
pA = phi(A - np.sqrt(t)*Z)                       # p(a|z)
res = {}
EXD = 0.0; EXB = 0.0; maxdiff = 0.0; EXDabs = 0.0
for j in (0, 1):
    Jm = ((z > 0.3) == bool(j)).astype(float)
    # joint density over (x, z, a, b)
    dens = {}
    for x in (-1, 1):
        pz = 0.5*phi(z - np.sqrt(s)*x)*Jm                       # (z)
        pza = pz[:, None]*pA                                     # (z,a)
        pb = phi(b[None, :] - z[:, None] - w*np.sqrt(s)*x, w)    # (z,b)
        dens[x] = pza[:, :, None]*pb[:, None, :]                 # (z,a,b)
    tot = dens[-1] + dens[1]
    pbja = tot.sum(0)*dz                                         # (a,b)
    EZ_bja = (z[:, None, None]*tot).sum(0)*dz/np.maximum(pbja, 1e-300)
    for x in (-1, 1):
        px_ja = dens[x].sum(0)*dz                                # (a,b) density of (x,a,b)
        EZ_xbja = (z[:, None, None]*dens[x]).sum(0)*dz/np.maximum(px_ja, 1e-300)
        mask = px_ja > 1e-12
        maxdiff = max(maxdiff, np.abs(EZ_xbja - EZ_bja)[mask].max())
        # M = E[Z|X=x,J=j,A=a]
        pxa = (0.5*phi(z - np.sqrt(s)*x)*Jm)[:, None]*pA         # (z,a)
        M = (z[:, None]*pxa).sum(0)/np.maximum(pxa.sum(0), 1e-300)   # (a)
        Dv = M - sigma2*np.sqrt(s)*x
        Dhat = (q/w)*(EZ_bja - sigma2*b[None, :]/q)              # (a,b)
        EXD += (x*(Dhat - Dv[:, None])*px_ja).sum()*da*db
        EXDabs += (x*Dv[:, None]*px_ja).sum()*da*db
        EBsa = M + w*np.sqrt(s)*x
        EXB += (x*(b[None, :] - EBsa[:, None])*px_ja).sum()*da*db
print("max |E[Z|X,B,J,A] - E[Z|B,J,A]| over grid (should be ~0):", maxdiff)
print("E[X (Dhat - D)]   (should be ~0):", EXD)
print("control: E[X D] itself (nonzero):", EXDabs)
print("E[X (B - E[B|S,A])] (should be ~0):", EXB)
