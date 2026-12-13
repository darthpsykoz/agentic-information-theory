"""Exact rational certificates (no floating point in the decision).
For each explicit scheme below, prints W_lb - E/2 computed EXACTLY in Fraction arithmetic,
where W_lb = s1sq*B1 + s2sq*B2 and B_k <= I(U_k; Y_k^n) by the moment lemma (engine_a.py docstring).
W_lb > E/2 certifies a rate pair outside the linear-feedback region (Theorem 1 of the paper).
Usage: python3 run_certificates.py [label ...]   (default: R20sym)
"""
import sys, time
from fractions import Fraction as Fr
from engine_a import build, moments, lb

CERTS = {
    # symmetric sigma1^2 = sigma2^2 = 1, R0 = R1 = R letters per phase, n = 2R+1
    "R20sym": (dict(R0=20, R1=20, s1sq=Fr(1), s2sq=Fr(1), c0=Fr(921, 911), c1=Fr(1),
                    rho1=Fr(218, 537), rho2=Fr(218, 537), zeta=Fr(85, 664), eps=Fr(27, 545)),
               Fr(17, 331), Fr(25, 489)),
    "R40sym": (dict(R0=40, R1=40, s1sq=Fr(1), s2sq=Fr(1), c0=Fr(1011, 1000), c1=Fr(1),
                    rho1=Fr(110, 279), rho2=Fr(110, 279), zeta=Fr(17, 145), eps=Fr(12, 323)),
               Fr(31, 802), Fr(1, 26)),
    # asymmetric, weighted objective sigma1^2 I1 + sigma2^2 I2 versus E/2
    "R20_s1_s4": (dict(R0=20, R1=20, s1sq=Fr(1), s2sq=Fr(4), c0=Fr(307, 212), c1=Fr(1),
                       rho1=Fr(118, 325), rho2=Fr(251, 900), zeta=Fr(57, 830), eps=Fr(39, 724)),
                  Fr(53, 947), Fr(43, 783)),
    "R20_s4_s1": (dict(R0=20, R1=20, s1sq=Fr(4), s2sq=Fr(1), c0=Fr(301, 422), c1=Fr(1),
                       rho1=Fr(53, 249), rho2=Fr(117, 415), zeta=Fr(31, 601), eps=Fr(31, 402)),
                  Fr(41, 519), Fr(2, 25)),
}

def certify(label):
    prm, s1, s2 = CERTS[label]
    t = time.time()
    b = build(prm, Fr)
    m1 = moments(b["F1"], b["u1"], b["var"]); m2 = moments(b["F2"], b["u2"], b["var"])
    B1, B2 = lb(m1, s1), lb(m2, s2)
    W = b["s1"] * B1 + b["s2"] * B2; E = b["E"]; n = prm["R0"] + prm["R1"] + 1
    print(f"== {label}: n = {n} letters, params", {k: str(v) for k, v in prm.items()}, "s =", s1, s2)
    print(f"   E (expected block energy, exact)  = {float(E):.12f}")
    print(f"   B1 <= I(U1;Y1^n) [nats]           = {float(B1):.12f}")
    print(f"   B2 <= I(U2;Y2^n) [nats]           = {float(B2):.12f}")
    print(f"   W_lb - E/2 > 0 (exact)            : {W - E/2 > 0}   value ~ {float(W - E/2):.6e}")
    print(f"   certified kappa_w >= W_lb/E       = {float(W / E):.10f}  (floor to 1e-6: {int(W / E * 10**6)}e-6)")
    print(f"   P0 = E/n                          = {float(E / n):.6e}")
    print(f"   time {time.time() - t:.1f}s")

if __name__ == "__main__":
    for lab in (sys.argv[1:] or ["R20sym"]):
        certify(lab)
