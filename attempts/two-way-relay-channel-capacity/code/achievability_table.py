"""Best known symmetric rates (bits/use) for the full-duplex symmetric Gaussian TWRC
(all links SNR S, no direct link), and their power-controlled time-sharing envelope.

Schemes (all standard; see the attempt file for references):
  DF   : relay decodes both messages, broadcasts XOR/binned index:
         R = min(C(S), C(2S)/2, C(S)) = (1/4) log2(1+2S)
  LAT  : nested-lattice compute-and-forward + binned broadcast (Nam-Chung-Lee 2010,
         Wilson et al. 2010): R = [ (1/2) log2(1/2 + S) ]^+
  AF   : relay scales Y_R to power S, one-symbol delay: R = C(S^2/(3S+1))
  NNC  : noisy network coding / CF with Gaussian quantization noise q:
         R = max_q min{ C(S/(1+q)), C(S) - C(1/q) }
  ENV  : upper concave envelope of f(P)=max(DF,LAT,AF,NNC)(P) at P=S, i.e. time
         sharing between two phases (fractions th, 1-th) with per-phase powers
         P1, P2 at every node, th*P1+(1-th)*P2 = S.  (Relay constraint is slack in
         each phase for DF and LAT since C(P) exceeds both rates.)
Usage: python3 achievability_table.py
"""
import math


def C(t):
    return 0.5 * math.log2(1 + t)


def df(S):
    return 0.25 * math.log2(1 + 2 * S)


def lat(S):
    return max(0.0, 0.5 * math.log2(0.5 + S))


def af(S):
    return C(S * S / (3 * S + 1))


def nnc(S):
    best = 0.0
    for k in range(1, 4000):
        q = 10 ** (-3 + k * 6 / 4000)
        best = max(best, min(C(S / (1 + q)), C(S) - C(1 / q)))
    return best


def f(P):
    return max(df(P), lat(P), af(P), nnc(P)) if P > 0 else 0.0


def env(S, grid=1200):
    """sup over th*f(P1)+(1-th)*f(P2), P1 <= S <= P2, th*P1+(1-th)P2 = S."""
    best, arg = f(S), (1.0, S, S)
    P1s = [S * i / 200 for i in range(0, 201)]
    P2s = [S * (1 + 60 * (j / grid) ** 2) for j in range(1, grid + 1)]
    fP1 = [f(p) for p in P1s]
    fP2 = [f(p) for p in P2s]
    for p1, f1 in zip(P1s, fP1):
        for p2, f2 in zip(P2s, fP2):
            th = (p2 - S) / (p2 - p1)
            val = th * f1 + (1 - th) * f2
            if val > best:
                best, arg = val, (th, p1, p2)
    return best, arg


if __name__ == "__main__":
    print("S      cut      DF       LAT      AF       NNC      max      ENV      (th,P1,P2)")
    for S in (0.1, 0.5, 1.0, 1.25, 1.5, 2.0, 3.0, 10.0, 100.0):
        e, a = env(S)
        print("%-6g %.5f  %.5f  %.5f  %.5f  %.5f  %.5f  %.5f  (%.3f, %.3f, %.3f)"
              % (S, C(S), df(S), lat(S), af(S), nnc(S), f(S), e, *a))
