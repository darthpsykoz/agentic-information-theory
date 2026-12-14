"""Float scan of b_N - C(1/2) against the attempt's Claim 2 bound (referee; non-rigorous).

C(1/2) reference value: a point inside the referee bracket (referee_certify.py).
Prints b_N - C, the Claim 2 bound delta_N, their ratio, and (b_N - C)/r^(N+1).
"""
import math
import warnings

from referee_solver import BoostedProgram

warnings.filterwarnings("ignore")
q = 0.5
r = 1 - q
C_NATS = 0.611284904105 * math.log(2)  # reference (see referee report; float accuracy ~1e-13)
print(" N   b_N - C (nats)   delta_N (nats)   ratio    (b_N-C)/r^(N+1)")
for N in range(4, 31, 2):
    _, b = BoostedProgram(q, N).solve(outer=7)
    eps = r ** (N + 1)
    delta = eps / (1 - eps) * (math.log(2) + q * (1 - math.log(eps) + math.log(1 / q)))
    print(f"{N:2d}   {b - C_NATS: .4e}      {delta:.4e}      {(b - C_NATS) / delta:.3f}    {(b - C_NATS) / eps:.4f}",
          flush=True)
