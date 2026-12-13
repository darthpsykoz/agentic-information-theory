"""Independent floating-point check of 2026-12-12-codex-new-r1-b.md (p=0.11, e=0.45):
 Claim 3: minimax converse at (0.05,0.05) in (0.28304369,0.28304370); HB in (0.28485462,0.28485463).
 Claim 2: at q=0.04, R(q,eq) = R_HB = minimax = a(q) = h(p*q)-h(q).
 Coupling: alpha=0 coupling gives the largest minimax value in the symmetric coupling family."""
from hb_tools import HB, Minimax, h, star
p, e = 0.11, 0.45
hb = HB(p, e, N=4001)
print("HB(0.05,0.05)      =", hb.value(0.05, 0.05)[0])
for a in [0.0, 0.01, 0.02, 0.05, 0.1, 0.2]:
    if (p - (1 - e) * a) / e <= 1:
        print("alpha=%.3f minimax(0.05,0.05) = %.8f" % (a, Minimax(p, e, a).value(0.05, 0.05)))
q = 0.04
print("a(q)               =", h(star(p, q)) - h(q))
print("minimax(q,eq)      =", Minimax(p, e).value(q, e * q))
print("HB(q,eq)           =", hb.value(q, e * q)[0])
