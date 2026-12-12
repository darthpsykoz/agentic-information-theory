"""Chang's (arXiv:2610.05168, Sec. VII eq. (20)) copy program, in our labels, applied to chamber points.

Chang writes Ing = I(A;B|C)+I(A;B|D)+I(C;D)-I(A;B); our J = I(k;l|i)+I(k;l|j)+I(i;j)-I(k;l), so
a=k=2, b=l=3, c=i=0, d=j=1.  His program  rs=bd:ac; tu=cd:abs; v=b:acrst; w=b:crstv  becomes
(new variables numbered 4..9 in order r,s,t,u,v,w):
"""
import sys
import time
from integer_frontier_cuts import lp_feasible
from integer_frontier_core import point

CHANG4 = [((3, 1), (2, 0)),            # r,s = copy of (b,d) over (a,c)
          ((0, 1), (2, 3, 5)),         # t,u = copy of (c,d) over (a,b,s)
          ((3,), (2, 0, 4, 5, 6)),     # v   = copy of b over (a,c,r,s,t)
          ((3,), (0, 4, 5, 6, 8))]     # w   = copy of b over (c,r,s,t,v)
CHANG_R = CHANG4[:3]                   # Chang's program for his inequality R (eq. (11))

if __name__ == "__main__":
    d = [int(x) for x in sys.argv[1].split(",")]
    for name, sc in (("R(3 steps)", CHANG_R), ("19/124(4 steps)", CHANG4)):
        t0 = time.time()
        print(name, "feasible" if lp_feasible(point(1, d), sc) else "INFEASIBLE (cut)",
              f"{time.time()-t0:.1f}s", flush=True)
