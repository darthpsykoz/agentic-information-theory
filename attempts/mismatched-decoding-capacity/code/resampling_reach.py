"""Reach of single-letter resampling certificates for the mismatched-decoding converse.
Attempt: 2026-12-13-claude-opus-5-5-resampling-reach.md (claims 4-7).
  lp_A   : prior-attempt test (A) (drift certificate), LP maximizing c (c>0 <=> (A) holds)
  lp_B   : generalized certificate (B): y-dependent kernels, free multiplier mu on the LM
           constraint, good-set map g (default g = class of x)
  test0  : prior-attempt second test (potential domination on supports)
  dead_end_witness : exact integer check of the circulation witness of Claim 6
Run: python3 resampling_reach.py   (seeded; ~1-2 min). Floating LPs (HiGHS): census is
numerical evidence only; Claims 4-6 are proved analytically in the attempt file."""
import numpy as np, itertools
from scipy.optimize import linprog

def classes(s):
    nx = s.shape[0]; u = list(range(nx))
    for x in range(nx):
        for z in range(x):
            d = s[z]-s[x]
            if np.ptp(d) < 1e-12:
                u[x] = u[z]; break
    return u

def lp_A(s, S):
    """(A): V_x on S_x, a_x, c: <V_x,s_z-s_x> - a_z + a_x - c*1{u(z)!=u(x)} >= 0. maximize c<=1"""
    nx, ny = s.shape; u = classes(s)
    vidx = {}; k = 0
    for x in range(nx):
        for y in S[x]: vidx[(x,y)] = k; k += 1
    na = k; k += nx; ic = k; k += 1
    A=[];b=[]
    for x in range(nx):
        for z in range(nx):
            if z==x: continue
            row = np.zeros(k)
            for y in S[x]: row[vidx[(x,y)]] = -(s[z,y]-s[x,y])
            row[na+z] += 1; row[na+x] -= 1
            row[ic] = 1.0 if u[z]!=u[x] else 0.0
            A.append(row); b.append(0.0)
    Aeq=[];beq=[]
    for x in range(nx):
        row=np.zeros(k)
        for y in S[x]: row[vidx[(x,y)]]=1
        Aeq.append(row); beq.append(1.0)
    row=np.zeros(k); row[na]=1; Aeq.append(row); beq.append(0.0)  # gauge a_0=0
    bounds=[(0,None)]*na+[(None,None)]*nx+[(None,1.0)]
    cobj=np.zeros(k); cobj[ic]=-1
    r=linprog(cobj,A_ub=np.array(A),b_ub=b,A_eq=np.array(Aeq),b_eq=beq,bounds=bounds,method='highs')
    return -r.fun if r.status==0 else None

def lp_B(s, S, g=None):
    """(B): kernels K_x(.|y) on S_x, a, mu free, c:
    <K_x(.|y),s_z-s_x> + mu*(s_z(y)-s_x(y)) - a_z + a_x - c*bad(x,y,z) >= 0 for y in S_x."""
    nx, ny = s.shape; u = classes(s)
    if g is None: g = {(x,y): u[x] for x in range(nx) for y in S[x]}
    kidx={}; k=0
    for x in range(nx):
        for y in S[x]:
            for yp in S[x]: kidx[(x,y,yp)]=k; k+=1
    na=k; k+=nx; imu=k; k+=1; ic=k; k+=1
    A=[];b=[]
    for x in range(nx):
        for y in S[x]:
            for z in range(nx):
                row=np.zeros(k)
                for yp in S[x]: row[kidx[(x,y,yp)]] = -(s[z,yp]-s[x,yp])
                row[imu] = -(s[z,y]-s[x,y])
                row[na+z]+=1; row[na+x]-=1
                row[ic] = 1.0 if u[z]!=g[(x,y)] else 0.0
                A.append(row); b.append(0.0)
    Aeq=[];beq=[]
    for x in range(nx):
        for y in S[x]:
            row=np.zeros(k)
            for yp in S[x]: row[kidx[(x,y,yp)]]=1
            Aeq.append(row); beq.append(1.0)
    row=np.zeros(k); row[na]=1; Aeq.append(row); beq.append(0.0)
    bounds=[(0,None)]*na+[(None,None)]*nx+[(-50,50),(None,1.0)]
    cobj=np.zeros(k); cobj[ic]=-1
    r=linprog(cobj,A_ub=np.array(A),b_ub=b,A_eq=np.array(Aeq),b_eq=beq,bounds=bounds,method='highs')
    return (-r.fun, r.x) if r.status==0 else (None,None)

def test0(s,S):
    """prior 'second test': exists a with s_z(y)-s_x(y) <= a_z-a_x for y in S_x."""
    nx,ny=s.shape
    A=[];b=[]
    for x in range(nx):
        for z in range(nx):
            if z==x: continue
            m=max(s[z,y]-s[x,y] for y in S[x])
            row=np.zeros(nx); row[z]=-1; row[x]=1; A.append(row); b.append(-m)
    r=linprog(np.zeros(nx),A_ub=np.array(A),b_ub=b,bounds=[(None,None)]*nx,method='highs')
    return r.status==0

from fractions import Fraction

def dead_end_witness():
    """Claim 6: X=Y={0,1,2}, s_x(y)=1{x=y}, S_0=S_1={0,1}, S_2={2}.
    Circulation Q(0,2)=Q(2,0)=1 has max-gain sum <= 0 => (A) infeasible.
    Potential cycle 0->1->0 has positive weight => test0 infeasible."""
    s=[[Fraction(int(x==y)) for y in range(3)] for x in range(3)]
    S=[[0,1],[0,1],[2]]
    gain=lambda x,z: max(s[z][y]-s[x][y] for y in S[x])
    wit = gain(0,2)+gain(2,0)
    cyc = gain(0,1)+gain(1,0)
    return wit, cyc

if __name__=="__main__":
    wit,cyc=dead_end_witness()
    print("dead-end: circulation max-gain sum =",wit,"(<=0 => (A) fails); 0<->1 cycle weight =",cyc,"(>0 => test0 fails)")
    rng=np.random.default_rng(7)
    for dens in [1.01,0.6]:
      for (nx,ny) in [(3,3),(3,4)]:
        N=300; cA=cT=cB=cAT=0
        for _ in range(N):
            S=[]
            for x in range(nx):
                while True:
                    m=rng.random(ny)<dens
                    if m.any(): break
                S.append([y for y in range(ny) if m[y]])
            s=rng.normal(size=(nx,ny))
            a=lp_A(s,S); b,_=lp_B(s,S); t=test0(s,S)
            A=a is not None and a>1e-7; B=b is not None and b>1e-7
            cA+=A;cT+=t;cB+=B;cAT+=(A or t)
            assert (not B) or A or t   # Claim 5 (collapse), numerically
        print("support density",min(dens,1.0),"|X|,|Y| =",nx,ny,": (A)",cA," test0",cT," (B)",cB," (A)or(test0)",cAT," of",N)
