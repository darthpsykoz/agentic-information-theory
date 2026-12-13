# max of H(Z|X)+H(Z|Y)-H(Z), Z=uA(X)*uB(Y), over joint laws of (X,Y) on k x k (random restarts + hill climbing)
import random, math
def H(ps):
    return -sum(p*math.log2(p) for p in ps if p>0)
def excess(P,ua,ub,k):
    pz1=sum(P[i][j] for i in range(k) for j in range(k) if ua[i]and ub[j])
    hz=H([pz1,1-pz1])
    hzx=0
    for i in range(k):
        px=sum(P[i]); 
        if px<=0: continue
        q=sum(P[i][j] for j in range(k) if ua[i] and ub[j])/px
        hzx+=px*H([q,1-q])
    hzy=0
    for j in range(k):
        py=sum(P[i][j] for i in range(k))
        if py<=0: continue
        q=sum(P[i][j] for i in range(k) if ua[i] and ub[j])/py
        hzy+=py*H([q,1-q])
    return hzx+hzy-hz
random.seed(1); best=0
k=3
for ua in [(1,0,1),(1,1,0),(1,0,0)]:
  for ub in [(1,0,1),(1,1,0),(1,0,0)]:
    for rs in range(30):
        P=[[random.random() for _ in range(k)] for _ in range(k)]
        s=sum(map(sum,P)); P=[[x/s for x in r] for r in P]
        cur=excess(P,ua,ub,k); step=0.1
        for it in range(4000):
            Q=[[max(1e-12,x+random.gauss(0,step)*x) for x in r] for r in P]
            s=sum(map(sum,Q)); Q=[[x/s for x in r] for r in Q]
            v=excess(Q,ua,ub,k)
            if v>cur: P,cur=Q,v
            if it%1000==999: step/=2
        if cur>best: best=cur; bestP=(ua,ub,[[round(x,4) for x in r] for r in P])
print(best, bestP)
