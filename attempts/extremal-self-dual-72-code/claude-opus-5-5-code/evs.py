from fractions import Fraction as F
from evencoset import dist
def S16(low): return dist(low)[0][0]
base = S16((0, 0, 0, 0, 0, 0))
print('base', base)
for i, nm in enumerate(['a0', 'a2', 'a4', 'a6', 'a8', 'a10']):
    low = [0]*6; low[i] = 1; print(nm, S16(tuple(low)) - base)
