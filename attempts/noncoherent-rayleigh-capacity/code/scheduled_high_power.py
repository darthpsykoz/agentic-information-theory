"""Certify the Rayleigh expansion constant. Python 3, standard library only.

See 2026-12-14-codex-scheduled.md for the analytic and rounding bounds.
The log-rate coordinates and unnormalized masses below are exact decimals.
"""

from decimal import Decimal as D, localcontext
from fractions import Fraction
from math import comb

DATA = """
0.0000000000000000 4.1199427479490378
2.5371594230099648 1.8603499123006133
4.1170480887814049 1.1724273529294640
4.1171218649993735 0.2050722851028246
5.3692952245831087 0.6436711307212347
5.3695300394001082 0.5052066962187587
6.4425190256313201 0.0779090338933740
6.4431408264159753 0.9301470231775558
7.3987051849267198 0.3597971485245771
7.4000000000000004 0.5501315719774316
8.2703170169981490 0.6168008858342939
8.2703170186169910 0.0657706978814082
8.2744787177277033 0.1538963583117275
9.0716605400218420 0.0388215449124417
9.0717525695763239 0.0001393176833293
9.0779573700825882 0.7398225133636575
9.8158479727871466 0.0323523505639767
9.8329710145236273 0.6994312298322071
10.5322701429855243 0.3445066894411610
10.5554980403679206 0.3479797371287121
11.1928014097499151 0.3350715453542674
11.2500000000000000 0.3277624916758338
11.8644882799821758 0.6230721128227240
12.4167368356558576 0.2385232845857049
12.5197198017213580 0.3660605506427580
13.0197418770331836 0.4120952055103961
13.2500000000000000 0.2183609716870271
13.5261819303942481 0.1406108121840384
13.7500000000000000 0.4449292951498889
14.2500000000000000 0.5102977441298654
14.7500000000000000 0.4878904548193388
15.0151906111108246 0.0171304867527379
15.2500000000000000 0.4882763377206276
15.7500000000000000 0.5068536280333230
16.2500000000000000 0.4705608730116428
16.4523789758929055 0.0596238859751432
16.7500000000000000 0.3942586486350624
16.9643802732782163 0.1399269849976033
17.2500000000000000 0.3415261148294724
17.5157017652310110 0.2164164731089780
17.7500000000000000 0.2300018431004125
17.9157646635347376 0.1119561418736022
18.0000000000000000 0.0317914440262251
"""

N = 64
SCALE = 10**23
NODES = range(-8, 10)
LIMIT = -SCALE // 10**11


def require(test):
    if not test:
        raise ArithmeticError("certificate failed")


def samples():
    weights = [tuple(map(D, line.split())) for line in DATA.strip().splitlines()]
    require(all(0 <= x <= 18 and p > 0 for x, p in weights))
    mass = sum(p for x, p in weights)
    require(mass < 21)
    terms = [((-x).exp(), p) for x, p in weights]
    a = D(-18).exp()
    entropy = D(0)
    logs = []
    for j in range(-48*N, 23*N+1):
        t = (D(j)/N).exp()
        b = 1 - (-a*t).exp()
        for r, p in terms:
            y = t*r
            if y < 160:
                b += p*y*(-y).exp()
        require(b > D("1e-22") and b < D("1.8"))
        if j >= 0:
            require(b > D(".72"))
        u = b.ln()
        logs.append(int(SCALE*u))
        entropy += b*u
    require(mass-18-entropy/N > D("2.5771735151"))
    require(mass-18 < D("2.5771735584"))
    return logs


def kernel(j):
    t = (D(j)/N).exp()
    return int(SCALE*t*(-t).exp()) if t < 160 else 0


def basis():
    # Lagrange cardinal polynomials in Bernstein form on [0,1].
    rows = []
    for i in NODES:
        c = [Fraction(1)]
        for k in NODES:
            if i != k:
                c = [(a-k*b)/(i-k) for a, b in zip([0]+c, c+[0])]
        rows.append([sum(c[k]*comb(j, k)/comb(17, k) for k in range(j+1))
                     for j in range(18)])
    return list(zip(*rows))


def certify(c, depth=0):
    if min(c) >= LIMIT:
        return
    require(depth < 20 and min(c[0], c[-1]) >= LIMIT)
    left, right = [], []
    while c:
        left.append(c[0])
        right.append(c[-1])
        c = [(a+b)//2 for a, b in zip(c, c[1:])]
    certify(left, depth+1)
    certify(right[::-1], depth+1)


def check():
    with localcontext() as ctx:
        ctx.prec = 55
        logs = samples()
        table = [kernel(j) for j in range(-99*N, 24*N+1)]
    vals = []
    for i in range(-8, 50*32+9):
        start = 51*N - 2*i
        v = sum(a*b for a, b in zip(logs, table[start:start+len(logs)]))
        vals.append(v//(SCALE*N))
    mat = basis()
    for i in range(50*32):
        c = [int_sum(row, vals[i:i+18]) for row in mat]
        certify(c)
    print("1600 panels certified. 2.577173515 < d < 2.577173559")


def int_sum(row, vals):
    return sum(a*b for a, b in zip(row, vals))//1


if __name__ == "__main__":
    check()
