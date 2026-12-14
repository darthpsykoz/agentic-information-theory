#!/usr/bin/env python3
"""Referee cross-check (float64, NOT a proof): finite-n capacities vs the certified kappa.

Uses the unrefereed float64 table 20261212_kn_table_n1-341.csv (C_n in nats, n<=341).
y_n = sqrt(n) (C_n - 0.5 ln(n pi/(2e))) should tend to kappa.  We fit
y_n = kappa + a n^{-1/2} + b n^{-1} (+ c n^{-3/2}) with kappa free and with kappa
fixed at the certified midpoint, and also report the scaled zero mass e^{C_n} w0_n.
"""
import csv, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
rows = list(csv.DictReader(open(os.path.join(HERE, '20261212_kn_table_n1-341.csv'))))
n = np.array([float(r['n']) for r in rows]); C = np.array([float(r['C_nats']) for r in rows])
w0 = np.array([float(r['w0']) for r in rows])
y = np.sqrt(n) * (C - 0.5 * np.log(n * np.pi / (2 * np.e)))
z = np.exp(C) * w0
KAPPA = 1.2891146815
for lo in (50, 100, 150):
    m = n >= lo
    for pw in ([0, -0.5, -1], [0, -0.5, -1, -1.5]):
        A = np.vstack([n[m]**q for q in pw]).T
        c = np.linalg.lstsq(A, y[m], rcond=None)[0]
        cz = np.linalg.lstsq(A, z[m], rcond=None)[0]
        A2 = A[:, 1:]
        c2 = np.linalg.lstsq(A2, y[m] - KAPPA, rcond=None)[0]
        print(f'n>={lo} powers {pw}: kappa_fit={c[0]:.7f} rms={np.std(A@c-y[m]):.1e} | '
              f'kappa fixed rms={np.std(A2@c2-(y[m]-KAPPA)):.1e} | w0 limit fit={cz[0]:.6f}')
print('n=341: y_n =', y[-1], ' e^C w0 =', z[-1])
