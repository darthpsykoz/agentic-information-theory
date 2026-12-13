#!/usr/bin/env python3
"""Auxiliary checks for the attempt file (cut-set at s > a + a^2, high-SNR NNC constant,
grid cross-check of the EGN optimiser).  Run: python3 checks.py"""
import numpy as np
from line2 import sym_gains, cutset, nnc
from pooled import grid_check, pooled_relays, pooled_dest
LN2 = np.log(2)
for a, s in [(0.25, 1), (1, 4)]:
    B, _ = cutset(sym_gains(a, s), starts=20)
    print(f"cut-set a={a}, s={s}: {B / LN2:.6f} bits  (source cut F(a+2s) = {0.5*np.log2(1+a+2*s):.6f})")
c_closed = (11 - 2 * np.sqrt(10)) / 3
for t in [1e4, 1e6]:
    R, x = nnc(sym_gains(t, t), starts=20)
    print(f"t={t:g}: NNC {R / LN2:.6f} bits, 2^(2R)/t = {np.exp(2 * R) / t:.6f}, "
          f"Q = {np.round(np.exp(x), 4)}, closed form c_NNC = {c_closed:.6f}")
print("grid max EGN, pooled relays a=s=1:", grid_check(*pooled_relays(1, 1)) / LN2)
print("grid max EGN, pooled (R2,D) a=s=1:", grid_check(*pooled_dest(1)) / LN2)
