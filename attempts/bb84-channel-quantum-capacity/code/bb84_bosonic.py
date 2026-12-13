#!/usr/bin/env python3
"""BB84 (independent X/Z flips, prob q) Y-pole oscillator limit = additive classical
noise channel Phi_v = Amp_{1+v} o Loss_{1/(1+v)}, with v = (1-b)/(2b), b = (1-2q)^2
(vacuum quadrature variance 1/2).

Reuses the two-Pauli evaluator fast_bosonic.py (attempts/quantum-capacity-two-pauli/
code/gemini-oscillator) unchanged; only the channel parameters differ.
"""
import sys
from math import sqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
GEM = HERE.parents[1] / "quantum-capacity-two-pauli" / "code" / "gemini-oscillator"
sys.path.insert(0, str(GEM))
import fast_bosonic as fb  # noqa: E402,F401


def v_of_q(q):
    b = (1 - 2 * q) ** 2
    return (1 - b) / (2 * b)


def q_of_v(v):
    return (1 - 1 / sqrt(1 + 2 * v)) / 2


def params_v(v):
    """(tau, g) for Phi_v = Amp_g o Loss_tau, tau = 1/(1+v), g = 1+v."""
    return 1.0 / (1.0 + v), 1.0 + v


def evaluator(v, M, K, mod_m=3, residues=(0, 1), is_real=True):
    return fb.ModCodeEvaluator(*params_v(v), M=M, K=K, mod_m=mod_m, residues=list(residues),
                               is_real=is_real, include_erasure=True)
