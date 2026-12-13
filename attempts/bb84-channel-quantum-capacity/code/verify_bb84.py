#!/usr/bin/env python3
"""Interval certificates for the BB84 oscillator limit, with two independent checkers.

Certificate JSON field "p" = [num, den] is the exact rational BB84 flip probability q.
BB84 Pauli weights (I, X, Y, Z) = ((1-q)^2, q(1-q), q^2, q(1-q)); Bloch multipliers
(1-2q, (1-2q)^2, 1-2q), pole Y, a = 1-2q, b = (1-2q)^2. The LAN limit is the
additive-noise channel Phi = Amp_g o Loss_tau with tau = 2b/(1+b) = 1/g, noise
v = (1-b)/(2b) (vacuum quadrature variance 1/2).

Checker 1 (--checker iv): verify_iv.py (mpmath.iv) from
  attempts/quantum-capacity-two-pauli/code/gemini-oscillator, with only its channel
  parameter map replaced by the BB84 one above.
Checker 2 (--checker arb): indep_check.py (python-flint Arb) from
  attempts/quantum-capacity-two-pauli/code/audit-2026-12-02, with only its Pauli-weight
  table replaced by the BB84 weights; it derives (pole, a, b, tau, g) itself and checks
  Kraus completeness / moments of the resulting Gaussian channel.

usage: verify_bb84.py cert.json --checker iv  [--dps 45] [--polish-dd]
       verify_bb84.py cert.json --checker arb [--prec 320]
"""
import json
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
CODE2P = HERE.parents[1] / "quantum-capacity-two-pauli" / "code"


def bb84_tau_invg(q):
    b = (1 - 2 * q) ** 2
    tau = 2 * b / (1 + b)
    return tau, tau


def bb84_weights(q):
    return ((1 - q) ** 2, q * (1 - q), q * q, q * (1 - q))


def main():
    args = sys.argv[1:]
    cert = Path(args[0])
    checker = args[args.index("--checker") + 1]
    q = Fraction(*json.loads(cert.read_text())["p"])
    b = (1 - 2 * q) ** 2
    v = (1 - b) / (2 * b)
    print(f"BB84 q = {q} = {float(q):.10f}; b = {b}; additive noise v = {v} = {float(v):.10f}", flush=True)
    if checker == "iv":
        sys.path.insert(0, str(CODE2P / "gemini-oscillator"))
        import verify_iv as vi
        vi.channel_params = lambda ch, n, d: bb84_tau_invg(Fraction(n, d))
        dps = int(args[args.index("--dps") + 1]) if "--dps" in args else 45
        vi.verify_certificate(cert, "bb84", dps, 0, polish_dd=("--polish-dd" in args))
    elif checker == "arb":
        sys.path.insert(0, str(CODE2P / "audit-2026-12-02"))
        import indep_check as ic
        ic.pauli_weights = lambda ch, p: bb84_weights(p)
        prec = args[args.index("--prec") + 1] if "--prec" in args else "320"
        # channel label is required by its CLI; the patched weight table ignores it
        sys.argv = ["indep_check.py", str(cert), "--channel", "twopauli", "--prec", prec]
        ic.main()
    else:
        raise SystemExit("unknown checker")


if __name__ == "__main__":
    main()
