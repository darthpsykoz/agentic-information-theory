# Check the 13 eleven-variable truth tables published with Kavut, "Modified
# Patterson-Wiedemann construction", Des. Codes Cryptogr. 92 (2024) 653-666
# (GitHub Selcuk-kripto/modifiedPW, files TTs11.txt and ADK11.txt).
# usage: python3 check_kavut.py TTs11.txt ADK11.txt
# Prints, for each function: nonlinearity (FWHT), whether it is invariant
# under the order-23 subgroup H = <g^89> in our GF(2^11) (x^11+x^2+1),
# and the case u = f-sign data used in the attempt file.
import sys
import numpy as np
from gf import EXP, ORD, nl_direct

tts_file, adk_file = sys.argv[1], sys.argv[2]
adk = list(map(int, open(adk_file).read().split()))
print("ADK11 equals our power table g^0..g^2046:", adk[:ORD] == EXP[:len(adk[:ORD])] and len(adk) >= ORD)
blocks = open(tts_file).read().split("TT #")[1:]
for blk in blocks:
    head, *rest = blk.split("\n", 1)
    bits = list(map(int, rest[0].split()))[:2048]
    assert len(bits) == 2048
    nl = nl_direct(bits)
    # truth table index = integer vector representation of the field element
    inv = all(bits[EXP[e]] == bits[EXP[(e + 89) % ORD]] for e in range(ORD))
    s = [1 - 2 * bits[EXP[j]] for j in range(89)]
    s0 = 1 - 2 * bits[0]
    print(head.strip(), "| FWHT nl =", nl, "| H23-invariant:", inv,
          "| f(0) =", bits[0], "| sigma =", sum(s), "| u = s0*(s0 - sigma) =", s0 * (s0 - sum(s)) if inv else None)
