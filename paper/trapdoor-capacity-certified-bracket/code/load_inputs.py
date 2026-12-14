"""Write P<m>.npy files from inputs.json (used by certify_lb.py).  Usage: python3 load_inputs.py"""
import json, numpy as np
d = json.load(open('inputs.json'))
for key, v in d.items():
    if key.startswith('order'):
        p1 = np.array(v, dtype=float) / d['denominator']
        np.save(f"P{key[5:]}.npy", np.stack([1 - p1, p1], 1))
