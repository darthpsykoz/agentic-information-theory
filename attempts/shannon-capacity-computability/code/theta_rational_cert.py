"""Exact rational upper certificates  theta(G) <= t  (hence Theta(G) <= t and alpha(G^k) <= t^k).

Lovasz (1979), Thm 3:  theta(G) = min lambda_max(A) over real symmetric A with A_ij = 1 whenever i = j or ij is a
NON-edge (entries on edges free).  So a rational symmetric A of that shape with t*I - A positive definite proves
theta(G) < t.  The edge entries are taken from a numerical SDP solution, rounded to denominator 10^4; positive
definiteness of t*I - A is then checked EXACTLY (Fraction arithmetic, all leading pivots of Gaussian elimination > 0).
Run: python3 theta_rational_cert.py <graph6> <t as fraction, e.g. 613/200>
"""
import networkx as nx, numpy as np, cvxpy as cp, sys
from fractions import Fraction as Fr

def numeric_A(G):
    n = G.number_of_nodes(); E = list(G.edges())
    y = cp.Variable(len(E)); t = cp.Variable()
    A = np.ones((n, n))
    M = A.copy(); expr = cp.Constant(A)
    for k, (i, j) in enumerate(E):
        B = np.zeros((n, n)); B[i, j] = B[j, i] = 1; expr = expr + y[k] * B
    prob = cp.Problem(cp.Minimize(t), [t * np.eye(n) - expr >> 0]); prob.solve(solver=cp.CLARABEL)
    return E, y.value, t.value

def exact_pd(M):
    M = [row[:] for row in M]; n = len(M)
    for k in range(n):
        if M[k][k] <= 0: return False
        for i in range(k + 1, n):
            f = M[i][k] / M[k][k]
            for j in range(k, n): M[i][j] -= f * M[k][j]
    return True

if __name__ == "__main__":
    g6, t = sys.argv[1], Fr(sys.argv[2])
    G = nx.from_graph6_bytes(g6.encode()); n = G.number_of_nodes()
    E, y, tnum = numeric_A(G)
    A = [[Fr(1)] * n for _ in range(n)]
    for (i, j), v in zip(E, y):
        q = 1 + Fr(round(v * 10000), 10000); A[i][j] = A[j][i] = q   # A = J + sum_e y_e (E_ij + E_ji)
    M = [[(t if i == j else 0) - A[i][j] for j in range(n)] for i in range(n)]
    ok = exact_pd(M)
    print(g6, "numerical theta = %.6f;" % tnum, "certificate  t*I - A positive definite for t = %s (= %.6f):" % (t, float(t)), ok)
    print("  edge entries of A:", {e: str(A[e[0]][e[1]]) for e in E})
