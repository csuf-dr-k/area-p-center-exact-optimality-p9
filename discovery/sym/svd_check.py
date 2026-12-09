import sys, os, pickle
sys.path.insert(0, '/home/pkalczynski/lean-proofs/MathResearch/Research/ExactOptimalityP9/discovery')
import sympy as sp, mpmath as mp
mp.mp.dps = 60
from cand import X
G, beta = pickle.load(open('G.pkl', 'rb'))
a, b, c, k = sp.symbols('a b c k')
sub = {a: sp.Float(str(X[0]), 60), b: sp.Float(str(X[1]), 60), c: sp.Float(str(X[2]), 60), k: sp.Float(str(X[3]), 60)}
Gm = mp.matrix([[mp.mpf(str(sp.N(G[r, s].subs(sub), 60))) for s in range(18)] for r in range(18)])
U, S, Vt = mp.svd_r(Gm)
print('singular values:', [mp.nstr(S[i], 5) for i in range(18)])
for r in (17, 16):
    print('null vec', r, [mp.nstr(Vt[r, j], 6) for j in range(18)])
