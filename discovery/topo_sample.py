"""Own exploration: true moving-contact topology validity for random perturbations (float)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from cand import *
Cf = np.array([[float(x) for x in c] for c in C]); Vf = np.array([[float(x) for x in v] for v in V])
def tie(j, F):
    own = INC[j]; fm = FIXED.get(j, set())
    if len(own) == 1: return Vf[j].copy()
    if len(fm) == 1:
        h = list(fm)[0]; fr = 1 - h; p, q = F[own[0]], F[own[1]]; X = Vf[j][h]
        # |w-p|^2 = |w-q|^2, w[h] = X
        num = (q[h]-X)**2 + q[fr]**2 - (p[h]-X)**2 - p[fr]**2
        w = np.zeros(2); w[h] = X; w[fr] = num / (2*(q[fr]-p[fr])); return w
    p, q, r = F[own[0]], F[own[1]], F[own[2]]
    A = 2*np.array([q-p, r-p]); b = np.array([q@q-p@p, r@r-p@p])
    return np.linalg.solve(A, b)
def margin(F):
    m = 1e9
    for j in range(18):
        w = tie(j, F); o = INC[j][0]; do = ((w-F[o])**2).sum()
        if w.min() < -1e-12 or w.max() > 1+1e-12: return -1
        for n in range(9):
            if n in INC[j]: continue
            m = min(m, ((w-F[n])**2).sum() - do)
    return m
rng = np.random.default_rng(1)
for dl in [0.005, 0.01, 0.02, 0.03, 0.04, 0.05, 0.07, 0.1]:
    bad = 0; mins = []
    for _ in range(4000):
        F = Cf + dl*rng.uniform(-1,1,size=(9,2))
        mg = margin(F); mins.append(mg); bad += mg < 0
    print(f'delta {dl}: invalid fraction {bad/4000:.4f}, min margin {min(mins):.4g}')
# worst case by optimization: minimize margin over sup-ball
from scipy.optimize import minimize
for dl in [0.01, 0.015, 0.02, 0.025, 0.03]:
    best = 1e9
    for s in range(40):
        x0 = dl*rng.uniform(-1,1,18)
        res = minimize(lambda x: margin(Cf + x.reshape(9,2)), x0, method='Powell', bounds=[(-dl,dl)]*18, options={'maxiter':3000,'xtol':1e-6,'ftol':1e-9})
        best = min(best, res.fun)
    print(f'delta {dl}: optimized min margin {best:.4g}')
