"""Own exploration: stress weights, critical subspace, quadratic growth. Float/mp, untrusted."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, mpmath as mp
from cand import *
mp.mp.dps = 50
# variables: centers 18 (x0,y0,...), then free contact coords
free = {j:[h for h in range(2) if h not in FIXED.get(j,set())] for j in range(18)}
vidx = {}; n = 18
for j in range(18):
    for h in free[j]: vidx[(j,h)] = n; n += 1
assert n == 38
E = [(j,i) for j in range(18) for i in INC[j]]
assert len(E) == 38
A = mp.matrix(38, 38)   # column e = gradient of h_e/2
for e,(j,i) in enumerate(E):
    for h in range(2):
        A[2*i+h, e] = C[i][h]-V[j][h]
        if (j,h) in vidx: A[vidx[(j,h)], e] = V[j][h]-C[i][h]
# null space of A via SVD in mp
U,S,Vt = mp.svd_r(A)
print('smallest singular values', [mp.nstr(S[i],5) for i in range(33,38)])
lam = [Vt[37,e] for e in range(38)]
s = sum(lam); lam = [x/s for x in lam]
for e,(j,i) in enumerate(E): print(e,(j,i), mp.nstr(lam[e],10))
print('min positive', mp.nstr(min(x for x in lam if abs(x)>1e-30),8))
np.save('lam.npy', np.array([float(x) for x in lam]))
# critical subspace: z with grad h_e . z = 0 for positive edges
pos = [e for e in range(38) if abs(lam[e]) > 1e-20]
G = np.array([[float(A[r,e]) for r in range(38)] for e in pos])
u,sv,vt = np.linalg.svd(G)
print('G singular values tail', sv[-5:])
crit = vt[len(pos)-1-0:] if False else vt[-(38-np.linalg.matrix_rank(G, tol=1e-10)):]
print('critical subspace dim', crit.shape[0])
np.save('crit.npy', crit)
# quadratic form K on dF: min over dv sum lam |dv_j - dF_i|^2
lamf = np.array([float(x) for x in lam])
Qm = np.zeros((38,38))
for e,(j,i) in enumerate(E):
    for h in range(2):
        g = np.zeros(38); g[2*i+h] = -1
        if (j,h) in vidx: g[vidx[(j,h)]] = 1
        Qm += lamf[e]*np.outer(g,g)
QFF = Qm[:18,:18]; QFV = Qm[:18,18:]; QVV = Qm[18:,18:]
K = QFF - QFV @ np.linalg.solve(QVV, QFV.T)
w = np.linalg.eigvalsh(K)
print('K eigenvalues', w)
# growth along critical directions
for r in range(crit.shape[0]):
    dF = crit[r,:18]; print('crit dir', r, 'dF norm', np.linalg.norm(dF), 'K(dF)/|dF|^2', dF@K@dF/(dF@dF), 'supnorm', np.abs(dF).max())
np.save('K.npy', K)
