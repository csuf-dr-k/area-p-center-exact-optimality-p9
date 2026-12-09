"""Untrusted float: margins of the 20 optimal classes and the 8 flip classes, excluding quadrilateral partners."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from voro_topo import topo
from cand import C, t
F = np.array([[float(p[0]), float(p[1])] for p in C]); ts = float(t)
QUADS = {'A': ((0,2,3),(1,2,3),(0,1,2),(0,1,3)), 'B': ((3,6,7),(6,7,8),(3,6,8),(3,7,8)),
         'C': ((0,3,4),(3,4,7),(0,3,7),(0,4,7)), 'D': ((1,3,6),(1,5,6),(1,3,5),(3,5,6))}
def circ(o):
    i,j,k = o
    A = np.array([F[j]-F[i], F[k]-F[i]])*2
    rhs = np.array([F[j]@F[j]-F[i]@F[i], F[k]@F[k]-F[i]@F[i]])
    return np.linalg.solve(A, rhs)
quadset = {}
for q,(a1,a2,b1,b2) in QUADS.items():
    four = set(a1)|set(a2)
    for c in (a1,a2,b1,b2): quadset[c] = four
cls = [c for c in topo(F) if c[4] > -1e-9]
allc = [(c[1], c[3]) for c in cls] + [(c, circ(c)) for q in QUADS.values() for c in q[2:]]
for own, w in allc:
    d = ((F-w)**2).sum(1); do = max(d[list(own)])
    excl = quadset.get(tuple(own), set(own))
    rest = sorted((d[i]-do, i) for i in range(9) if i not in excl)
    part = sorted((d[i]-do, i) for i in excl if i not in own)
    print(own, np.round(w,4), 'R2-t %.4f' % (do-ts), 'nonpartner margin %.4f (ctr %d)' % rest[0], 'partner', [('%.4f' % m, i) for m,i in part])
