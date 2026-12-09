"""Untrusted float: for product neighborhoods N(h) (each center coordinate within h of the candidate,
clipped to Q), estimate worst legitimacy margins of the 28 classes w.r.t. non-partners, the convex-position
sign conditions of the four quadrilaterals, by random sampling plus local minimization."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.optimize import minimize
from cand import C, t
F0 = np.array([[float(p[0]), float(p[1])] for p in C]); ts = float(t)
QUADS = {'A': ((0,2,3),(1,2,3),(0,1,2),(0,1,3)), 'B': ((3,6,7),(6,7,8),(3,6,8),(3,7,8)),
         'C': ((0,3,4),(3,4,7),(0,3,7),(0,4,7)), 'D': ((1,3,6),(1,5,6),(1,3,5),(3,5,6))}
BND = [((4,7),0,0.0),((7,8),0,0.0),((1,2),0,1.0),((1,5),0,1.0),((5,6),1,0.0),((6,8),1,0.0),((0,2),1,1.0),((0,4),1,1.0)]
COR = [((8,),0.,0.),((4,),0.,1.),((5,),1.,0.),((2,),1.,1.)]
quadset = {}
for q,cs in QUADS.items():
    four = set(cs[0])|set(cs[1])
    for c in cs: quadset[c] = four
def circ(F, o):
    i,j,k = o
    A = np.array([F[j]-F[i], F[k]-F[i]])*2
    rhs = np.array([F[j]@F[j]-F[i]@F[i], F[k]@F[k]-F[i]@F[i]])
    return np.linalg.solve(A, rhs)
def bpt(F, own, fc, val):
    i,j = own; fr = 1-fc; a=F[i]; b=F[j]
    u = ((b@b-a@a) - 2*(b[fc]-a[fc])*val)/(2*(b[fr]-a[fr]))
    w = np.zeros(2); w[fc]=val; w[fr]=u; return w
def margins(F, reach=False):
    """list of (name, margin). Voronoi margin: min nonpartner d2 - owner d2; also in-Q margin."""
    out = []
    for own,fc,val in BND:
        w = bpt(F, own, fc, val); d = ((F-w)**2).sum(1); do = d[own[0]]
        out.append((str(own), min(d[i] for i in range(9) if i not in own) - (ts if reach else do)))
        out.append((str(own)+'inQ', min(w[1-fc], 1-w[1-fc])))
    for own,cx,cy in COR:
        w = np.array([cx,cy]); d = ((F-w)**2).sum(1)
        out.append((str(own), min(d[i] for i in range(9) if i not in own) - (ts if reach else d[own[0]])))
    for q,cs in QUADS.items():
        four = set(cs[0])|set(cs[1])
        for o in cs:
            w = circ(F, o); d = ((F-w)**2).sum(1); do = d[o[0]]
            out.append((str(o), min(d[i] for i in range(9) if i not in four) - (ts if reach else do)))
            out.append((str(o)+'inQ', min(w[0],1-w[0],w[1],1-w[1])))
        # convex position: diagonal of current pair (shared edge) separates the two other points
        a1,a2,b1,b2 = cs
        e = sorted(set(a1)&set(a2)); p = [x for x in a1 if x not in e][0]; r = [x for x in a2 if x not in e][0]
        def orient(u,v,w): return (F[v][0]-F[u][0])*(F[w][1]-F[u][1])-(F[v][1]-F[u][1])*(F[w][0]-F[u][0])
        # p and r on opposite sides of line e0e1, and e0,e1 on opposite sides of line pr
        out.append((q+'cvx1', -orient(e[0],e[1],p)*orient(e[0],e[1],r)))
        out.append((q+'cvx2', -orient(p,r,e[0])*orient(p,r,e[1])))
    return out
def worst(h, nsamp, reach, rng):
    lo = np.clip(F0-h,0,1); hi = np.clip(F0+h,0,1)
    names = [m[0] for m in margins(F0, reach)]
    best = {n: (1e9, None) for n in names}
    for s in range(nsamp):
        F = rng.uniform(lo, hi)
        for n,m in margins(F, reach):
            if m < best[n][0]: best[n] = (m, F.copy())
    # local minimization from best samples for each name
    res = {}
    for k,n in enumerate(names):
        m0, Fs = best[n]
        def f(x, k=k): return margins(x.reshape(9,2), reach)[k][1]
        r = minimize(f, Fs.ravel(), method='L-BFGS-B', bounds=list(zip(lo.ravel(), hi.ravel())))
        res[n] = min(m0, r.fun)
    return res
if __name__ == '__main__':
    rng = np.random.default_rng(3)
    reach = len(sys.argv) > 2 and sys.argv[2] == 'reach'
    for h in [float(x) for x in sys.argv[1].split(',')]:
        res = worst(h, 4000, reach, rng)
        bad = sorted(res.items(), key=lambda z: z[1])[:8]
        print('h=%.3f reach=%d worst:' % (h, reach), ', '.join('%s %.4f' % b for b in bad), flush=True)
