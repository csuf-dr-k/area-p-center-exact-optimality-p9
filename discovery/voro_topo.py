"""Untrusted float exploration: clipped Voronoi topology of a 9-center layout and the
convex incidence-model value v_M = min_{w,F} max_e |w_v - F_i|^2 for a topology M."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.optimize import minimize

def topo(F, tol=1e-12):
    """Return list of classes (kind, owners tuple, fixedspec, point, margin).
    kind 0 corner, 1 edge point, 2 interior triple. fixedspec: dict coord->value."""
    F = np.asarray(F, float); n = len(F)
    out = []
    def margin(w, own):
        d = ((F - w)**2).sum(1)
        do = max(d[list(own)])
        rest = [d[i] for i in range(n) if i not in own]
        return min(rest) - do, do
    for cx in (0.0, 1.0):
        for cy in (0.0, 1.0):
            w = np.array([cx, cy]); d = ((F - w)**2).sum(1); i = int(np.argmin(d))
            m, do = margin(w, (i,))
            out.append((0, (i,), {0: cx, 1: cy}, w, m, do))
    edges = [(0, 0.0), (0, 1.0), (1, 0.0), (1, 1.0)]  # (fixed coord, value)
    for fc, val in edges:
        fr = 1 - fc
        for i, j in itertools.combinations(range(n), 2):
            # point with coord fc = val, equidistant from F_i, F_j
            a = F[i]; b = F[j]
            den = 2 * (b[fr] - a[fr])
            if abs(den) < 1e-15: continue
            num = (b @ b - a @ a) - 2 * (b[fc] - a[fc]) * val
            u = num / den
            if not (0 < u < 1): continue
            w = np.zeros(2); w[fc] = val; w[fr] = u
            m, do = margin(w, (i, j))
            out.append((1, (i, j), {fc: val}, w, m, do))
    for i, j, k in itertools.combinations(range(n), 3):
        A = np.array([F[j] - F[i], F[k] - F[i]]) * 2
        if abs(np.linalg.det(A)) < 1e-15: continue
        rhs = np.array([F[j] @ F[j] - F[i] @ F[i], F[k] @ F[k] - F[i] @ F[i]])
        w = np.linalg.solve(A, rhs)
        if not (0 < w[0] < 1 and 0 < w[1] < 1): continue
        m, do = margin(w, (i, j, k))
        out.append((2, (i, j, k), {}, w, m, do))
    return out

def actual(F, tol=-1e-12):
    return [c for c in topo(F) if c[4] >= tol]

def model_value(F0, classes, box=None, iters=400):
    """min over F (18) and free witness coords of max_e |w_v - F_i|^2. classes: list of (owners, fixedspec)."""
    F0 = np.asarray(F0, float)
    # variable layout: F (2n), then free coords per class
    n = len(F0); idx = []; x0 = list(F0.ravel())
    for own, fx in classes:
        ent = []
        # initial witness: tie point estimate = mean of owners projected
        w0 = F0[list(own)].mean(0)
        for c in (0, 1):
            if c in fx: ent.append(('f', fx[c]))
            else: ent.append(('v', len(x0))); x0.append(w0[c])
        idx.append(ent)
    x0 = np.array(x0 + [0.06])
    S = len(x0) - 1
    def wpt(x, ent): return np.array([e[1] if e[0] == 'f' else x[e[1]] for e in ent])
    cons = []
    for (own, fx), ent in zip(classes, idx):
        for i in own:
            def g(x, ent=ent, i=i):
                w = wpt(x, ent); f = x[2*i:2*i+2]
                return x[S] - ((w - f)**2).sum()
            cons.append({'type': 'ineq', 'fun': g})
    bounds = [(None, None)] * len(x0)
    if box is not None:
        for q in range(2*n): bounds[q] = (box[q][0], box[q][1])
    res = minimize(lambda x: x[S], x0, method='SLSQP', constraints=cons, bounds=bounds,
                   options={'maxiter': iters, 'ftol': 1e-15})
    return res.fun, res

if __name__ == '__main__':
    from cand import C, t
    F = np.array([[float(p[0]), float(p[1])] for p in C]); ts = float(t)
    cls = topo(F)
    act = sorted([c for c in cls if c[4] > -1e-9], key=lambda c: (c[0], c[1]))
    print('t* =', ts, 'actual classes', len(act))
    for c in act: print(c[0], c[1], c[2], np.round(c[3], 5), 'margin %.3e' % c[4], 'excess %.3e' % (c[5]-ts))
    near = sorted([c for c in cls if -0.02 < c[4] <= -1e-9], key=lambda c: -c[4])
    print('near non-classes')
    for c in near[:25]: print(c[0], c[1], c[2], np.round(c[3], 5), 'margin %.3e' % c[4], 'dist2-t %.3e' % (c[5]-ts))
    v, r = model_value(F, [(c[1], c[2]) for c in act])
    print('v_M(optimal topology) - t* = %.3e' % (v - ts), r.message)
