"""Own exploration (float, untrusted): does the convex incidence relaxation exclude near-field boxes?"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.optimize import minimize
from cand import *
Cf = np.array([[float(x) for x in c] for c in C]); Vf = np.array([[float(x) for x in v] for v in V])
tS = float(t); TT = tS + 1e-20
K = np.load(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'K.npy'))
crit = np.load(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'crit.npy'))
# witness classes: (owners tuple, fixed dict {coord: value})
def tie_pt(own, fixed, F):
    if len(own) == 1:
        return np.array([fixed[0], fixed[1]])
    if len(own) == 2:
        (h, X), = fixed.items(); fr = 1-h; p, q = F[own[0]], F[own[1]]
        den = 2*(q[fr]-p[fr])
        if abs(den) < 1e-12: return None
        w = np.zeros(2); w[h] = X; w[fr] = ((q[h]-X)**2 + q[fr]**2 - (p[h]-X)**2 - p[fr]**2)/den; return w
    p, q, r = F[own[0]], F[own[1]], F[own[2]]
    A = 2*np.array([q-p, r-p]); b = np.array([q@q-p@p, r@r-p@p])
    if abs(np.linalg.det(A)) < 1e-12: return None
    return np.linalg.solve(A, b)
def cls_margin(cl, F):
    own, fixed = cl
    w = tie_pt(own, fixed, F)
    if w is None: return -1, None
    fr = [h for h in (0,1) if h not in fixed]
    m = min([min(w[h], 1-w[h])*0.3 for h in fr] + [1.0])   # in-Q margin over free coords (scaled)
    do = ((w-F[own[0]])**2).sum()
    for n in range(9):
        if n in own: continue
        m = min(m, ((w-F[n])**2).sum() - do)
    return m, w
def legit(cl, F, wbox):
    m0, w = cls_margin(cl, F)
    if m0 <= 0: return False
    # gradient-based variation estimate (heuristic)
    g = np.zeros(18); h = 1e-7
    for q in range(18):
        Fp = F.copy().reshape(-1); Fp[q] += h
        mp_, _ = cls_margin(cl, Fp.reshape(9,2)); g[q] = (mp_-m0)/h
    return m0 - 1.5*np.abs(g)@np.repeat(wbox,1) - 20*(wbox**2).sum() > 0
CONTACT_CLS = []
for j in range(18):
    fx = {h: float(V[j][h]) for h in FIXED.get(j, set())}
    CONTACT_CLS.append((tuple(INC[j]), fx))
def voronoi_classes(F, R):
    out = []
    for cx,cy in [(0,0),(1,0),(0,1),(1,1)]:
        d = ((F-np.array([cx,cy]))**2).sum(1); o = int(np.argmin(d)); out.append(((o,), {0:cx,1:cy}))
    for i in range(9):
        for j in range(i+1,9):
            for h in (0,1):
                for X in (0.0,1.0):
                    cl = ((i,j), {h:X}); m, w = cls_margin(cl, F)
                    if w is not None and m > -1e-9 and ((w-F[i])**2).sum() > (R-0.06)**2: out.append(cl)
            for k in range(j+1,9):
                cl = ((i,j,k), {}); m, w = cls_margin(cl, F)
                if w is not None and m > -1e-9 and ((w-F[i])**2).sum() > (R-0.06)**2: out.append(cl)
    return out
def relax_value(classes, lo, hi):
    # variables: F (18), then free coords of each class witness
    inc = []; nfree = 0; slots = []
    for cl in classes:
        own, fixed = cl; fr = [h for h in (0,1) if h not in fixed]
        slots.append((nfree, fr)); nfree += len(fr)
    def unpack(x):
        F = x[:18].reshape(9,2); ws = []
        for (cl,(st,fr)) in zip(classes, slots):
            w = np.zeros(2)
            for h,v in cl[1].items(): w[h] = v
            for t_,h in enumerate(fr): w[h] = x[18+st+t_]
            ws.append(w)
        return F, ws
    def qs(x):
        F, ws = unpack(x)
        return np.array([((w-F[i])**2).sum() for cl,w in zip(classes,ws) for i in cl[0]])
    Fc = (lo+hi)/2
    w0 = []
    for cl,(st,fr) in zip(classes, slots):
        w = tie_pt(cl[0], cl[1], Fc.reshape(9,2))
        for h in fr: w0.append(w[h])
    x0 = np.concatenate([Fc, w0, [qs(np.concatenate([Fc,w0])).max()]])
    cons = [{'type':'ineq','fun':lambda x: x[-1]-qs(x[:-1])}]
    bnds = [(l,h) for l,h in zip(lo,hi)] + [(None,None)]*nfree + [(None,None)]
    res = minimize(lambda x: x[-1], x0, method='SLSQP', constraints=cons, bounds=bnds, options={'maxiter':500,'ftol':1e-15})
    return res.x[-1]
def true_radius2(F):
    # covering radius via max over Voronoi vertices (all classes with m>=0)
    best = 0
    for cl in voronoi_classes(F, 0.0):
        m, w = cls_margin(cl, F)
        if w is None or m < -1e-12: continue
        best = max(best, ((w-F[cl[0][0]])**2).sum())
    return best
rng = np.random.default_rng(3)
def edge_grad(j, i):
    g = np.zeros(38); free = {jj:[h for h in range(2) if h not in FIXED.get(jj,set())] for jj in range(18)}
    idx = {}; n = 18
    for jj in range(18):
        for h in free[jj]: idx[(jj,h)] = n; n += 1
    for h in range(2):
        g[2*i+h] = Cf[i][h]-Vf[j][h]
        if (j,h) in idx: g[idx[(j,h)]] = Vf[j][h]-Cf[i][h]
    return g
gz = [edge_grad(0,8), edge_grad(14,5)]
def cone_dir():
    while True:
        c = rng.normal(size=crit.shape[0]); z = crit.T @ c
        if all(g@z <= 0 for g in gz): return z
F0 = Cf.reshape(-1)
for trial in range(12):
    # direction: random mix of critical directions plus a small transverse part
    cvec = cone_dir()[:18]
    d = cvec/np.abs(cvec).max()
    for dl in [0.015, 0.025]:
        F = F0 + dl*d
        r2 = true_radius2(F.reshape(9,2))
        line = f'trial {trial} delta {dl}: excess {r2-tS:.3e} K-form {dl*dl*d@K@d:.3e} |'
        for wb in [0.0005, 0.002]:
            lo, hi = F-wb, F+wb
            classes = [cl for cl in CONTACT_CLS if legit(cl, F.reshape(9,2), np.full(18,wb))]
            vcl = [cl for cl in voronoi_classes(F.reshape(9,2), np.sqrt(tS)) if legit(cl, F.reshape(9,2), np.full(18,wb))]
            allc = classes + [c for c in vcl if c not in classes]
            val = relax_value(allc, lo, hi)
            line += f' w={wb}: legitC {len(classes)}/18 +V {len(allc)-len(classes)} relax-excess {val-tS:.3e} {"EXCL" if val>TT else "--"} |'
        print(line, flush=True)
