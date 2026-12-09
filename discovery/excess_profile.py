"""Own exploration (float): minimal covering-radius excess at sup-distance delta from the candidate."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.optimize import minimize
from cand import *
Cf = np.array([[float(x) for x in c] for c in C]).reshape(-1); tS = float(t)
def classes(F):
    F = F.reshape(9,2); out = []
    for cx,cy in [(0,0),(1,0),(0,1),(1,1)]:
        d = ((F-np.array([cx,cy]))**2).sum(1); out.append(('c', int(np.argmin(d)), (cx,cy)))
    for i in range(9):
        for j in range(i+1,9):
            for h in (0,1):
                for X in (0.0,1.0):
                    fr = 1-h; p, q = F[i], F[j]; den = 2*(q[fr]-p[fr])
                    if abs(den) < 1e-12: continue
                    w = np.zeros(2); w[h] = X; w[fr] = ((q[h]-X)**2 + q[fr]**2 - (p[h]-X)**2 - p[fr]**2)/den
                    if not (0 <= w[fr] <= 1): continue
                    d = ((F-w)**2).sum(1)
                    if d.min() >= d[i]-1e-12: out.append(('s', (i,j), (h,X)))
            for k in range(j+1,9):
                p,q,r = F[i],F[j],F[k]; A = 2*np.array([q-p,r-p])
                if abs(np.linalg.det(A)) < 1e-12: continue
                w = np.linalg.solve(A, [q@q-p@p, r@r-p@p])
                if w.min() < 0 or w.max() > 1: continue
                d = ((F-w)**2).sum(1)
                if d.min() >= d[i]-1e-12: out.append(('t', (i,j,k), None))
    return out
def hval(cl, F):
    F = F.reshape(9,2); typ, own, extra = cl
    if typ == 'c': return ((F[own]-np.array(extra))**2).sum()
    if typ == 's':
        i,j = own; h,X = extra; fr = 1-h; p,q = F[i],F[j]; den = 2*(q[fr]-p[fr])
        w = np.zeros(2); w[h] = X; w[fr] = ((q[h]-X)**2 + q[fr]**2 - (p[h]-X)**2 - p[fr]**2)/den
        return ((w-p)**2).sum()
    i,j,k = own; p,q,r = F[i],F[j],F[k]; A = 2*np.array([q-p,r-p]); w = np.linalg.solve(A, [q@q-p@p, r@r-p@p])
    return ((w-p)**2).sum()
def covrad2(F): return max(hval(c, F) for c in classes(F))
def min_excess(delta, k, sgn, rounds=6):
    x = Cf.copy(); x[k] += sgn*delta
    for _ in range(rounds):
        cls = classes(x)
        z0 = covrad2(x)
        cons = [{'type':'ineq','fun':(lambda y, c=c: y[-1]-hval(c, y[:-1]))} for c in cls]
        cons.append({'type':'eq','fun':lambda y: y[k]-(Cf[k]+sgn*delta)})
        bnds = [(Cf[i]-delta, Cf[i]+delta) for i in range(18)] + [(None,None)]
        try:
            res = minimize(lambda y: y[-1], np.append(x, z0), method='SLSQP', constraints=cons, bounds=bnds, options={'maxiter':300,'ftol':1e-14})
            x = res.x[:-1]
        except Exception as e:
            break
    return covrad2(x) - tS, x
for delta in [0.01, 0.02, 0.04, 0.07, 0.1]:
    best = (1, None, None)
    for k in range(18):
        for sgn in (1,-1):
            e, x = min_excess(delta, k, sgn)
            if e < best[0]: best = (e, k, sgn)
    print(f'delta {delta}: min excess {best[0]:.3e} (coord {best[1]}, sign {best[2]})', flush=True)
