"""Untrusted float: as nbhd_probe2 (case-conditional) but with OR-legitimacy usable under the covering hypothesis
s^2 <= T: a nonpartner i is harmless at the tie point w if d(w,F_i) >= d(w,owner) OR d(w,F_i) > T.
Per class margin = min over nonpartners of max(d_i - d_own, d_i - T).  inQ and convex-position margins unchanged."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.optimize import minimize
from nbhd_probe import F0, ts, QUADS, BND, COR, circ, bpt
from nbhd_probe2 import icval
QN = list(QUADS)
T = ts + 1e-20
def margins_or(F):
    out = []
    def m_or(d, own, excl):
        return min(max(d[i] - d[own[0]], d[i] - T) for i in range(9) if i not in excl)
    for own, fc, val in BND:
        w = bpt(F, own, fc, val); d = ((F-w)**2).sum(1)
        out.append((str(own), m_or(d, own, own))); out.append((str(own)+'inQ', min(w[1-fc], 1-w[1-fc])))
    for own, cx, cy in COR:
        w = np.array([cx, cy]); d = ((F-w)**2).sum(1)
        out.append((str(own), m_or(d, own, own)))
    for q, cs in QUADS.items():
        four = set(cs[0]) | set(cs[1])
        for o in cs:
            w = circ(F, o); d = ((F-w)**2).sum(1)
            out.append((str(o), m_or(d, o, four))); out.append((str(o)+'inQ', min(w[0], 1-w[0], w[1], 1-w[1])))
        a1, a2, b1, b2 = cs
        e = sorted(set(a1) & set(a2)); p = [x for x in a1 if x not in e][0]; r = [x for x in a2 if x not in e][0]
        def orient(u, v, w_): return (F[v][0]-F[u][0])*(F[w_][1]-F[u][1])-(F[v][1]-F[u][1])*(F[w_][0]-F[u][0])
        out.append((q+'cvx1', -orient(e[0], e[1], p)*orient(e[0], e[1], r)))
        out.append((q+'cvx2', -orient(p, r, e[0])*orient(p, r, e[1])))
    return out
def cond(F):
    ms = margins_or(F); ic = {q: icval(F, q) for q in QN}; out = []
    for n, m in ms:
        case = 0.0
        for q, cs in QUADS.items():
            if n.startswith(str(cs[0])) or n.startswith(str(cs[1])): case = ic[q]
            if n.startswith(str(cs[2])) or n.startswith(str(cs[3])): case = -ic[q]
        out.append((n, m, case))
    return out
def worst(lo, hi, nsamp, rng):
    names = [m[0] for m in cond(F0)]
    best = {n: (1e9, None) for n in names}
    for s in range(nsamp):
        F = rng.uniform(lo, hi)
        for n, m, c in cond(F):
            if c >= 0 and m < best[n][0]: best[n] = (m, F.copy())
    res = {}
    for k, n in enumerate(names):
        m0, Fs = best[n]
        if Fs is None: res[n] = None; continue
        def f(x, k=k):
            n_, m, c = cond(x.reshape(9, 2))[k]
            return m + 1e4*min(c, 0.0)**2
        r = minimize(f, Fs.ravel(), method='L-BFGS-B', bounds=list(zip(lo.ravel(), hi.ravel())))
        c = cond(r.x.reshape(9, 2))[k][2]
        res[n] = min(m0, r.fun if c >= -1e-9 else m0)
    return res
if __name__ == '__main__':
    rng = np.random.default_rng(7)
    for h in [float(x) for x in sys.argv[1].split(',')]:
        lo = np.clip(F0-h, 0, 1); hi = np.clip(F0+h, 0, 1)
        res = worst(lo, hi, int(sys.argv[2]) if len(sys.argv) > 2 else 4000, rng)
        bad = sorted([(n, v) for n, v in res.items() if v is not None], key=lambda z: z[1])[:10]
        print('h=%.3f worst:' % h, ', '.join('%s %.4f' % b for b in bad), flush=True)
