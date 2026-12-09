"""Untrusted float: as nbhd_probe but each quadrilateral class pair is checked only on its own case region
(no-flip pair where the partner is outside-or-on the current circumcircle; flip pair where it is inside-or-on)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.optimize import minimize
from nbhd_probe import F0, ts, QUADS, circ, margins
QN = list(QUADS)
def icval(F, q):
    a1 = QUADS[q][0]; p = [x for x in QUADS[q][1] if x not in a1][0]
    w = circ(F, a1); return ((F[p]-w)**2).sum() - ((F[a1[0]]-w)**2).sum()
def cond_margins(F, reach=False):
    ms = margins(F, reach); out = []
    ic = {q: icval(F, q) for q in QN}
    for n, m in ms:
        case = 0.0
        for q, cs in QUADS.items():
            if n.startswith(str(cs[0])) or n.startswith(str(cs[1])): case = ic[q]
            if n.startswith(str(cs[2])) or n.startswith(str(cs[3])): case = -ic[q]
        out.append((n, m, case))
    return out
def worst(h, nsamp, reach, rng):
    lo = np.clip(F0-h,0,1); hi = np.clip(F0+h,0,1)
    names = [m[0] for m in cond_margins(F0, reach)]
    best = {n: (1e9, None) for n in names}
    for s in range(nsamp):
        F = rng.uniform(lo, hi)
        for n, m, c in cond_margins(F, reach):
            if c >= 0 and m < best[n][0]: best[n] = (m, F.copy())
    res = {}
    for k, n in enumerate(names):
        m0, Fs = best[n]
        if Fs is None: res[n] = None; continue
        def f(x, k=k):
            n_, m, c = cond_margins(x.reshape(9,2), reach)[k]
            return m + 1e4*min(c, 0.0)**2
        r = minimize(f, Fs.ravel(), method='L-BFGS-B', bounds=list(zip(lo.ravel(), hi.ravel())))
        c = cond_margins(r.x.reshape(9,2), reach)[k][2]
        res[n] = min(m0, r.fun if c >= -1e-9 else m0)
    return res
if __name__ == '__main__':
    rng = np.random.default_rng(5)
    reach = len(sys.argv) > 2 and sys.argv[2] == 'reach'
    for h in [float(x) for x in sys.argv[1].split(',')]:
        res = worst(h, 6000, reach, rng)
        never = [n for n, v in res.items() if v is None]
        bad = sorted([(n, v) for n, v in res.items() if v is not None], key=lambda z: z[1])[:8]
        print('h=%.3f reach=%d worst:' % (h, reach), ', '.join('%s %.4f' % b for b in bad), '| case never seen:', never[:6], flush=True)
