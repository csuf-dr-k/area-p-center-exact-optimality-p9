"""Untrusted float: plain legitimacy (owners nearest among ALL other centers, tie point in Q) of the candidate's
16 weighted classes (stress vertices 1..13, 15..17) on N(h), by sampling + local minimization."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import numpy as np
from scipy.optimize import minimize
from nbhd_probe import F0, circ, bpt
INC = [[8], [7, 8], [4, 7], [4], [0, 4], [3, 4, 7], [0, 3, 4], [3, 6, 7], [6, 8], [5, 6], [1, 3, 6], [0, 2, 3], [1, 2, 3],
       [0, 2], [5], [1, 5], [1, 2], [2]]
V0 = [(0, 0), (0, None), (0, None), (0, 1), (None, 1), None, None, None, (None, 0), (None, 0), None, None, None, (None, 1), (1, 0), (1, None), (1, None), (1, 1)]
USE = [j for j in range(18) if j not in (0, 14)]
def margins(F):
    out = []
    for j in USE:
        own = INC[j]
        if len(own) == 3: w = circ(F, tuple(own))
        elif len(own) == 2:
            fx, fy = V0[j]
            w = bpt(F, tuple(own), 0, fx) if fx is not None else bpt(F, tuple(own), 1, fy)
        else: w = np.array(V0[j], dtype=float)
        d = ((F-w)**2).sum(1); do = d[own[0]]
        out.append(('%d%s' % (j, own), min(d[i] for i in range(9) if i not in own) - do))
        fr = [c for c in (0, 1) if len(own) == 3 or (len(own) == 2 and V0[j][c] is None)]
        if fr: out.append(('%dinQ' % j, min(min(w[c], 1-w[c]) for c in fr)))
    return out
if __name__ == '__main__':
    rng = np.random.default_rng(11)
    names = [m[0] for m in margins(F0)]
    print('at candidate:', ', '.join('%s %.4f' % m for m in sorted(margins(F0), key=lambda z: z[1])[:6]))
    for h in [float(x) for x in sys.argv[1].split(',')]:
        lo = np.clip(F0-h, 0, 1); hi = np.clip(F0+h, 0, 1)
        best = {n: (1e9, None) for n in names}
        for s in range(3000):
            F = rng.uniform(lo, hi)
            for n, m in margins(F):
                if m < best[n][0]: best[n] = (m, F.copy())
        res = {}
        for k, n in enumerate(names):
            r = minimize(lambda x: margins(x.reshape(9, 2))[k][1], best[n][1].ravel(), method='L-BFGS-B', bounds=list(zip(lo.ravel(), hi.ravel())))
            res[n] = min(best[n][0], r.fun)
        bad = sorted(res.items(), key=lambda z: z[1])[:8]
        print('h=%.3f worst:' % h, ', '.join('%s %.4f' % b for b in bad), flush=True)
