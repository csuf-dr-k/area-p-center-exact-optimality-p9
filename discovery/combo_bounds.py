"""Untrusted float: convex incidence relaxation value over the product box N(h) for each of the 16
flip combinations (12 boundary/corner classes + per quadrilateral the current or the flipped pair)."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from voro_topo import model_value
from nbhd_probe import F0, ts, QUADS, BND, COR
QN = list(QUADS)
base = [(own, {fc: val}) for own, fc, val in BND] + [(own, {0: cx, 1: cy}) for own, cx, cy in COR]
def combo_classes(mask):
    cl = list(base)
    for k, q in enumerate(QN):
        cs = QUADS[q]
        pair = cs[2:] if (mask >> k) & 1 else cs[:2]
        cl += [(o, {}) for o in pair]
    return cl
if __name__ == '__main__':
    for h in [float(x) for x in sys.argv[1].split(',')]:
        lo = np.clip(F0 - h, 0, 1).ravel(); hi = np.clip(F0 + h, 0, 1).ravel()
        box = list(zip(lo, hi))
        out = []
        for mask in range(16):
            best = 1e9
            for start in range(4):
                Fs = F0 if start == 0 else np.clip(F0 + np.random.default_rng(start).uniform(-h, h, F0.shape), 0, 1)
                v, r = model_value(Fs, combo_classes(mask), box=box, iters=800)
                if r.success or True: best = min(best, v)
            out.append((mask, best - ts))
        print('h=%.3f' % h, ' '.join('%s:%.2e' % (''.join(q for k, q in enumerate(QN) if (m >> k) & 1) or '0', v) for m, v in out), flush=True)
