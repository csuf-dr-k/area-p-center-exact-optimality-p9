"""Untrusted float exploration: sample near-field layouts, find their actual Voronoi topology,
compare the incidence-model value v_M (no box) with t*."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from voro_topo import topo, model_value
from cand import C, t
F0 = np.array([[float(p[0]), float(p[1])] for p in C]); ts = float(t)
key0 = None
def key(cls): return tuple(sorted((c[0], c[1]) for c in cls))
act0 = [c for c in topo(F0) if c[4] > -1e-9]; key0 = key(act0)
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
seen = {}
for delta in (0.01, 0.02, 0.04, 0.08):
    cnt = 0; same = 0
    for trial in range(int(sys.argv[2]) if len(sys.argv) > 2 else 60):
        u = rng.uniform(-1, 1, F0.shape)
        F = np.clip(F0 + delta * u, 0, 1)
        cls = [c for c in topo(F) if c[4] >= 0]
        k = key(cls); cnt += 1
        cov = max(c[5] for c in cls)
        if k == key0: same += 1; continue
        if k not in seen:
            v, r = model_value(F, [(c[1], c[2]) for c in cls])
            added = sorted(set(k) - set(key0)); removed = sorted(set(key0) - set(k))
            seen[k] = (v - ts, delta, cov - ts, added, removed)
    print('delta', delta, 'samples', cnt, 'optimal topology', same, 'distinct other topologies so far', len(seen))
vals = sorted(seen.values(), key=lambda z: z[0])
print('lowest v_M - t* among non-optimal topologies:')
for v in vals[:15]: print('%.3e delta %.2f cov-t %.3e +%s -%s' % v)
