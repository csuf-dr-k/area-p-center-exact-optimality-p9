import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from analyze_run import IMG
crit = np.load(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'crit.npy'))
# candidate labeled order: cand index i -> label lab[i]
lab = [5, 7, 8, 4, 2, 6, 3, 1, 0]
rng = np.random.default_rng(5)
out = open(sys.argv[1], 'w')
for trial in range(4):
    z = crit.T @ rng.normal(size=3); dF = z[:18].reshape(9,2)
    d = np.zeros(18)
    for i in range(9): d[2*lab[i]:2*lab[i]+2] = dF[i]
    d /= np.abs(d).max()
    F = IMG[0] + 0.015*d
    for w in [0.0005, 0.002]:
        out.write(' '.join('%.17g'%x for x in np.concatenate([F-w, F+w])) + '\n')
