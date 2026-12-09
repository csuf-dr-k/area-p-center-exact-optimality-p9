"""Export constants for loc9 (own code). Facilities are labeled by anchors a = 3*i + j, anchor (i/2, j/2).
Untrusted floating constants for discovery only."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mpmath as mp
from cand import *
from fractions import Fraction
T = Fraction('0.0531933924740393514402257')
def aidx(p): return int(round(2*float(p[0])))*3 + int(round(2*float(p[1])))
lab = [aidx(ANCH[i]) for i in range(9)]   # candidate index -> anchor label
inv = [lab.index(a) for a in range(9)]
assert sorted(lab) == list(range(9))
lam = []
import numpy as np
lamv = np.load(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lam.npy'))
E = [(j,i) for j in range(18) for i in INC[j]]
out = []
out.append(('T', [float(T)]))
out.append(('TSTAR', [float(t)]))
out.append(('ANCH', [v for a in range(9) for v in ((a//3)/2, (a%3)/2)]))
out.append(('CAND', [float(C[inv[a]][h]) for a in range(9) for h in range(2)]))
# contacts: x, y, fixed mask (bit0 x fixed, bit1 y fixed), owners (labels), padded to 3 with -1
rows = []
for j in range(18):
    fm = sum(1<<h for h in FIXED.get(j,set()))
    own = [lab[i] for i in INC[j]] + [-1]*(3-len(INC[j]))
    rows += [float(V[j][0]), float(V[j][1]), fm] + own
out.append(('CONTACT', rows))
out.append(('LAM', [float(lamv[e]) for e in range(38)]))
out.append(('EDGES', [v for (j,i) in E for v in (j, lab[i])]))
with open(sys.argv[1], 'w') as f:
    for name, v in out:
        f.write(f"{name} {len(v)}\n" + " ".join(repr(x) for x in v) + "\n")
print('labels', lab)
