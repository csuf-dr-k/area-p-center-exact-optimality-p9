import sys, os, json; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
cons = {}
txt = open('data/loc9_consts.txt').read().split('\n')
for i in range(0, len(txt)-1, 2):
    name, n = txt[i].split(); cons[name] = [float(x) for x in txt[i+1].split()]
CAND = np.array(cons['CAND']); ANCH = np.array(cons['ANCH']).reshape(9,2)
def gapply(g, p):
    x, y = p
    if g & 1: x, y = y, x
    if g & 2: x = 1-x
    if g & 4: y = 1-y
    return np.array([x, y])
IMG = []
for g in range(8):
    im = np.zeros(18)
    for a in range(9):
        q = gapply(g, ANCH[a]); b = int(round(2*q[0]))*3 + int(round(2*q[1]))
        im[2*b:2*b+2] = gapply(g, CAND[2*a:2*a+2])
    IMG.append(im)
def dmin(lo, hi):
    return min(np.maximum(0, np.maximum(lo-im, im-hi)).max() for im in IMG)
if __name__ == '__main__':
    rs = [json.loads(l) for l in open(sys.argv[1])]
    bins = {}
    for r in rs:
        b = min(int(dmin(np.array(r['lo']), np.array(r['hi']))/0.01), 30)
        bins.setdefault(b, [0,0,0]); bins[b][0] += 1; bins[b][1] += r['nodes']; bins[b][2] += r['capped']
    for b in sorted(bins): print(f'min-sup-dist [{b*0.01:.2f},{(b+1)*0.01:.2f}): subtrees {bins[b][0]}, nodes {bins[b][1]}, capped {bins[b][2]}')
