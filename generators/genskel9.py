"""Untrusted generator (2026-12-05): exact certificate of the p = 9 ROOT-TO-FRONTIER skeleton.

Own code adapted from Research/AttainmentP8/generators/genskel.py.  Replays the pre-order frontier trace of the
C++ engine (`discovery/loc9t run ... d4 front=FILE`): every pre-node is closed with gen9's exact node test where
the C++ engine closed it, split at the C++ split value otherwise, and every frontier leaf j that is reached
becomes the region instruction ('R', 2 + r) of P9.accR (r = rank of j among the reached leaves).  The REGIONS
are the exact boxes reached at the frontier leaves, not the C++ boxes (the C++ engine's float boxes can differ
from the exact ones by rounding); the subtree certificates must therefore be generated for these exact boxes
(roots.jsonl written here carries them in the field 'exact', which gen9.py prefers).

The root box is computed exactly so that it passes P9.rootOK (mirrored here, checked with Fractions):
facility k != 4: [max(0, a_k - RT), min(1, a_k + RT)] per coordinate (floor/ceil at scale SC);
facility 4: [1/2, 1/2 + RT]^2.

usage: python3 -I genskel9.py FRONT_FILE OUTDIR
writes OUTDIR/skel.pkl (root, regions, front_ids, ins, st) and OUTDIR/roots.jsonl (exact frontier boxes)
"""
import sys, os, json, pickle, math
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen9 as G

RT = Fr(230636927820, 10 ** 12)
SCF = Fr(G.SC)


def anchorQ(k): return (Fr(k // 3, 2), Fr(k % 3, 2))


def fl(q): return math.floor(q)
def ce(q): return math.ceil(q)


def exact_root():
    B = []
    for k in range(9):
        if k == 4:
            hi = ce(SCF * (Fr(1, 2) + RT)); B.append((G.SC // 2, hi, G.SC // 2, hi))
        else:
            ax, ay = anchorQ(k)
            B.append((fl(SCF * max(Fr(0), ax - RT)), ce(SCF * min(Fr(1), ax + RT)),
                      fl(SCF * max(Fr(0), ay - RT)), ce(SCF * min(Fr(1), ay + RT))))
    return B


def rootOK(B):
    """mirror of P9.rootOK"""
    for k in range(9):
        b = B[k]
        if k == 4:
            if not (b[0] <= 536870912 and SCF * (Fr(1, 2) + RT) <= b[1] and b[2] <= 536870912 and SCF * (Fr(1, 2) + RT) <= b[3]):
                return False
        else:
            ax, ay = anchorQ(k)
            if not (b[0] <= SCF * max(Fr(0), ax - RT) and SCF * min(Fr(1), ax + RT) <= b[1]
                    and b[2] <= SCF * max(Fr(0), ay - RT) and SCF * min(Fr(1), ay + RT) <= b[3]):
                return False
    return True


def parse(tr):
    out = []
    for t in tr:
        if t[0] == 'S':
            q, v = t[1:].split(':'); out.append(('S', int(q), float(v)))
        elif t[0] == 'F': out.append(('F',))
        else: out.append((t,))
    return out


class Skel:
    def __init__(self, tr):
        self.tr = tr; self.ins = []; self.st = {}; self.regions = []; self.fids = []; self.nf = 0

    def bump(self, k, n=1): self.st[k] = self.st.get(k, 0) + n

    def solve(self, B, pos):
        tok = self.tr[pos]
        if tok[0] == 'F':
            j = self.nf; self.nf += 1
            self.regions.append(tuple(tuple(b) for b in B)); self.fids.append(j)
            self.ins.append(('R', 2 + len(self.regions) - 1)); self.bump('R')
            return pos + 1
        want = tok[0] != 'S'
        pre, ok, B = G.close_node(B, want_leaf=want)
        self.ins.extend(pre)
        for I in pre: self.bump(I[0])
        if ok:
            return self.skip_front(pos)
        if tok[0] == 'S':
            f, a, m, b1, b2 = G.split_box(B, tok[1], int(round(tok[2] * G.SC)))
            self.ins.append(('S', f, a, m)); self.bump('S')
            p = self.solve(b1, pos + 1)
            return self.solve(b2, p)
        # C++ closed this pre-node but the exact test did not: unguided exact subtree
        self.bump('fallback')
        g = G.Gen([]); g.solve(B, None); self.ins.extend(g.ins)
        for I in g.ins: self.bump(I[0])
        return pos + 1

    def skip_front(self, pos):
        """node closed exactly: skip its trace subtree, counting the frontier leaves it contained (unused)"""
        def sk(p):
            t = self.tr[p]
            if t[0] == 'S': return sk(sk(p + 1))
            if t[0] == 'F': self.nf += 1; self.bump('front_unused')
            return p + 1
        return sk(pos)


if __name__ == '__main__':
    frontf, outdir = sys.argv[1:3]
    os.makedirs(outdir, exist_ok=True)
    lines = open(frontf).read().split('\n')
    rv = [float(x) for x in lines[0].split()[1:]]
    croot = G.int_box(rv[:18], rv[18:])
    root = exact_root()
    assert rootOK(root), 'exact root fails rootOK'
    tr = parse(lines[1].split()[1:])
    cfront = []
    for l in lines[2:]:
        if l.startswith('BOX'):
            v = [float(x) for x in l.split()[1:]]; cfront.append(G.int_box(v[:18], v[18:]))
    sys.setrecursionlimit(100000)
    s = Skel(tr)
    end = s.solve(root, 0)
    assert end == len(tr), ('trace not consumed', end, len(tr))
    assert s.nf == len(cfront), ('frontier count', s.nf, len(cfront))
    inC = [G.boxSub(list(s.regions[r]), cfront[j]) for r, j in enumerate(s.fids)]
    print('C++ root', croot)
    print('exact root', root, 'rootOK', rootOK(root))
    print('trace consumed', end, 'of', len(tr))
    print('stats', s.st)
    print('regions', len(s.regions), 'of', len(cfront), 'frontier boxes; inside int_box(C++ box):', sum(inC))
    pickle.dump({'root': root, 'regions': s.regions, 'front_ids': s.fids, 'cfront': cfront, 'inC': inC,
                 'ins': s.ins, 'st': s.st}, open(os.path.join(outdir, 'skel.pkl'), 'wb'))
    with open(os.path.join(outdir, 'roots.jsonl'), 'w') as o:
        for r, j in enumerate(s.fids):
            o.write(json.dumps({'i': j, 'r': r, 'exact': [list(b) for b in s.regions[r]]}) + '\n')
