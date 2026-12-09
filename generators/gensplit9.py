"""Parallel exact generation of one heavy far-field subtree (2026-12-05, own code; untrusted).

Runs gen9's exact replay of subtree SID down to the guided nodes whose trace subtree has at most D tokens, records
the exact box and trace position of every such node as a piece, solves the pieces in parallel (gen9.Gen from the recorded box and position) and
splices the instruction streams back in pre-order (the checker P9X.runC is a stack machine over a pre-order
stream, so a subtree's instructions can be generated independently from its entry box).  The result is written
in gen9's per-subtree format; emit9full.py re-checks every instruction exactly (lib9.Parser) before emission.

usage: python3 -I gensplit9.py trace.txt roots.jsonl SID D nproc OUTDIR
"""
import sys, os, json, time, pickle
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen9 as G


def load(trfile, rootsfile, sid):
    tr = None
    for ln in open(trfile):
        a, rest = (ln.rstrip('\n') + ' ').split(' ', 1)
        if int(a) == sid: tr = rest.strip(); break
    root = None
    for l in open(rootsfile):
        r = json.loads(l)
        if r['i'] == sid: root = [tuple(b) for b in r['exact']]
    return G.parse_trace(tr), root


class Top(G.Gen):
    """gen9.Gen that stops at guided nodes whose trace subtree has at most D tokens and records them as pieces"""
    def __init__(self, tr, D):
        super().__init__(tr); self.D = D; self.pieces = []

    def solve(self, B, pos, depth=0):
        if pos is not None and depth > 0 and G.skip(self.tr, pos) - pos <= self.D:
            self.pieces.append((list(B), pos)); self.ins.append(('PIECE', len(self.pieces) - 1))
            return G.skip(self.tr, pos)
        return super().solve(B, pos, depth)


TR = None


def init(tr):
    global TR
    TR = tr
    sys.setrecursionlimit(100000)


def run_piece(args):
    k, B, pos = args
    g = G.Gen(TR); t0 = time.time()
    end = g.solve(B, pos)
    g.st['sec'] = round(time.time() - t0, 1); g.st['end'] = end
    return k, g.ins, g.st


if __name__ == '__main__':
    trfile, rootsfile, sid, D, npr, outdir = sys.argv[1:7]
    sid, D, npr = int(sid), int(D), int(npr)
    sys.setrecursionlimit(100000)
    tr, root = load(trfile, rootsfile, sid)
    t0 = time.time()
    top = Top(tr, D)
    end = top.solve(root, 0)
    assert end == len(tr), ('top trace not consumed', end, len(tr))
    print('top: %d instructions, %d pieces, %.1fs' % (len(top.ins), len(top.pieces), time.time() - t0), flush=True)
    res = {}
    with Pool(npr, initializer=init, initargs=(tr,)) as pool:
        for k, ins, st in pool.imap_unordered(run_piece, [(k, B, pos) for k, (B, pos) in enumerate(top.pieces)]):
            res[k] = (ins, st)
            print('piece', k, st, flush=True)
    # splice and check positions
    ins = []; tot = dict(top.st)
    for I in top.ins:
        if I[0] == 'PIECE':
            k = I[1]; pins, st = res[k]
            assert st['end'] == G.skip(tr, top.pieces[k][1]), ('piece %d end mismatch' % k)
            ins.extend(pins)
            for kk, v in st.items():
                if kk in ('end', 'sec'): continue
                if isinstance(v, (int, float)) and not isinstance(v, bool): tot[kk] = tot.get(kk, 0) + v
        else:
            ins.append(I)
    tot['complete'] = True; tot['sec'] = round(time.time() - t0, 1); tot['pieces'] = len(top.pieces)
    pickle.dump({sid: (root, ins, tot)}, open(os.path.join(outdir, '%d.pkl' % sid), 'wb'))
    print('sub', sid, tot, flush=True)
