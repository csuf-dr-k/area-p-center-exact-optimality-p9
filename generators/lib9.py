"""Helpers of the P9 certificate emitters (2026-12-05; own code adapted from
Research/AttainmentP8/generators/certlib.py): exact re-check of a gen9 instruction stream (Parser), packing in
the P9X encoding (4-bit facility fields, 80-bit contacts; compact tags 9/10 of P9X.decK), and an exact mirror of
P9X.runC with the acceptance hook P9.accR (0: near-field box, 1: symmetry exclusion, j + 2: region j).
Untrusted; the Lean kernel re-checks everything."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen9 import *


def accR_check(j, B, regs):
    if j == 0: return accNB(B)
    if j == 1: return accSym(B)
    return j - 2 < len(regs) and boxSub(B, regs[j - 2])


class Parser:
    """exact re-check of a gen9 instruction stream (acceptance 'R' 0/1 only); builds the split tree"""
    def __init__(self, stream): self.s = stream; self.pos = 0; self.cnt = {}

    def chk(self, c, msg):
        if not c: raise Exception('exact check failed: %s at %d' % (msg, self.pos))

    def parse(self, B):
        start = self.pos; pre = []; B = list(B)
        while True:
            I = self.s[self.pos]; self.pos += 1; self.cnt[I[0]] = self.cnt.get(I[0], 0) + 1
            t = I[0]
            if t == 'C':
                _, i, px, py, nb = I
                self.chk(inQN(px, py) and othersFar(B, i, px, py) and conValid(B[i], px, py, nb), 'C'); pre.append(I); B[i] = tuple(nb)
            elif t == 'A':
                _, k, nb = I
                self.chk(conValid(B[k], ANCN[k][0], ANCN[k][1], nb), 'A'); pre.append(I); B[k] = tuple(nb)
            elif t == 'W': self.chk(inQN(I[1], I[2]) and allFar(B, I[1], I[2]), 'W'); return {'pre': pre, 'end': I, 'w': self.pos - start}
            elif t == 'E': self.chk(emptyN(B[I[1]]), 'E'); return {'pre': pre, 'end': I, 'w': self.pos - start}
            elif t == 'N': self.chk(ancFar(I[1], B[I[1]]), 'N'); return {'pre': pre, 'end': I, 'w': self.pos - start}
            elif t == 'L': self.chk(leafOK(B, I[1]), 'L'); return {'pre': pre, 'end': I, 'w': len(pre) + 1 + 6 * len(I[1])}
            elif t == 'R':
                self.chk(I[1] in (0, 1) and accR_check(I[1], B, []), 'R acceptance')
                return {'pre': pre, 'end': I, 'w': len(pre) + 1}
            else:
                _, i, ax, m = I; b = B[i]
                lo_ = (b[0], b[1], b[2], m) if ax else (b[0], m, b[2], b[3]); up = (b[0], b[1], m, b[3]) if ax else (m, b[1], b[2], b[3])
                B1 = list(B); B1[i] = lo_; B2 = list(B); B2[i] = up
                l = self.parse(B1); r = self.parse(B2)
                return {'pre': pre, 'end': I, 'l': l, 'r': r, 'lbox': tuple(B1), 'rbox': tuple(B2), 'w': len(pre) + 1 + l['w'] + r['w']}


def flat(node, out):
    out.extend(node['pre']); out.append(node['end'])
    if node['end'][0] == 'S': flat(node['l'], out); flat(node['r'], out)


# ---------------------------------------------------------------- packing (P9X.decode3) and compact tags (P9X.decK)
def packC(ct):
    kind, fa, fb, fc, side, own, mu = ct
    assert 0 < mu < (1 << 60) and max(fa, fb, fc, own) < 9 and kind < 4 and side < 4
    return kind | (fa << 2) | (fb << 6) | (fc << 10) | (side << 14) | (own << 16) | (mu << 20)


def pack_old(I):
    t = I[0]
    for v in I[1:]:
        if isinstance(v, int): assert 0 <= v < (1 << 32), I
    if t == 'W': return 0 | (I[1] << 4) | (I[2] << 36)
    if t == 'E': return 1 | (I[1] << 4)
    if t == 'C': _, i, px, py, nb = I; return 2 | (i << 4) | (px << 8) | (py << 40) | (nb[0] << 72) | (nb[1] << 104) | (nb[2] << 136) | (nb[3] << 168)
    if t == 'S': return (4 if I[2] else 3) | (I[1] << 4) | (I[3] << 8)
    if t == 'R': return 5 | (I[1] << 4)
    if t == 'N': return 6 | (I[1] << 4)
    if t == 'A': _, k, nb = I; return 8 | (k << 4) | (nb[0] << 8) | (nb[1] << 40) | (nb[2] << 72) | (nb[3] << 104)
    if t == 'L':
        cs = I[1]; assert len(cs) < 256; v = 7 | (len(cs) << 4)
        for k, ct in enumerate(cs): v |= packC(ct) << (12 + 80 * k)
        return v
    raise Exception(t)


def setSide(b, s, v):
    b = list(b); b[s] = v; return tuple(b)


def compact(ins, B0, stats):
    """convert an instruction list (executed from box B0) to packed numbers with the compact tags"""
    out = []; stk = [list(B0)]
    for I in ins:
        B = stk.pop(); t = I[0]
        if t == 'C':
            _, i, px, py, nb = I; b = tuple(B[i]); nb = tuple(nb)
            diff = [s for s in range(4) if nb[s] != b[s]]
            if len(diff) == 1:
                s = diff[0]; out.append(9 | (i << 4) | (s << 8) | (px << 10) | (py << 42) | (nb[s] << 74)); stats['C1'] = stats.get('C1', 0) + 1
            else:
                out.append(pack_old(I)); stats['Cfull'] = stats.get('Cfull', 0) + 1
            B = list(B); B[i] = nb; stk.append(B)
        elif t == 'A':
            _, k, nb = I; b = tuple(B[k]); nb = tuple(nb)
            seq = []; cur = b; ok = True
            for s in range(4):
                if nb[s] != b[s]:
                    nxt = setSide(cur, s, nb[s])
                    if not conValid(cur, ANCN[k][0], ANCN[k][1], nxt): ok = False; break
                    seq.append(10 | (k << 4) | (s << 8) | (nb[s] << 10)); cur = nxt
            if ok and cur == nb:
                out.extend(seq); stats['A1'] = stats.get('A1', 0) + len(seq)
            else:
                out.append(pack_old(I)); stats['Afull'] = stats.get('Afull', 0) + 1
            B = list(B); B[k] = nb; stk.append(B)
        elif t == 'S':
            out.append(pack_old(I)); _, i, ax, m = I; b = B[i]
            lo_ = (b[0], b[1], b[2], m) if ax else (b[0], m, b[2], b[3]); up = (b[0], b[1], m, b[3]) if ax else (m, b[1], b[2], b[3])
            B1 = list(B); B1[i] = lo_; B2 = list(B); B2[i] = up
            stk.append(B2); stk.append(B1)
        else:
            out.append(pack_old(I))
    assert not stk
    return out


# ---------------------------------------------------------------- exact mirror of P9X.runC (decK + stepOK + next)
def fld(n, off): return (n >> off) & 0xFFFFFFFF
def fld4(n, off): return (n >> off) & 15
M80 = (1 << 80) - 1
def decL(n, k):
    out = []
    for _ in range(k):
        c = n & M80
        out.append((c & 3, fld4(c, 2) % 9, fld4(c, 6) % 9, fld4(c, 10) % 9, (c >> 14) & 3, fld4(c, 16) % 9, c >> 20)); n >>= 80
    return out
def decK(B, n):
    t = n & 15
    if t == 9:
        i = fld4(n, 4) % 9; return ('C', i, fld(n, 10), fld(n, 42), setSide(B[i], (n >> 8) & 3, fld(n, 74)))
    if t == 10:
        k = fld4(n, 4) % 9; return ('A', k, setSide(B[k], (n >> 8) & 3, fld(n, 10)))
    if t == 0: return ('W', fld(n, 4), fld(n, 36))
    if t == 1: return ('E', fld4(n, 4) % 9)
    if t == 2: return ('C', fld4(n, 4) % 9, fld(n, 8), fld(n, 40), (fld(n, 72), fld(n, 104), fld(n, 136), fld(n, 168)))
    if t == 3: return ('S', fld4(n, 4) % 9, False, fld(n, 8))
    if t == 4: return ('S', fld4(n, 4) % 9, True, fld(n, 8))
    if t == 5: return ('R', fld(n, 4))
    if t == 6: return ('N', fld4(n, 4) % 9)
    if t == 8: return ('A', fld4(n, 4) % 9, (fld(n, 8), fld(n, 40), fld(n, 72), fld(n, 104)))
    return ('L', decL(n >> 12, (n >> 4) & 255))
def runC_check(packed, regs, B0):
    stk = [list(B0)]
    for n in packed:
        assert stk, 'stack empty'
        B = stk.pop(); I = decK(B, n); t = I[0]
        if t == 'W': assert inQN(I[1], I[2]) and allFar(B, I[1], I[2]), 'W'
        elif t == 'E': assert emptyN(B[I[1]]), 'E'
        elif t == 'N': assert ancFar(I[1], B[I[1]]), 'N'
        elif t == 'L': assert leafOK(B, I[1]), 'L'
        elif t == 'R': assert accR_check(I[1], B, regs), 'R'
        elif t == 'C':
            _, i, px, py, nb = I
            assert inQN(px, py) and othersFar(B, i, px, py) and conValid(B[i], px, py, nb), 'C'
            B = list(B); B[i] = tuple(nb); stk.append(B)
        elif t == 'A':
            _, k, nb = I
            assert conValid(B[k], ANCN[k][0], ANCN[k][1], nb), 'A'
            B = list(B); B[k] = tuple(nb); stk.append(B)
        else:
            _, i, ax, m = I; b = B[i]
            lo_ = (b[0], b[1], b[2], m) if ax else (b[0], m, b[2], b[3]); up = (b[0], b[1], m, b[3]) if ax else (m, b[1], b[2], b[3])
            B1 = list(B); B1[i] = lo_; B2 = list(B); B2[i] = up
            stk.append(B2); stk.append(B1)
    assert not stk, 'stack not empty'


def rbox(B): return '⟨' + ', '.join('⟨%d, %d, %d, %d⟩' % tuple(b) for b in B) + '⟩'
def hx(v): return '0x%x' % v
