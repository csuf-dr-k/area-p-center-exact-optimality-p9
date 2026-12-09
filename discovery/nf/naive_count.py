"""Untrusted float: naive interval arithmetic (as the Lean PE.iv evaluator does) on the plain legitimacy
conditions of the 16 weighted classes over N(h); count bisections needed per condition."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import numpy as np
from nbhd_probe import F0
from fractions import Fraction
INC = [[8], [7, 8], [4, 7], [4], [0, 4], [3, 4, 7], [0, 3, 4], [3, 6, 7], [6, 8], [5, 6], [1, 3, 6], [0, 2, 3], [1, 2, 3],
       [0, 2], [5], [1, 5], [1, 2], [2]]
V0 = [(0, 0), (0, None), (0, None), (0, 1), (None, 1), None, None, None, (None, 0), (None, 0), None, None, None, (None, 1), (1, 0), (1, None), (1, None), (1, 1)]
USE = [j for j in range(18) if j not in (0, 14)]
class I:
    def __init__(s, lo, hi): s.lo, s.hi = lo, hi
    def __add__(s, o): o = lift(o); return I(s.lo+o.lo, s.hi+o.hi)
    __radd__ = __add__
    def __sub__(s, o): o = lift(o); return I(s.lo-o.hi, s.hi-o.lo)
    def __rsub__(s, o): return lift(o) - s
    def __mul__(s, o):
        o = lift(o); p = (s.lo*o.lo, s.lo*o.hi, s.hi*o.lo, s.hi*o.hi); return I(min(p), max(p))
    __rmul__ = __mul__
    def sq(s):
        if s.lo >= 0: return I(s.lo**2, s.hi**2)
        if s.hi <= 0: return I(s.hi**2, s.lo**2)
        return I(0, max(s.lo**2, s.hi**2))
def lift(o): return o if isinstance(o, I) else I(o, o)
def sq(x): return x.sq() if isinstance(x, I) else x*x
def conds_for(j):
    own = INC[j]; out = []
    if len(own) == 1:
        cx, cy = V0[j]; o = own[0]
        for l in range(9):
            if l == o: continue
            out.append(('C%d-%d' % (j, l), [o, l], lambda p, o=o, l=l, cx=cx, cy=cy:
                        sq(p[l][0]-cx)+sq(p[l][1]-cy)-sq(p[o][0]-cx)-sq(p[o][1]-cy)))
        return out
    if len(own) == 2:
        pi, qi = own; fx, fy = V0[j]
        def DN(p, pi=pi, qi=qi, fx=fx, fy=fy):
            (px, py), (qx, qy) = p[pi], p[qi]
            if fy is not None:  # y fixed
                D = 2*(qx-px); Nx = sq(qy-fy)+sq(qx)-sq(py-fy)-sq(px); Ny = fy*D
                return D, Nx, Ny, 0
            D = 2*(qy-py); Ny = sq(qx-fx)+sq(qy)-sq(px-fx)-sq(py); Nx = fx*D
            return D, Nx, Ny, 1
    else:
        pi, qi, ri = own
        def DN(p, pi=pi, qi=qi, ri=ri):
            (px, py), (qx, qy), (rx, ry) = p[pi], p[qi], p[ri]
            m11 = 2*(qx-px); m12 = 2*(qy-py); m21 = 2*(rx-px); m22 = 2*(ry-py)
            r1 = sq(qx)+sq(qy)-sq(px)-sq(py); r2 = sq(rx)+sq(ry)-sq(px)-sq(py)
            return m11*m22-m12*m21, r1*m22-r2*m12, m11*r2-m21*r1, 2
    pts0 = {i: (F0[i][0], F0[i][1]) for i in range(9)}
    s = np.sign(DN(pts0)[0])
    out.append(('D%d' % j, own, lambda p, DN=DN, s=s: s*DN(p)[0]))
    kind = DN(pts0)[3]
    comps = [0, 1] if kind == 2 else ([0] if kind == 0 else [1])
    for c in comps:
        out.append(('Q%d_%d_0' % (j, c), own, lambda p, DN=DN, s=s, c=c: s*DN(p)[1+c]))
        out.append(('Q%d_%d_1' % (j, c), own, lambda p, DN=DN, s=s, c=c: s*(DN(p)[0]-DN(p)[1+c])))
    for l in range(9):
        if l in own: continue
        def f(p, DN=DN, s=s, l=l, o=own[0]):
            D, Nx, Ny, _ = DN(p); (px, py), (lx, ly) = p[o], p[l]
            return s*(2*(Nx*(px-lx)+Ny*(py-ly)) + D*(sq(lx)+sq(ly)-sq(px)-sq(py)))
        out.append(('L%d-%d' % (j, l), own + [l], f))
    return out
def lower(fun, cs, lo, hi):
    p = {}
    for k, i in enumerate(cs): p[i] = (I(lo[2*k], hi[2*k]), I(lo[2*k+1], hi[2*k+1]))
    v = fun(p); return v.lo
def count(fun, cs, lo, hi, d=0):
    if lower(fun, cs, lo, hi) > 0: return 1
    if d > 14: return 10**6
    k = int(np.argmax(hi-lo)); m = (lo[k]+hi[k])/2
    h1 = hi.copy(); h1[k] = m; l2 = lo.copy(); l2[k] = m
    return count(fun, cs, lo, h1, d+1) + count(fun, cs, l2, hi, d+1)
if __name__ == '__main__':
    h = float(Fraction(sys.argv[1]))
    tot = 0; res = []
    for j in USE:
        for name, cs, fun in conds_for(j):
            lo = np.array([F0[i][c]-h for i in cs for c in (0, 1)]); hi = np.array([F0[i][c]+h for i in cs for c in (0, 1)])
            n = count(fun, cs, lo, hi); tot += n; res.append((n, name))
            if n > 1: print(name, n, 'center value', fun({i: (F0[i][0], F0[i][1]) for i in range(9)}), flush=True)
    res.sort(reverse=True)
    print('h=%s conditions %d boxes %d; largest %s' % (sys.argv[1], len(res), tot, res[:12]))
