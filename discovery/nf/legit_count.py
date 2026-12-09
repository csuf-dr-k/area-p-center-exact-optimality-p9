"""Untrusted float prototype: count sub-boxes a mean-value interval checker needs to verify every near-field
legitimacy condition on the product box N(h) (per condition, only its <= 8 local coordinates are subdivided).
Conditions: triple orientation signs, convex position of each quadrilateral, tie points in Q, OR-legitimacy
of every nonowner (d_l >= d_own or d_l > T) for all 28 classes (20 candidate + 8 flipped triples), corners."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import numpy as np
from nbhd_probe import F0, ts, QUADS, BND, COR
T = ts + 1e-12
class IG:
    __slots__ = ('lo', 'hi', 'glo', 'ghi')
    def __init__(s, lo, hi, glo, ghi): s.lo, s.hi, s.glo, s.ghi = lo, hi, glo, ghi
def ivmul(a, b, c, d):
    p = (a*c, a*d, b*c, b*d); return min(p), max(p)
def cst(v, n): return IG(v, v, np.zeros(n), np.zeros(n))
def add(x, y): return IG(x.lo+y.lo, x.hi+y.hi, x.glo+y.glo, x.ghi+y.ghi)
def sub(x, y): return IG(x.lo-y.hi, x.hi-y.lo, x.glo-y.ghi, x.ghi-y.glo)
def mul(x, y):
    lo, hi = ivmul(x.lo, x.hi, y.lo, y.hi)
    # d(xy) = x dy + y dx
    p1 = np.array([x.lo*y.glo, x.lo*y.ghi, x.hi*y.glo, x.hi*y.ghi]); p2 = np.array([y.lo*x.glo, y.lo*x.ghi, y.hi*x.glo, y.hi*x.ghi])
    return IG(lo, hi, p1.min(0)+p2.min(0), p1.max(0)+p2.max(0))
def scl(s, x):
    if s >= 0: return IG(s*x.lo, s*x.hi, s*x.glo, s*x.ghi)
    return IG(s*x.hi, s*x.lo, s*x.ghi, s*x.glo)
def var(i, lo, hi, n):
    g = np.zeros(n); g[i] = 1; return IG(lo, hi, g, g.copy())
# polynomial builders generic over number type via ops dict
class Ops:
    def __init__(s, kind, n=0): s.kind = kind; s.n = n
    def c(s, v): return v if s.kind == 'f' else cst(v, s.n)
    def add(s, x, y): return x+y if s.kind == 'f' else add(x, y)
    def sub(s, x, y): return x-y if s.kind == 'f' else sub(x, y)
    def mul(s, x, y): return x*y if s.kind == 'f' else mul(x, y)
    def scl(s, a, x): return a*x if s.kind == 'f' else scl(a, x)
def circ_polys(o, P, Q, R):
    (px, py), (qx, qy), (rx, ry) = P, Q, R
    m11 = o.scl(2, o.sub(qx, px)); m12 = o.scl(2, o.sub(qy, py)); m21 = o.scl(2, o.sub(rx, px)); m22 = o.scl(2, o.sub(ry, py))
    sqp = o.add(o.mul(px, px), o.mul(py, py))
    r1 = o.sub(o.add(o.mul(qx, qx), o.mul(qy, qy)), sqp); r2 = o.sub(o.add(o.mul(rx, rx), o.mul(ry, ry)), sqp)
    D = o.sub(o.mul(m11, m22), o.mul(m12, m21)); Nx = o.sub(o.mul(r1, m22), o.mul(r2, m12)); Ny = o.sub(o.mul(m11, r2), o.mul(m21, r1))
    return D, Nx, Ny
def edge_polys(o, P, Q, fc, val):
    (px, py), (qx, qy) = P, Q; V = o.c(val)
    if fc == 1:   # y = val fixed, x free
        D = o.scl(2, o.sub(qx, px))
        Nx = o.sub(o.add(o.mul(o.sub(qy, V), o.sub(qy, V)), o.mul(qx, qx)), o.add(o.mul(o.sub(py, V), o.sub(py, V)), o.mul(px, px)))
        Ny = o.mul(V, D)
    else:
        D = o.scl(2, o.sub(qy, py))
        Ny = o.sub(o.add(o.mul(o.sub(qx, V), o.sub(qx, V)), o.mul(qy, qy)), o.add(o.mul(o.sub(px, V), o.sub(px, V)), o.mul(py, py)))
        Nx = o.mul(V, D)
    return D, Nx, Ny
def phi(o, D, Nx, Ny, P, L):
    (px, py), (lx, ly) = P, L
    t1 = o.scl(2, o.add(o.mul(Nx, o.sub(px, lx)), o.mul(Ny, o.sub(py, ly))))
    return o.add(t1, o.mul(D, o.sub(o.add(o.mul(lx, lx), o.mul(ly, ly)), o.add(o.mul(px, px), o.mul(py, py)))))
def reach(o, D, Nx, Ny, L):
    (lx, ly) = L
    ex = o.sub(Nx, o.mul(D, lx)); ey = o.sub(Ny, o.mul(D, ly))
    return o.sub(o.add(o.mul(ex, ex), o.mul(ey, ey)), o.scl(T, o.mul(D, D)))
def orient(o, A, B, C):
    return o.sub(o.mul(o.sub(B[0], A[0]), o.sub(C[1], A[1])), o.mul(o.sub(B[1], A[1]), o.sub(C[0], A[0])))
# a condition: (name, centers involved, function(o, pts) -> list of alternative polys; satisfied if any alt > 0 (times sign))
conds = []
def sgn_at0(f, cs):
    pts = {i: (F0[i][0], F0[i][1]) for i in cs}
    return np.sign(f(Ops('f'), pts))
for q, cs in QUADS.items():
    a1, a2, b1, b2 = cs; four = sorted(set(a1) | set(a2))
    for tri in cs:
        def Df(o, p, tri=tri): return circ_polys(o, p[tri[0]], p[tri[1]], p[tri[2]])[0]
        s = sgn_at0(Df, tri)
        conds.append(('D%s' % (tri,), list(tri), lambda o, p, Df=Df, s=s: [o.scl(s, Df(o, p))]))
        for comp in (1, 2):
            def inq0(o, p, tri=tri, comp=comp, s=s):
                D, Nx, Ny = circ_polys(o, p[tri[0]], p[tri[1]], p[tri[2]]); N_ = Nx if comp == 1 else Ny
                return [o.scl(s, N_)]
            def inq1(o, p, tri=tri, comp=comp, s=s):
                D, Nx, Ny = circ_polys(o, p[tri[0]], p[tri[1]], p[tri[2]]); N_ = Nx if comp == 1 else Ny
                return [o.scl(s, o.sub(D, N_))]
            conds.append(('inQ%s%d0' % (tri, comp), list(tri), inq0)); conds.append(('inQ%s%d1' % (tri, comp), list(tri), inq1))
        for l in range(9):
            if l in four: continue
            def f(o, p, tri=tri, l=l, s=s):
                D, Nx, Ny = circ_polys(o, p[tri[0]], p[tri[1]], p[tri[2]])
                return [o.scl(s, phi(o, D, Nx, Ny, p[tri[0]], p[l])), reach(o, D, Nx, Ny, p[l])]
            conds.append(('L%s-%d' % (tri, l), list(tri) + [l], f))
    e = sorted(set(a1) & set(a2)); pp = [x for x in a1 if x not in e][0]; rr = [x for x in a2 if x not in e][0]
    for (A, B, Cc) in [(e[0], e[1], pp), (e[0], e[1], rr), (pp, rr, e[0]), (pp, rr, e[1])]:
        def fo(o, p, A=A, B=B, Cc=Cc): return orient(o, p[A], p[B], p[Cc])
        s = sgn_at0(fo, [A, B, Cc])
        conds.append(('O%s' % ((A, B, Cc),), [A, B, Cc], lambda o, p, fo=fo, s=s: [o.scl(s, fo(o, p))]))
for own, fc, val in BND:
    def Df(o, p, own=own, fc=fc, val=val): return edge_polys(o, p[own[0]], p[own[1]], fc, val)[0]
    s = sgn_at0(Df, own)
    conds.append(('D%s' % (own,), list(own), lambda o, p, Df=Df, s=s: [o.scl(s, Df(o, p))]))
    def inq0(o, p, own=own, fc=fc, val=val, s=s):
        D, Nx, Ny = edge_polys(o, p[own[0]], p[own[1]], fc, val); N_ = Nx if fc == 1 else Ny
        return [o.scl(s, N_)]
    def inq1(o, p, own=own, fc=fc, val=val, s=s):
        D, Nx, Ny = edge_polys(o, p[own[0]], p[own[1]], fc, val); N_ = Nx if fc == 1 else Ny
        return [o.scl(s, o.sub(D, N_))]
    conds.append(('inQ%s0' % (own,), list(own), inq0)); conds.append(('inQ%s1' % (own,), list(own), inq1))
    for l in range(9):
        if l in own: continue
        def f(o, p, own=own, fc=fc, val=val, l=l, s=s):
            D, Nx, Ny = edge_polys(o, p[own[0]], p[own[1]], fc, val)
            return [o.scl(s, phi(o, D, Nx, Ny, p[own[0]], p[l])), reach(o, D, Nx, Ny, p[l])]
        conds.append(('L%s-%d' % (own, l), list(own) + [l], f))
for own, cx, cy in COR:
    o0 = own[0]
    for l in range(9):
        if l == o0: continue
        def f(o, p, o0=o0, l=l, cx=cx, cy=cy):
            X, Y = o.c(cx), o.c(cy)
            dl = o.add(o.mul(o.sub(p[l][0], X), o.sub(p[l][0], X)), o.mul(o.sub(p[l][1], Y), o.sub(p[l][1], Y)))
            do = o.add(o.mul(o.sub(p[o0][0], X), o.sub(p[o0][0], X)), o.mul(o.sub(p[o0][1], Y), o.sub(p[o0][1], Y)))
            return [o.sub(dl, do), o.sub(dl, o.c(T))]
        conds.append(('C%d-%d' % (o0, l), [o0, l], f))
def enclose_lower(fun, cs, lo, hi):
    """lower bounds of each alternative poly over the box (mean value form intersect natural)"""
    n = 2*len(cs); c = (lo+hi)/2; r = (hi-lo)/2
    pts_f = {}; pts_i = {}
    for k, i in enumerate(cs):
        pts_f[i] = (c[2*k], c[2*k+1])
        pts_i[i] = (var(2*k, lo[2*k], hi[2*k], n), var(2*k+1, lo[2*k+1], hi[2*k+1], n))
    vf = fun(Ops('f'), pts_f); vi = fun(Ops('i', n), pts_i)
    out = []
    for a, b in zip(vf, vi):
        mv = a - np.sum(np.maximum(np.abs(b.glo), np.abs(b.ghi)) * r)
        out.append(max(mv, b.lo))
    return out
def count(fun, cs, lo, hi, depth=0, maxd=40):
    lbs = enclose_lower(fun, cs, lo, hi)
    if max(lbs) > 0: return 1, 0
    if depth >= maxd: return 1, 1
    k = int(np.argmax(hi-lo)); m = (lo[k]+hi[k])/2
    hi1 = hi.copy(); hi1[k] = m; lo2 = lo.copy(); lo2[k] = m
    a1, f1 = count(fun, cs, lo, hi1, depth+1, maxd); a2, f2 = count(fun, cs, lo2, hi, depth+1, maxd)
    return a1+a2, f1+f2
if __name__ == '__main__':
    h = float(sys.argv[1]); maxd = int(sys.argv[2]) if len(sys.argv) > 2 else 30
    tot = 0; fails = 0; worst = []
    for name, cs, fun in conds:
        lo = np.array([max(0.0, F0[i][j]-h) for i in cs for j in (0, 1)]); hi = np.array([min(1.0, F0[i][j]+h) for i in cs for j in (0, 1)])
        n, f = count(fun, cs, lo, hi, 0, maxd)
        tot += n; fails += f; worst.append((n, f, name))
    worst.sort(reverse=True)
    print('h=%.3f conditions %d boxes %d unresolved %d' % (h, len(conds), tot, fails))
    print('largest:', worst[:15])
