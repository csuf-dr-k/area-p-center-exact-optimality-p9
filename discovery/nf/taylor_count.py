"""Untrusted: centered Taylor bound  P(c+d) >= a0 - sum_{alpha != 0} |a_alpha| h^|alpha|  (exact rationals,
sympy) for the 162 plain-legitimacy conditions of the 16 weighted classes on N(h), with h dyadic and box
centers = candidate centers rounded to multiples of 2^-30.  Reports conditions whose bound is not positive."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import sympy as sp
from fractions import Fraction
from cand import C as CM
INC = [[8], [7, 8], [4, 7], [4], [0, 4], [3, 4, 7], [0, 3, 4], [3, 6, 7], [6, 8], [5, 6], [1, 3, 6], [0, 2, 3], [1, 2, 3],
       [0, 2], [5], [1, 5], [1, 2], [2]]
V0 = [(0, 0), (0, None), (0, None), (0, 1), (None, 1), None, None, None, (None, 0), (None, 0), None, None, None, (None, 1), (1, 0), (1, None), (1, None), (1, 1)]
USE = [j for j in range(18) if j not in (0, 14)]
SC = 2**30
CQ = [(sp.Rational(round(float(x)*SC), SC), sp.Rational(round(float(y)*SC), SC)) for x, y in CM]
X = sp.symbols('x0:18')
P = [(X[2*i], X[2*i+1]) for i in range(9)]
def DN(j):
    own = INC[j]
    if len(own) == 2:
        (px, py), (qx, qy) = P[own[0]], P[own[1]]; fx, fy = V0[j]
        if fy is not None:
            D = 2*(qx-px); Nx = (qy-fy)**2+qx**2-(py-fy)**2-px**2; return D, Nx, fy*D, [0]
        D = 2*(qy-py); Ny = (qx-fx)**2+qy**2-(px-fx)**2-py**2; return D, fx*D, Ny, [1]
    (px, py), (qx, qy), (rx, ry) = P[own[0]], P[own[1]], P[own[2]]
    Aq = qx**2+qy**2-px**2-py**2; Ar = rx**2+ry**2-px**2-py**2
    D = 2*((qx-px)*(ry-py)-(qy-py)*(rx-px)); Nx = Aq*(ry-py)-Ar*(qy-py); Ny = (qx-px)*Ar-(rx-px)*Aq
    return D, Nx, Ny, [0, 1]
def conds():
    out = []
    for j in USE:
        own = INC[j]
        if len(own) == 1:
            cx, cy = V0[j]; o = own[0]
            for l in range(9):
                if l != o: out.append(('C%d-%d' % (j, l), (P[l][0]-cx)**2+(P[l][1]-cy)**2-(P[o][0]-cx)**2-(P[o][1]-cy)**2))
            continue
        D, Nx, Ny, comps = DN(j)
        s = 1 if D.subs(sub0) > 0 else -1
        out.append(('D%d' % j, s*D))
        for c in comps:
            Nc = Nx if c == 0 else Ny
            out.append(('Q%d_%d_0' % (j, c), s*Nc)); out.append(('Q%d_%d_1' % (j, c), s*(D-Nc)))
        o = own[0]
        for l in range(9):
            if l in own: continue
            phi = D*((P[l][0]**2+P[l][1]**2)-(P[o][0]**2+P[o][1]**2)) - 2*(Nx*(P[l][0]-P[o][0]) + Ny*(P[l][1]-P[o][1]))
            out.append(('L%d-%d' % (j, l), s*phi))
    return out
sub0 = {X[2*i+c]: CQ[i][c] for i in range(9) for c in (0, 1)}
if __name__ == '__main__':
    h = sp.Rational(sys.argv[1])
    d = sp.symbols('d0:18')
    bad = []; mins = []
    for name, poly in conds():
        e = sp.expand(poly.subs({X[k]: sub0[X[k]] + d[k] for k in range(18)}))
        Pd = sp.Poly(e, *d)
        a0 = Pd.coeff_monomial(1)
        rest = sum(abs(c) * h**sum(m) for m, c in Pd.terms() if sum(m) > 0)
        lb = a0 - rest
        mins.append((float(lb), float(a0), name))
        if lb <= 0: bad.append(name)
    mins.sort()
    print('h=%s conditions %d failing %d: %s' % (sys.argv[1], len(mins), len(bad), bad))
    print('tightest:', [(round(a, 5), round(b, 5), n) for a, b, n in mins[:10]])
