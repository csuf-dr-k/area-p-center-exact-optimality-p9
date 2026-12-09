#!/usr/bin/env python3
"""Exact rational interval checks for the five-variable p=9 candidate.
Requires SymPy for polynomial manipulation, not numerical decision-making.
The contraction proof and geometric lemmas are stated in MATHEMATICS.md.
This script does NOT certify global optimality and is not a Lean proof.
"""
from fractions import Fraction as Q
from dataclasses import dataclass
import sympy as S

@dataclass(frozen=True)
class I:
    lo: Q
    hi: Q
    def __add__(self,o):
        o=iv(o); return I(self.lo+o.lo,self.hi+o.hi)
    __radd__=__add__
    def __neg__(self): return I(-self.hi,-self.lo)
    def __sub__(self,o): return self+-iv(o)
    def __rsub__(self,o): return iv(o)+-self
    def __mul__(self,o):
        o=iv(o); p=[a*b for a in (self.lo,self.hi) for b in (o.lo,o.hi)]; return I(min(p),max(p))
    __rmul__=__mul__
    def __truediv__(self,o):
        o=iv(o); assert o.lo*o.hi>0, 'interval division by possible zero'; return self*I(1/o.hi,1/o.lo)
    def __pow__(self,n):
        if n<0:return iv(1)/self**(-n)
        if n==0:return iv(1)
        if n%2:return self*self**(n-1)
        h=self**(n//2); return I(Q(0) if h.lo<=0<=h.hi else min(h.lo*h.lo,h.hi*h.hi),max(h.lo*h.lo,h.hi*h.hi))
    def absmax(self):return max(abs(self.lo),abs(self.hi))
def iv(x):
    if isinstance(x,I):return x
    x=Q(str(x));return I(x,x)
a,b,c,k,t=S.symbols('a b c k t'); X=(a,b,c,k,t); H=S.Rational(1,2); D=H-b; d=D/2
f=[a*a+d*d-t,c*c+b*b-t,k*k+(H-2*a)**2-t,(2*b-k)**2+(H-2*c)**2-t]
g=S.expand(-S.Matrix(f).jacobian(X[:4]).det()/2)
F=f+[g]
mid=list(map(Q,['0.1434279479829035245085390','0.1387697896827959256213709','0.1842181802793414222985732','0.0881077941472857645636994','0.0531933924740393514302257']))
eps=Q(1,10**20); box={x:I(m-eps,m+eps) for x,m in zip(X,mid)}; M={x:iv(m) for x,m in zip(X,mid)}
def ev(e,B=box):
    e=S.sympify(e)
    if e.is_Rational:return iv(e)
    if e in B:return B[e]
    if e.is_Add:return sum((ev(v,B) for v in e.args),iv(0))
    if e.is_Mul:
        out=iv(1)
        for v in e.args:out*=ev(v,B)
        return out
    if e.is_Pow and e.exp.is_Integer:return ev(e.base,B)**int(e.exp)
    raise ValueError(e)
def rational(x):return S.Rational(x.numerator,x.denominator)
J=S.Matrix(F).jacobian(X); inv=J.subs(dict(zip(X,map(rational,mid)))).inv()
B=[[Q(str(inv[i,j])) for j in range(5)] for i in range(5)]
Jbox=[[ev(J[i,j]) for j in range(5)] for i in range(5)]
q=max(sum((iv(int(i==j))-sum((B[i][l]*Jbox[l][j] for l in range(5)),iv(0))).absmax() for j in range(5)) for i in range(5))
res=max(sum((B[i][j]*ev(F[j],M) for j in range(5)),iv(0)).absmax() for i in range(5))
assert q<1 and res+q*eps<eps
print('ROOT: unique solution in rational box by contraction')
print('contraction norm upper:',float(q),'center correction bound:',float(res),'box halfwidth:',float(eps))
print('stationarity polynomial:',g)
assert ev(t).lo>Q(23,100)**2 and ev(t).hi<Q(231,1000)**2
# Exact construction, retaining archived center indices.
C=[(H,1-k),(1-a,H/2+3*b/2),(1-a,3*H/2+b/2),(H,H+b-k),(a,3*H/2+b/2),(1-c,b),(H,2*b-k),(a,H/2+3*b/2),(c,b)]
V=[(0,0),(0,2*b),(0,H+b),(0,1),(2*a,1),(2*a,H+b),(H-a,1-k-d),(H-a,H+b-k-d),(2*c,0),(1-2*c,0),(H+a,H+b-k-d),(H+a,1-k-d),(1-2*a,H+b),(1-2*a,1),(1,0),(1,2*b),(1,H+b),(1,1)]
inc=[[8],[7,8],[4,7],[4],[0,4],[3,4,7],[0,3,4],[3,6,7],[6,8],[5,6],[1,3,6],[0,2,3],[1,2,3],[0,2],[5],[1,5],[1,2],[2]]
def sub(x,y):return tuple(i-j for i,j in zip(x,y))
def dot(x,y):return sum(i*j for i,j in zip(x,y))
def norm(x):return dot(x,x)
def orient(x,y,z):
    u,v=sub(y,x),sub(z,x);return u[0]*v[1]-u[1]*v[0]
# Each contact identity is in the rational linear span of the four contact equations.
monoms=sorted(set().union(*(S.Poly(e,*X).monoms() for e in f)))
A=S.Matrix([[S.Poly(e,*X).coeff_monomial(m) for e in f] for m in monoms]); assert A.rank()==4
for j,owners in enumerate(inc):
    for i in owners:
        P=S.Poly(norm(sub(V[j],C[i]))-t,*X)
        assert set(P.monoms())<=set(monoms) or P.is_zero
        y=S.Matrix([P.coeff_monomial(m) for m in monoms]); w=A.gauss_jordan_solve(y)[0]; assert S.expand(P.as_expr()-sum(x*y for x,y in zip(w,f)))==0
# Two noncritical Voronoi vertices via equal-distance equations.
def circum(i,j,l):
    u,v,w=C[i],C[j],C[l]; aa,bb=sub(v,u),sub(w,u); z1=(norm(v)-norm(u))/2; z2=(norm(w)-norm(u))/2; det=aa[0]*bb[1]-aa[1]*bb[0]; assert ev(det).lo*ev(det).hi>0
    return ((z1*bb[1]-aa[1]*z2)/det,(aa[0]*z2-z1*bb[0])/det)
V += [circum(6,7,8),circum(1,5,6)]; inc += [[6,7,8],[1,5,6]]
# Each cell counterclockwise, using actual archived Voronoi topology.
P=[[6,11,13,4],[12,10,19,15,16],[11,12,16,17,13],[7,10,12,11,6,5],[2,5,6,4,3],[19,9,14,15],[19,10,7,18,8,9],[18,7,5,2,1],[18,1,0,8]]
# Bounds and owner inequalities. Contact equalities were proved above; extra vertices strict.
for z in C+V:
    for x in z:
        if S.sympify(x) in (0,1):continue
        assert ev(x).lo>0 and ev(x).hi<1
for j,owners in enumerate(inc):
    for i in owners:
        if j>=18:assert ev(t-norm(sub(V[j],C[i]))).lo>0
    for i in set(range(9))-set(owners):
        # Nonincident centers farther than owners; sufficient to check against radius at contacts.
        assert ev(norm(sub(V[j],C[i]))-norm(sub(V[j],C[owners[0]]))).lo>0
# Verify all directed edges support their cells, and lie on a square side or owner bisector.
# For a shared bisector, endpoint equalities follow from common incidence (proved above or by circumcenter formula).
for i,cell in enumerate(P):
    for j,l in zip(cell,cell[1:]+cell[:1]):
        assert i in inc[j] and i in inc[l]
        for h in set(cell)-{j,l}:assert ev(orient(V[j],V[l],V[h])).lo>0
        if any(S.sympify(V[j][k0])==S.sympify(V[l][k0])==q0 for k0 in range(2) for q0 in (0,1)):
            assert ev(orient(V[j],V[l],(H,H))).lo>0
        else:
            others=(set(inc[j])&set(inc[l]))-{i}; assert len(others)==1
            other=next(iter(others)); assert ev(orient(V[j],V[l],C[i])).lo>0
            # i's center is strictly closer to itself, so its side is the nearest-center halfplane.
            assert ev(norm(sub(C[i],C[other]))).lo>0
print('COVERAGE: 9 convex cells, 18 exact critical vertices, 2 strict vertices; all incidence and edge checks PASS')
print('EXACT candidate squared radius in',float(box[t].lo),float(box[t].hi),'(rational endpoints in source)')
# Contact escape vectors, integer components. Verify each critical vertex has an incident improving center.
U=[(-1,-1),(-1,2),(-1,2),(-1,-1),(-1,0),(3,3),(3,-3),(-1,0),(-1,1)]
assign=[]
for j,owners in enumerate(inc[:18]):
    i=max(owners,key=lambda i:ev(dot(sub(V[j],C[i]),U[i])).lo)
    z=ev(dot(sub(V[j],C[i]),U[i]));assert z.lo>0;assign.append((j,i,float(z.lo)))
print('STRICT IMPROVEMENT: all 18 contacts; minimum dot lower bound',min(z for _,_,z in assign))
print('assignments (vertex, center, lower bound rounded for display):',assign)
print('GLOBAL LOWER BOUND: NOT PROVED')
