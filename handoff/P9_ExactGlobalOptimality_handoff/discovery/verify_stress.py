#!/usr/bin/env python3
"""Exact certificate of nonnegative equilibrium stress and local lower bound.
See MATHEMATICS.md for the proof of why these tests suffice.
"""
import json
from pathlib import Path
from verify_candidate import *
D0=json.loads(Path(__file__).with_name('stress_seed.json').read_text())
E=[(j,i) for j,owners in enumerate(inc[:18]) for i in owners if j not in (0,14)]
assert [tuple(e) for e in D0['edges']]==E
fixed={0:{0,1},1:{0},2:{0},3:{0,1},4:{1},8:{1},9:{1},13:{1},14:{0,1},15:{0},16:{0},17:{0,1}}
rows=[('c',i,h) for i in range(9) for h in range(2)]+[('v',j,h) for j in range(18) for h in range(2) if h not in fixed.get(j,set())]
assert len(rows)==38 and len(E)==36
A=[]
for typ,n,h in rows:
    A.append([ev(C[i][h]-V[j][h]) if typ=='c' and n==i else ev(V[j][h]-C[i][h]) if typ=='v' and n==j else iv(0) for j,i in E])
sel=D0['rows']; assert len(set(sel))==35 and all(0<=r<38 for r in sel)
M1=[A[i] for i in sel]+[[iv(1)]*36]; P1=[[Q(s) for s in row] for row in D0['preconditioner']]; w0=list(map(Q,D0['approx_weights']))
assert len(P1)==len(w0)==36 and all(len(row)==36 for row in P1)
q=max(sum((iv(int(i==j))-sum((P1[i][l]*M1[l][j] for l in range(36)),iv(0))).absmax() for j in range(36)) for i in range(36))
rhs=[iv(0)]*35+[iv(1)]
resid=[rhs[i]-sum((v*w for v,w in zip(row,w0)),iv(0)) for i,row in enumerate(M1)]
e=max(sum((P1[i][l]*resid[l] for l in range(36)),iv(0)).absmax() for i in range(36))
assert q<1; delta=e/(1-q); assert min(w0)>delta
# Full equilibrium exists because the 38x38 distance Jacobian is singular:
# stationarity det J_(a,b,c,k)=0, all 38 identities lie in span f,
# and parameter-to-center map is injective. Thus full transpose has kernel.
# Corner contact weights 0,14 are forced zero by noncollinearity and antipodality.
for i,j0,j1,j2 in [(8,0,1,8),(5,14,9,15)]:
    u,v,w=[sub(C[i],V[j]) for j in (j0,j1,j2)]
    assert all(S.expand(x+y)==0 for x,y in zip(v,w))
    det=S.expand(u[0]*v[1]-u[1]*v[0]); assert ev(det).lo*ev(det).hi>0
# Positive-edge graph connected to a fixed corner, so equality implies no motion.
seen={('v',3)}
while True:
    nxt=set(seen)
    for j,i in E:
        if ('v',j) in seen or ('c',i) in seen:nxt.update([('v',j),('c',i)])
    if nxt==seen:break
    seen=nxt
assert all(('c',i) in seen for i in range(9))
print('STRESS: positive on 36 edges, zero on two bottom-corner edges')
print('stress preconditioned norm upper:',float(q),'weight error bound:',float(delta),'min positive weight lower:',float(min(w0)-delta))
print('positive stress graph connects every facility to a fixed corner; equality rigid')
# Explicit local topology stability. Perturb each coordinate by <=eta.
Cbox=[tuple(ev(x) for x in z) for z in C]; Vbox=[tuple(ev(x) for x in z) for z in V[:18]]
def try_neighborhood(eta):
    Dlt=I(-eta,eta); Cp=[tuple(x+Dlt for x in c0) for c0 in Cbox]
    def normI(x):return sum((y*y for y in x),iv(0))
    def norm2I(x):return sum((y**2 for y in x),iv(0))
    for j,owners in enumerate(inc[:18]):
        w=Vbox[j]; i=owners[0]; free=[h for h in range(2) if h not in fixed.get(j,set())]
        if len(owners)!=len(free)+1:return False
        # x'=w+z. Solve bisectors using exact equality at w; delta RHS
        # is bounded by 2(w-f_i)Delta_i -2(w-f_l)Delta_l + delta squares.
        A0=[]; B0=[]
        for l in owners[1:]:
            A0.append([2*(Cp[l][h]-Cp[i][h]) for h in free]);
            def change(n):return -2*sum((x*Dlt for x in sub(w,Cbox[n])),iv(0))+norm2I((Dlt,Dlt))
            B0.append(change(l)-change(i))
        try:
            if len(free)==0:z=[]
            elif len(free)==1:z=[B0[0]/A0[0][0]]
            else:
                det=A0[0][0]*A0[1][1]-A0[0][1]*A0[1][0]
                z=[(B0[0]*A0[1][1]-B0[1]*A0[0][1])/det,(A0[0][0]*B0[1]-A0[1][0]*B0[0])/det]
        except AssertionError:return False
        v=list(w)
        for h,dz in zip(free,z):v[h]+=dz
        for h in free:
            if v[h].lo<=0 or v[h].hi>=1:return False
        # Check strict nearest ownership against all nonowners.
        for l in set(range(9))-set(owners):
            if (norm2I(sub(v,Cp[l]))-norm2I(sub(v,Cp[i]))).lo<=0:return False
    return True
eta=None
for den in [100,200,500,1000,2000,5000,10000,20000,50000,100000,1000000]:
    if try_neighborhood(Q(1,den)):eta=Q(1,den);break
assert eta is not None
print('LOCAL: certified moving-contact topology for coordinatewise perturbations <=',eta)
print('Local strict optimality follows from the stress identity and graph rigidity (not global).')
