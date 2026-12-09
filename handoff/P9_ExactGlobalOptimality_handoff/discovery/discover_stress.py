#!/usr/bin/env python3
"""Numerical discovery ONLY. verify_stress.py validates the proposed data exactly."""
import numpy as np
from scipy.linalg import qr
import json
from pathlib import Path
from verify_candidate import C,V,inc,X,mid,ev,M
E=[(j,i) for j,owners in enumerate(inc[:18]) for i in owners if j not in (0,14)]
# free contact coordinates: corners none, left/right boundary y, bottom/top x, interior both.
fixed={0:{0,1},1:{0},2:{0},3:{0,1},4:{1},8:{1},9:{1},13:{1},14:{0,1},15:{0},16:{0},17:{0,1}}
rows=[('c',i,k) for i in range(9) for k in range(2)]+[('v',j,k) for j in range(18) for k in range(2) if k not in fixed.get(j,set())]
A=np.zeros((38,36))
for i,(typ,n,k) in enumerate(rows):
    for j,(v,c) in enumerate(E):
        if typ=='c' and n==c:A[i,j]=float(ev(C[c][k]-V[v][k],M).lo)
        if typ=='v' and n==v:A[i,j]=float(ev(V[v][k]-C[c][k],M).lo)
_,_,piv=qr(A.T,pivoting=True); selected=list(map(int,piv[:35])); mat=np.vstack([A[selected],np.ones(36)]); inv=np.linalg.inv(mat); w=inv[:,-1]
print('selected',selected,'condition',np.linalg.cond(mat),'min weight',min(w),'max residual',max(abs(A@w)))
fmt=lambda v:format(float(v),'.17g')
json.dump({'rows':selected,'edges':E,'preconditioner':[[fmt(x) for x in r] for r in inv],'approx_weights':[fmt(x) for x in w]},open(Path(__file__).with_name('stress_seed.json'),'w'),indent=2)
