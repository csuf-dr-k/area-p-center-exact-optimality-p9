#!/usr/bin/env python3
"""Generate a necessary-condition SAT relaxation of global localization.
An UNSAT result, with a separately checked proof and geometric encoding soundness,
would exclude all coverings at t_upper outside certified local neighborhoods.
SAT is inconclusive. This generator never claims a global proof.
"""
import argparse,json,itertools
from pathlib import Path
from verify_candidate import C,V,inc,ev,M,mid,eps,Q

def md2(pt,box):
    return sum(max(lo-x,0,x-hi)**2 for x,(lo,hi) in zip(pt,box))

def d4(x,y):
    return [(x,y),(1-y,x),(1-x,1-y),(y,1-x),(1-x,y),(x,1-y),(y,x),(1-y,1-x)]

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bins',type=int,default=128)
    ap.add_argument('--witness-grid',type=int,default=16)
    ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--extra-witnesses',type=Path)
    args=ap.parse_args(); n=args.bins; g=args.witness_grid; assert n>0 and g>0
    args.output.mkdir(parents=True,exist_ok=True)
    # Upper bound on the exact candidate's squared radius, not a floating tolerance.
    T=mid[-1]+eps; assert T<Q(1,16)
    anchors=list(itertools.product([Q(0),Q(1,2),Q(1)],repeat=2))
    c0=[tuple(ev(x,M).lo for x in z) for z in C]
    # Each exact candidate center covers its own unique anchor; use archived labels.
    own=[(Q(1,2),Q(1)),(Q(1),Q(1,2)),(Q(1),Q(1)),(Q(1,2),Q(1,2)),(Q(0),Q(1)),(Q(1),Q(0)),(Q(1,2),Q(0)),(Q(0),Q(1,2)),(Q(0),Q(0))]
    assert set(own)==set(anchors)
    orbits=[]
    for s in range(8):
        by_anchor={d4(*a)[s]:d4(*c)[s] for a,c in zip(own,c0)}
        orbit=tuple(by_anchor[a] for a in anchors)
        if orbit not in orbits:orbits.append(orbit)
    inner=Q(49,10000) # inside the exact 1/200 local certificate, allowing root uncertainty
    boxes=[]; clauses=[]; nextvar=0
    coords=[(Q(i,n),Q(i+1,n)) for i in range(n)]
    for a in anchors:
        bx=[]
        for xx in coords:
            if max(xx[0]-a[0],0,a[0]-xx[1])**2>T:continue
            for yy in coords:
                cell=(xx,yy)
                if md2(a,cell)<=T:
                    nextvar+=1;bx.append((nextvar,cell))
        assert bx;boxes.append(bx)
        v=[x for x,_ in bx];clauses.append(v) # at least one
        if len(v)>1:
            s=list(range(nextvar+1,nextvar+len(v)));nextvar+=len(v)-1
            clauses.append([-v[0],s[0]]);clauses.append([-v[-1],-s[-1]])
            for i in range(1,len(v)-1):clauses.extend([[-v[i],s[i]],[-s[i-1],s[i]],[-v[i],-s[i-1]]])
    witnesses=set(itertools.product([Q(i,g) for i in range(g+1)],repeat=2))
    # Rounded contact points are rational witnesses, never assumed exact critical points.
    den=10**9
    for x,y in V[:18]:
        p=tuple(Q(round(ev(z,M).lo*den),den) for z in (x,y))
        witnesses.update(d4(*p))
    if args.extra_witnesses:
        witnesses.update(tuple(map(Q,p)) for p in json.loads(args.extra_witnesses.read_text()))
    assert all(0<=x<=1 and 0<=y<=1 for x,y in witnesses)
    # Safe superset of boxes that might cover the witness at squared radius T.
    for w in sorted(witnesses):
        row=[]
        for a,bx in zip(anchors,boxes):
            if sum((x-y)**2 for x,y in zip(a,w))>4*T:continue
            row.extend(v for v,cell in bx if md2(w,cell)<=T)
        clauses.append(row)
    # If a tuple is outside every exact certified local box, then for each image
    # at least one of its selected boxes is not contained in the smaller rational box.
    def inside(cell,c):return all(x-inner<=lo and hi<=x+inner for x,(lo,hi) in zip(c,cell))
    for orbit in orbits:
        clauses.append([v for c,bx in zip(orbit,boxes) for v,cell in bx if not inside(cell,c)])
    with (args.output/'localize.cnf').open('w') as f:
        f.write(f'p cnf {nextvar} {len(clauses)}\n')
        for row in clauses:f.write(' '.join(map(str,row))+' 0\n')
    fmt=lambda p:[str(x) for x in p]
    meta={'status':'NECESSARY_CONDITION_RELAXATION_ONLY','bins':n,'witness_grid':g,'t_upper':str(T),'inner_radius':str(inner),'anchors':[fmt(a) for a in anchors],'witnesses':[fmt(w) for w in sorted(witnesses)],'orbit_centers':[[fmt(c) for c in o] for o in orbits],'boxes':[[[v,[fmt(x) for x in cell]] for v,cell in bx] for bx in boxes],'variables':nextvar,'clauses':len(clauses),'localization_acceptance_boxes_per_orbit':[sum(inside(cell,c) for c,bx in zip(o,boxes) for _,cell in bx) for o in orbits]}
    (args.output/'model.json').write_text(json.dumps(meta,indent=2)+'\n')
    print({k:meta[k] for k in ['status','bins','variables','clauses','localization_acceptance_boxes_per_orbit']})
    print('Witnesses',len(witnesses),'orbit images',len(orbits),'box counts',[len(x) for x in boxes])
if __name__=='__main__':main()
