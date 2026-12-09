"""Independent re-implementation (not handoff code): p=9 candidate geometry in high precision.
Untrusted floating/mp exploration only; exact checks are done elsewhere."""
import mpmath as mp
mp.mp.dps = 60
H = mp.mpf(1)/2
MID = ['0.1434279479829035245085390','0.1387697896827959256213709','0.1842181802793414222985732',
       '0.0881077941472857645636994','0.0531933924740393514302257']

def F(x):
    a,b,c,k,t = x
    d = (H-b)/2
    f1 = a*a+d*d-t; f2 = c*c+b*b-t; f3 = k*k+(H-2*a)**2-t; f4 = (2*b-k)**2+(H-2*c)**2-t
    g = 16*a*b*b*c-8*a*b*c*k-8*a*b*c-8*a*b*k+16*a*c*k*k+4*a*c*k-4*b*b*c+2*b*c*k+2*b*c-c*k
    return [f1,f2,f3,f4,g]

def root():
    x = mp.matrix([mp.mpf(s) for s in MID])
    for _ in range(8):
        J = mp.matrix(5,5)
        h = mp.mpf(10)**-40
        f0 = mp.matrix(F(list(x)))
        for j in range(5):
            y = x.copy(); y[j] += h
            fj = mp.matrix(F(list(y)))
            for i in range(5): J[i,j] = (fj[i]-f0[i])/h
        x = x - mp.lu_solve(J, f0)
    return list(x)

X = root()
a,b,c,k,t = X
d = (H-b)/2
C = [(H,1-k),(1-a,H/2+3*b/2),(1-a,3*H/2+b/2),(H,H+b-k),(a,3*H/2+b/2),(1-c,b),(H,2*b-k),(a,H/2+3*b/2),(c,b)]
V = [(0,0),(0,2*b),(0,H+b),(0,1),(2*a,1),(2*a,H+b),(H-a,1-k-d),(H-a,H+b-k-d),(2*c,0),(1-2*c,0),
     (H+a,H+b-k-d),(H+a,1-k-d),(1-2*a,H+b),(1-2*a,1),(1,0),(1,2*b),(1,H+b),(1,1)]
INC = [[8],[7,8],[4,7],[4],[0,4],[3,4,7],[0,3,4],[3,6,7],[6,8],[5,6],[1,3,6],[0,2,3],[1,2,3],[0,2],[5],[1,5],[1,2],[2]]
# fixed coordinates of contacts (0 = x fixed, 1 = y fixed)
FIXED = {0:{0,1},1:{0},2:{0},3:{0,1},4:{1},8:{1},9:{1},13:{1},14:{0,1},15:{0},16:{0},17:{0,1}}
ANCH = [(H,1),(1,H),(1,1),(H,H),(0,1),(1,0),(H,0),(0,H),(0,0)]
def d2(p,q): return (p[0]-q[0])**2+(p[1]-q[1])**2

if __name__ == '__main__':
    print('root', [mp.nstr(v,30) for v in X])
    print('residual', [mp.nstr(v,5) for v in F(X)])
    print('R9 =', mp.nstr(mp.sqrt(t),40))
    for j,(v,own) in enumerate(zip(V,INC)):
        ds = sorted(((d2(v,C[i])-t, i) for i in range(9)))
        non = [(mp.nstr(x,6),i) for x,i in ds if i not in own][:3]
        print(j, [mp.nstr(z,8) for z in v], own, 'owner err', mp.nstr(max(abs(d2(v,C[i])-t) for i in own),3), 'nearest nonowners', non)
