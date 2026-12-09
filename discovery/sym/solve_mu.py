import pickle, time, sympy as sp
G, beta = pickle.load(open('G.pkl', 'rb'))
a, b, c, k = sp.symbols('a b c k')
g = 16*a*b**2*c-8*a*b*c*k-8*a*b*c-8*a*b*k+16*a*c*k**2+4*a*c*k-4*b**2*c+2*b*c*k+2*b*c-c*k
MIR = {0:14,1:15,2:16,3:17,4:13,5:12,6:11,7:10,8:9}
for x, y in list(MIR.items()): MIR[y] = x
m = sp.symbols('m1:9')  # mu1..mu8
mu = [0]*18
for j in range(1, 9): mu[j] = m[j-1]; mu[MIR[j]] = m[j-1]
mu[0] = 0; mu[14] = 0
rows = {}
names = [(i, h) for i in range(9) for h in (0, 1)]
for r, (i, h) in enumerate(names):
    rows[(i, h)] = sp.expand(sum(G[r, j]*mu[j] for j in range(18)))
# reduced equation set: c0y c3y c6y c8y c7x c7y c4x c4y  (c8x equivalent to c8y up to factor)
use = [(0,1),(3,1),(6,1),(8,1),(7,0),(7,1),(4,0),(4,1)]
Mx = sp.Matrix([[sp.expand(rows[u].coeff(v)) for v in m] for u in use])
t0 = time.time()
# set m1 = 1 scale later: solve the first 7 of the remaining columns using 7 equations, check the 8th
best = None
for drop in range(8):
    eqi = [q for q in range(8) if q != drop]
    A = Mx[eqi, 1:]; rhs = -Mx[eqi, 0]
    detA = sp.factor(A.det(method='berkowitz'))
    if detA == 0: continue
    print('drop', use[drop], 'det factors:', str(detA)[:200], 'time', round(time.time()-t0, 1), flush=True)
    best = (drop, eqi, A, rhs, detA); break
drop, eqi, A, rhs, detA = best
adjA = A.adjugate(method='berkowitz')
sol = [sp.expand(x) for x in adjA * rhs]  # = detA * (m2..m8) with m1 = 1  => scaled mu: m1 = detA
mvec = [sp.expand(detA)] + sol
chk = sp.expand(sum(Mx[drop, q]*mvec[q] for q in range(8)))
qq, rr = sp.div(sp.Poly(chk, a, b, c, k), sp.Poly(g, a, b, c, k))
print('closing equation remainder mod g is zero:', rr.is_zero, 'quotient terms', len(qq.terms()))
for q in range(8): print('m%d' % (q+1), 'terms', len(sp.Poly(mvec[q], a, b, c, k).terms()), 'deg', sp.Poly(mvec[q], a, b, c, k).total_degree())
pickle.dump((mvec, use, drop), open('mu.pkl', 'wb'))
