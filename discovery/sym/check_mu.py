import pickle, sympy as sp
G, beta = pickle.load(open('G.pkl', 'rb'))
mvec, use, drop = pickle.load(open('mu.pkl', 'rb'))
a, b, c, k = sp.symbols('a b c k')
g = 16*a*b**2*c-8*a*b*c*k-8*a*b*c-8*a*b*k+16*a*c*k**2+4*a*c*k-4*b**2*c+2*b*c*k+2*b*c-c*k
P = [sp.Poly(m, a, b, c, k) for m in mvec]
gg = P[0]
for p in P[1:]: gg = sp.gcd(gg, p)
print('gcd:', sp.factor(gg.as_expr()))
mred = [sp.div(p, gg)[0] for p in P]
ROOT = {a: sp.Rational('0.1434279479829035245085390'), b: sp.Rational('0.1387697896827959256213709'),
        c: sp.Rational('0.1842181802793414222985732'), k: sp.Rational('0.0881077941472857645636994')}
vals = [float(m.as_expr().subs(ROOT)) for m in mred]
print('values', vals)
sgn = 1 if vals[0] > 0 else -1
mred = [sgn*m for m in mred]
print('terms/deg', [(len(m.terms()), m.total_degree()) for m in mred])
MIR = {0:14,1:15,2:16,3:17,4:13,5:12,6:11,7:10,8:9}
for x, y in list(MIR.items()): MIR[y] = x
mu = [0]*18
for j in range(1, 9): mu[j] = mred[j-1].as_expr(); mu[MIR[j]] = mred[j-1].as_expr()
res = []
for r in range(18):
    e = sp.expand(sum(G[r, j]*mu[j] for j in range(18)))
    if e == 0: res.append('0'); continue
    q, rem = sp.div(sp.Poly(e, a, b, c, k), sp.Poly(g, a, b, c, k))
    res.append('g*(%d terms)' % len(q.terms()) if rem.is_zero else 'NONZERO')
print('rows:', res)
pickle.dump(mu, open('mu_final.pkl', 'wb'))
