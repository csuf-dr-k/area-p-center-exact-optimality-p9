"""Own symbolic derivation (untrusted until Lean-checked): exact stress lambda_(j,i) = mu_j * beta_(j,i)
with barycentric/edge beta solving every vertex equation identically; mu solves the 18 center equations."""
import sympy as sp, time, pickle, os
a, b, c, k = sp.symbols('a b c k')
H = sp.Rational(1, 2); d = (H - b) / 2
C = [(H, 1-k), (1-a, H/2+3*b/2), (1-a, 3*H/2+b/2), (H, H+b-k), (a, 3*H/2+b/2), (1-c, b), (H, 2*b-k), (a, H/2+3*b/2), (c, b)]
V = [(0, 0), (0, 2*b), (0, H+b), (0, 1), (2*a, 1), (2*a, H+b), (H-a, 1-k-d), (H-a, H+b-k-d), (2*c, 0), (1-2*c, 0),
     (H+a, H+b-k-d), (H+a, 1-k-d), (1-2*a, H+b), (1-2*a, 1), (1, 0), (1, 2*b), (1, H+b), (1, 1)]
INC = [[8], [7, 8], [4, 7], [4], [0, 4], [3, 4, 7], [0, 3, 4], [3, 6, 7], [6, 8], [5, 6], [1, 3, 6], [0, 2, 3], [1, 2, 3], [0, 2], [5], [1, 5], [1, 2], [2]]
FIXED = {0: {0, 1}, 1: {0}, 2: {0}, 3: {0, 1}, 4: {1}, 8: {1}, 9: {1}, 13: {1}, 14: {0, 1}, 15: {0}, 16: {0}, 17: {0, 1}}
ROOT = {a: sp.Rational('0.1434279479829035245085390'), b: sp.Rational('0.1387697896827959256213709'),
        c: sp.Rational('0.1842181802793414222985732'), k: sp.Rational('0.0881077941472857645636994')}
def O(p, q, r): return (q[0]-p[0])*(r[1]-p[1]) - (q[1]-p[1])*(r[0]-p[0])
beta = {}
for j, own in enumerate(INC):
    v = V[j]
    if len(own) == 1: beta[(j, own[0])] = sp.Integer(1)
    elif len(own) == 2:
        f = 1 - list(FIXED[j])[0]; i1, i2 = own
        b1 = sp.expand(v[f] - C[i2][f]); b2 = sp.expand(-(v[f] - C[i1][f]))
        s = 1 if b1.subs(ROOT) > 0 else -1
        beta[(j, i1)] = s*b1; beta[(j, i2)] = s*b2
    else:
        i1, i2, i3 = own
        bb = [sp.expand(O(v, C[i2], C[i3])), sp.expand(O(v, C[i3], C[i1])), sp.expand(O(v, C[i1], C[i2]))]
        s = 1 if bb[0].subs(ROOT) > 0 else -1
        for i, x in zip(own, bb): beta[(j, i)] = s*x
# check vertex identities and positivity at root
for j, own in enumerate(INC):
    for f in (0, 1):
        if f in FIXED.get(j, set()): continue
        e = sp.expand(sum(beta[(j, i)]*(V[j][f]-C[i][f]) for i in own))
        assert e == 0, (j, f, e)
print('vertex identities ok; beta at root:', {key: float(v.subs(ROOT)) for key, v in beta.items()})
mu = sp.symbols('mu0:18')
eqs = []
for i in range(9):
    for h in (0, 1):
        eqs.append(sp.expand(sum(mu[j]*beta[(j, i)]*(V[j][h]-C[i][h]) for j in range(18) if i in INC[j])))
G = sp.Matrix([[sp.expand(e.coeff(m)) for m in mu] for e in eqs])
Gn = G.subs(ROOT).evalf(40)
print('numeric rank', sp.Matrix(Gn).rank(iszerofunc=lambda x: abs(x) < 1e-25))
pickle.dump((G, beta), open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'G.pkl'), 'wb'))
