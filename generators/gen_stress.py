"""Generate parts/F_stress.lean: the exact equilibrium stress at the root (own code).

lambda_(j,i) = mu_j * beta_(j,i), mu_j polynomial multipliers (discovery/sym/mu_final.pkl, scaled by 2048 to integer
coefficients), beta barycentric (triples), edge ratios (edge points), 1 (corners).  Vertices 0 and 14 carry mu = 0 and
are omitted.  Everything is re-checked by Lean: vertex equations and 17 center equations by `ring`, the closing
center equation as a multiple of g0, positivity by kernel interval evaluation on the root box."""
import sys, os, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
from pe import pe as pe_of
HERE = os.path.dirname(os.path.abspath(__file__))
a, b, c, k = sp.symbols('a b c k')
H = sp.Rational(1, 2); d = (H - b) / 2
CS = [(H, 1-k), (1-a, H/2+3*b/2), (1-a, 3*H/2+b/2), (H, H+b-k), (a, 3*H/2+b/2), (1-c, b), (H, 2*b-k), (a, H/2+3*b/2), (c, b)]
VS = [(0, 0), (0, 2*b), (0, H+b), (0, 1), (2*a, 1), (2*a, H+b), (H-a, 1-k-d), (H-a, H+b-k-d), (2*c, 0), (1-2*c, 0),
      (H+a, H+b-k-d), (H+a, 1-k-d), (1-2*a, H+b), (1-2*a, 1), (1, 0), (1, 2*b), (1, H+b), (1, 1)]
INC = [[8], [7, 8], [4, 7], [4], [0, 4], [3, 4, 7], [0, 3, 4], [3, 6, 7], [6, 8], [5, 6], [1, 3, 6], [0, 2, 3], [1, 2, 3],
       [0, 2], [5], [1, 5], [1, 2], [2]]
FIXED = {0: {0, 1}, 1: {0}, 2: {0}, 3: {0, 1}, 4: {1}, 8: {1}, 9: {1}, 13: {1}, 14: {0, 1}, 15: {0}, 16: {0}, 17: {0, 1}}
ROOT = {a: sp.Rational('0.1434279479829035245085390'), b: sp.Rational('0.1387697896827959256213709'),
        c: sp.Rational('0.1842181802793414222985732'), k: sp.Rational('0.0881077941472857645636994')}
g = 16*a*b**2*c-8*a*b*c*k-8*a*b*c-8*a*b*k+16*a*c*k**2+4*a*c*k-4*b**2*c+2*b*c*k+2*b*c-c*k
mu = pickle.load(open(os.path.join(HERE, '..', 'discovery', 'sym', 'mu_final.pkl'), 'rb'))
mu = [sp.expand(2048 * m) for m in mu]
for m in mu:
    for co in sp.Poly(m, a, b, c, k).coeffs() if m != 0 else []: assert sp.Rational(co).q == 1
USE = [j for j in range(18) if mu[j] != 0]
import json
LINT = json.load(open(os.path.join(HERE, 'stress_lint.json'))) if os.path.exists(os.path.join(HERE, 'stress_lint.json')) else {}
def simpl(name, args):
    return ', '.join(x for x in args if x not in LINT.get(name, []))
assert USE == [j for j in range(18) if j not in (0, 14)]
def O(p, q, r): return (q[0]-p[0])*(r[1]-p[1]) - (q[1]-p[1])*(r[0]-p[0])
# beta: sympy value + lean text (in terms of opaque V/F points)
beta, beta_l = {}, {}
for j in USE:
    own = INC[j]; v = VS[j]
    if len(own) == 1:
        beta[(j, own[0])] = sp.Integer(1); beta_l[(j, own[0])] = '1'
    elif len(own) == 2:
        f = 1 - list(FIXED[j])[0]; i1, i2 = own; fl = '.1' if f == 0 else '.2'
        b1 = sp.expand(v[f] - CS[i2][f]); b2 = sp.expand(-(v[f] - CS[i1][f]))
        s = 1 if b1.subs(ROOT) > 0 else -1
        beta[(j, i1)] = s*b1; beta[(j, i2)] = s*b2
        if s == 1:
            beta_l[(j, i1)] = '((V%d)%s - (F%d)%s)' % (j, fl, i2, fl); beta_l[(j, i2)] = '((F%d)%s - (V%d)%s)' % (i1, fl, j, fl)
        else:
            beta_l[(j, i1)] = '((F%d)%s - (V%d)%s)' % (i2, fl, j, fl); beta_l[(j, i2)] = '((V%d)%s - (F%d)%s)' % (j, fl, i1, fl)
    else:
        i1, i2, i3 = own
        trip = [(i2, i3), (i3, i1), (i1, i2)]
        bb = [sp.expand(O(v, CS[p], CS[q])) for p, q in trip]
        s = 1 if bb[0].subs(ROOT) > 0 else -1
        for i, x, (p, q) in zip(own, bb, trip):
            beta[(j, i)] = s*x
            beta_l[(j, i)] = ('orient V%d F%d F%d' if s == 1 else 'orient V%d F%d F%d') % ((j, p, q) if s == 1 else (j, q, p))
for key, val in beta.items(): assert val.subs(ROOT) > 0, key
for j in USE: assert mu[j].subs(ROOT) > 0, j
E = [(j, i) for j in USE for i in INC[j]]
# vertex identities
for j in USE:
    for f in (0, 1):
        if f in FIXED.get(j, set()): continue
        assert sp.expand(sum(beta[(j, i)]*(VS[j][f]-CS[i][f]) for i in INC[j])) == 0
# center equations
cq = {}
for i in range(9):
    for h in (0, 1):
        e = sp.expand(sum(mu[j]*beta[(j, i)]*(VS[j][h]-CS[i][h]) for j in USE if i in INC[j]))
        if e == 0: cq[(i, h)] = None; continue
        q, r = sp.div(sp.Poly(e, a, b, c, k), sp.Poly(g, a, b, c, k))
        assert r.is_zero, (i, h)
        cq[(i, h)] = q.as_expr()
assert [x for x in cq if cq[x] is not None] == [(0, 1)]
# lean printing
RN = {a: 'ra', b: 'rb', c: 'rc', k: 'rk'}
def lean_poly(expr):
    P = sp.Poly(sp.expand(expr), a, b, c, k)
    out = []
    for mon, co in P.terms():
        fac = []
        for v, e in zip((a, b, c, k), mon):
            if e == 1: fac.append(RN[v])
            elif e > 1: fac.append('%s ^ %d' % (RN[v], e))
        co = sp.Rational(co)
        cs = ('%d' % abs(co.p)) if co.q == 1 else '(%d / %d)' % (abs(co.p), co.q)
        body = ' * '.join(([cs] if (cs != '1' or not fac) else []) + fac)
        out.append(('- ' if co < 0 else '+ ') + body)
    s = ' '.join(out)
    return s[2:] if s.startswith('+ ') else '-' + s[1:] if s.startswith('- ') else s
L = []
w = L.append
w('/-!\n# G1: the exact equilibrium stress at the root\n\n'
  'Weights `lam j i = mu j * beta j i` on the 36 contacts (vertices `0` and `14` carry zero weight): `mu j` are explicit\n'
  'integer polynomials in the root coordinates, `beta` barycentric (interior vertices) or edge ratios (edge vertices).\n'
  'The vertex equations and 17 center equations hold identically (`ring`); the closing center equation is a multiple\n'
  'of `g0`.  All weights are positive at the root (kernel interval evaluation).  Consequence `S1`: if points `W`\n'
  '(with the boundary coordinates of the candidate vertices) and arbitrary centers `G` satisfy every contact inequality\n'
  '`sqd (W j) (G i) ≤ s`, then `rt ≤ s` (`rt = t*`).  Generated by `generators/gen_stress.py`.\n-/\n\nnamespace P9\n')
for j in USE: w('noncomputable def mu%d : ℝ := %s' % (j, lean_poly(mu[j])))
for (j, i) in E: w('noncomputable def lam%d_%d : ℝ := mu%d * %s' % (j, i, j, beta_l[(j, i)]))
UNFV = lambda js, is_: ', '.join(['V%d' % x for x in sorted(set(js))] + ['F%d' % x for x in sorted(set(is_))])
# positivity
for j in USE:
    w('lemma mu%d_pos : 0 < mu%d :=\n  rpos %s _ (by simp [%s]; ring) (by decide +kernel)'
      % (j, j, pe_of(mu[j], (a, b, c, k), {a: 0, b: 1, c: 2, k: 3}),
         simpl('mu%d_pos' % j, ['PE.ev', 'env1', 'mu%d' % j, 'ra', 'rb', 'rc', 'rk'])))
for (j, i) in E:
    if beta_l[(j, i)] == '1':
        w('lemma lam%d_%d_pos : 0 < lam%d_%d := by\n  unfold lam%d_%d; linarith [mu%d_pos]' % (j, i, j, i, j, i, j))
        w('lemma lam%d_%d_nn : 0 ≤ lam%d_%d := lam%d_%d_pos.le' % (j, i, j, i, j, i))
        continue
    stmt = '0 < %s' % beta_l[(j, i)]
    nm = 'be%d_%d' % (j, i)
    w('lemma %s : %s :=\n  rpos %s _ (by simp [%s]; ring) (by decide +kernel)'
      % (nm, stmt, pe_of(beta[(j, i)], (a, b, c, k), {a: 0, b: 1, c: 2, k: 3}),
         simpl(nm, ['PE.ev', 'env1', 'ra', 'rb', 'rc', 'rk', 'orient'] + UNFV([j], INC[j]).split(', '))))
    w('lemma lam%d_%d_nn : 0 ≤ lam%d_%d := by\n  unfold lam%d_%d; exact (mul_pos mu%d_pos be%d_%d).le' % (j, i, j, i, j, i, j, j, i))
# vertex equations
FL = ['.1', '.2']
vel = []
for j in USE:
    for f in (0, 1):
        if f in FIXED.get(j, set()): continue
        lhs = ' + '.join('lam%d_%d * ((V%d)%s - (F%d)%s)' % (j, i, j, FL[f], i, FL[f]) for i in INC[j])
        nm = 've%d_%d' % (j, f); vel.append((j, f, nm))
        w('lemma %s : %s = 0 := by\n  simp only [%s]\n  ring'
          % (nm, lhs, simpl(nm, ['lam%d_%d' % (j, i) for i in INC[j]] + ['orient'] + UNFV([j], INC[j]).split(', '))))
# center equations
cel = []
for i in range(9):
    for h in (0, 1):
        js = [j for j in USE if i in INC[j]]
        lhs = ' + '.join('lam%d_%d * ((V%d)%s - (F%d)%s)' % (j, i, j, FL[h], i, FL[h]) for j in js)
        nm = 'ce%d_%d' % (i, h); cel.append((i, h, nm, js))
        unf = simpl(nm, ['lam%d_%d' % (j, i) for j in js] + ['mu%d' % j for j in sorted(set(js))] + ['orient']
                    + UNFV(js, sum((INC[j] for j in js), [])).split(', '))
        if cq[(i, h)] is None:
            w('lemma %s : %s = 0 := by\n  simp only [%s]\n  ring' % (nm, lhs, unf))
        else:
            w('lemma %s : %s = 0 := by\n  have hg := hg0\n  simp only [g0] at hg\n  simp only [%s]\n  linear_combination (%s) * hg'
              % (nm, lhs, unf, lean_poly(cq[(i, h)])))
# incidence list and main theorem
w('/-- The 36 weighted contacts `(vertex, center)` of the stress. -/')
w('def INC9 : List (Fin 18 × Fin 9) := [%s]' % ', '.join('(%d, %d)' % e for e in E))
fixed_h = []
for j in USE:
    for f in sorted(FIXED.get(j, set())):
        val = VS[j][f]; fixed_h.append((j, f, int(val)))
hyps = ' '.join('(hW%d_%d : (W %d)%s = %d)' % (j, f, j, FL[f], v) for j, f, v in fixed_h)
lamsum = ' + '.join('lam%d_%d' % e for e in E)
def sq_e(j, i):
    return ('lam%d_%d * ((((W %d).1 - (V%d).1) - ((G %d).1 - (F%d).1)) ^ 2 + (((W %d).2 - (V%d).2) - ((G %d).2 - (F%d).2)) ^ 2)'
            % (j, i, j, j, i, i, j, j, i, i))
w('/-- Expansion identity of the weighted contact sum around the candidate (equilibrium of the stress). -/')
w('lemma S1key (W : Fin 18 → Pt) (G : Fin 9 → Pt) %s :\n    (%s) - rt * (%s) - (%s) = 0 := by' % (
    hyps, ' + '.join('lam%d_%d * sqd (W %d) (G %d)' % (j, i, j, i) for j, i in E), lamsum, ' + '.join(sq_e(j, i) for j, i in E)))
for (j, f, v) in fixed_h:
    w('  have hV%d_%d : (V%d)%s = %d := by simp [V%d]' % (j, f, j, FL[f], v, j))
for (j, i) in E:
    w('  have c%d_%d := inc%d_%d' % (j, i, j, i))
w('  simp only [sqd] at %s ⊢' % ' '.join(['c%d_%d' % e for e in E]))
terms = ['lam%d_%d * c%d_%d' % (j, i, j, i) for j, i in E]
for (j, f, nm) in vel: terms.append('2 * ((W %d)%s - (V%d)%s) * %s' % (j, FL[f], j, FL[f], nm))
for (i, h, nm, js) in cel: terms.append('(-2) * ((G %d)%s - (F%d)%s) * %s' % (i, FL[h], i, FL[h], nm))
for (j, f, v) in fixed_h:
    S = ' + '.join('lam%d_%d * ((V%d)%s - (F%d)%s)' % (j, i, j, FL[f], i, FL[f]) for i in INC[j])
    terms.append('2 * (%s) * (hW%d_%d - hV%d_%d)' % (S, j, f, j, f))
w('  linear_combination ' + ' + '.join(terms))
w('lemma fin_step {A B C D : ℝ} (h : A - B - C = 0) (hC : 0 ≤ C) (hA : A ≤ D) : B ≤ D := by linarith')
def chain(f, items):
    t = items[0]
    for x in items[1:]: t = '%s (%s) (%s)' % (f, t, x)
    return t
w('/-- **Exact stress inequality.**  Points `W` with the boundary coordinates of the candidate vertices and arbitrary\n'
  'centers `G`: if every weighted contact satisfies `sqd (W j) (G i) ≤ s`, then `t* ≤ s`. -/')
w('theorem S1 (W : Fin 18 → Pt) (G : Fin 9 → Pt) (s : ℝ) %s\n    (hs : ∀ e ∈ INC9, sqd (W e.1) (G e.2) ≤ s) : rt ≤ s := by' % hyps)
w('  have key := S1key W G %s' % ' '.join('hW%d_%d' % (j, f) for j, f, v in fixed_h))
w('  have hC : 0 ≤ %s :=\n    %s' % (' + '.join(sq_e(j, i) for j, i in E),
    chain('add_nonneg', ['mul_nonneg lam%d_%d_nn (add_nonneg (sq_nonneg _) (sq_nonneg _))' % e for e in E])))
w('  have hA : %s ≤ %s :=\n    %s' % (' + '.join('lam%d_%d * sqd (W %d) (G %d)' % (j, i, j, i) for j, i in E),
    ' + '.join('lam%d_%d * s' % e for e in E),
    chain('add_le_add', ['mul_le_mul_of_nonneg_left (hs (%d, %d) (by simp [INC9])) lam%d_%d_nn' % (j, i, j, i) for j, i in E])))
w('  have h1 := fin_step key hC hA')
w('  have hL : 0 < %s := by linarith [lam3_4_pos, %s]' % (lamsum, ', '.join('lam%d_%d_nn' % e for e in E)))
w('  have h2 : rt * (%s) ≤ s * (%s) := by linarith' % (lamsum, lamsum))
w('  exact le_of_mul_le_mul_right h2 hL')
w('\nend P9\n')
open(os.path.join(HERE, '..', 'parts', 'F_stress.lean'), 'w').write('\n'.join(L))
print('wrote F_stress.lean', len(L), 'lines; contacts', len(E), 'vertex eqs', len(vel), 'center eqs', len(cel))
