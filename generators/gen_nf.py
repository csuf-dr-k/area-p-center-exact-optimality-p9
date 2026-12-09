"""Generate parts/G_nf.lean: the near-field theorem NF on the product box N(1/128) (own code).

For centers G in N (each coordinate within 1/128 of the dyadic candidate center), the 16 weighted vertices of
the stress are realized as tie points (corners, side points of bisectors, circumcenters) that lie in Q and whose
owners are nearest among all nine centers (162 polynomial sign conditions).  Each condition is certified by
the kernel interval evaluator applied to its exact Taylor expansion around the box center (variables enter as
`x_k - c_k`, so naive interval arithmetic gives the Taylor bound); the identity with the geometric expression is
checked by `ring`.  Covering then gives every weighted contact <= r^2, and S1 gives t* <= r^2."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'discovery'))
from cand import C as CM
INC = [[8], [7, 8], [4, 7], [4], [0, 4], [3, 4, 7], [0, 3, 4], [3, 6, 7], [6, 8], [5, 6], [1, 3, 6], [0, 2, 3], [1, 2, 3],
       [0, 2], [5], [1, 5], [1, 2], [2]]
V0 = [(0, 0), (0, None), (0, None), (0, 1), (None, 1), None, None, None, (None, 0), (None, 0), None, None, None, (None, 1),
      (1, 0), (1, None), (1, None), (1, 1)]
USE = [j for j in range(18) if j not in (0, 14)]
SC = 2 ** 30
H = sp.Rational(1, 128)
CQ = [(sp.Rational(round(float(x) * SC), SC), sp.Rational(round(float(y) * SC), SC)) for x, y in CM]
CK = [CQ[k // 2][k % 2] for k in range(18)]
X = sp.symbols('x0:18')
P = [(X[2 * i], X[2 * i + 1]) for i in range(9)]
SUB0 = {X[k]: CK[k] for k in range(18)}
LINT = json.load(open(os.path.join(HERE, 'nf_lint.json'))) if os.path.exists(os.path.join(HERE, 'nf_lint.json')) else {}


def lq(r):
    r = sp.Rational(r)
    return '(%d : ℚ)' % r.p if r.q == 1 else '((%d : ℚ) / %d)' % (r.p, r.q)


def gname(i): return '(G %d)' % i


def geom(j):
    """sympy (D, Nx, Ny, free comps) and lean texts (D, Nx, Ny, W) for vertex j"""
    own = INC[j]
    if len(own) == 2:
        p, q = own; (px, py), (qx, qy) = P[p], P[q]; fx, fy = V0[j]
        if fx is not None:   # side x = fx, y free
            D = 2 * (qy - py); Ny = ((qx - fx) ** 2 + qy ** 2) - ((px - fx) ** 2 + py ** 2); Nx = fx * D
            dl = 'eDx %s %s' % (gname(p), gname(q)); nyl = 'eNx %s %s %d' % (gname(p), gname(q), fx)
            return D, Nx, Ny, [1], (dl, '%d * %s' % (fx, dl), nyl, 'sideX %s %s %d' % (gname(p), gname(q), fx))
        D = 2 * (qx - px); Nx = ((qy - fy) ** 2 + qx ** 2) - ((py - fy) ** 2 + px ** 2); Ny = fy * D
        dl = 'eDy %s %s' % (gname(p), gname(q)); nxl = 'eNy %s %s %d' % (gname(p), gname(q), fy)
        return D, Nx, Ny, [0], (dl, nxl, '%d * %s' % (fy, dl), 'sideY %s %s %d' % (gname(p), gname(q), fy))
    p, q, r = own; (px, py), (qx, qy), (rx, ry) = P[p], P[q], P[r]
    Aq = (qx ** 2 + qy ** 2) - (px ** 2 + py ** 2); Ar = (rx ** 2 + ry ** 2) - (px ** 2 + py ** 2)
    D = 2 * ((qx - px) * (ry - py) - (qy - py) * (rx - px)); Nx = Aq * (ry - py) - Ar * (qy - py); Ny = (qx - px) * Ar - (rx - px) * Aq
    args = '%s %s %s' % (gname(p), gname(q), gname(r))
    return D, Nx, Ny, [0, 1], ('cD ' + args, 'cNx ' + args, 'cNy ' + args, 'circ ' + args)


def centered_pe(expr):
    """PE text of expr written as sum of a_alpha prod (x_k - c_k)^e"""
    d = sp.symbols('d0:18')
    e = sp.expand(expr.subs({X[k]: CK[k] + d[k] for k in range(18)}))
    Pd = sp.Poly(e, *d)
    parts = []
    for mon, co in Pd.terms():
        fac = []
        for k, ex in enumerate(mon):
            if ex == 0: continue
            dk = '(.sub (.var %d) (.cst %s))' % (k, lq(CK[k]))
            if ex == 1: fac.append(dk)
            elif ex == 2: fac.append('(.sq %s)' % dk)
            else:
                t = '(.sq %s)' % dk
                for _ in range(ex - 2): t = '(.mul %s %s)' % (t, dk)
                fac.append(t)
        if not fac: parts.append('(.cst %s)' % lq(co)); continue
        t = fac[0]
        for f in fac[1:]: t = '(.mul %s %s)' % (t, f)
        parts.append('(.mul (.cst %s) %s)' % (lq(co), t))
    while len(parts) > 1:
        nxt = [('(.add %s %s)' % (parts[i], parts[i + 1])) for i in range(0, len(parts) - 1, 2)]
        if len(parts) % 2: nxt.append(parts[-1])
        parts = nxt
    lb = Pd.coeff_monomial(1) - sum(abs(c) * H ** sum(m) for m, c in Pd.terms() if sum(m) > 0)
    assert lb > 0, ('Taylor bound fails', expr)
    return parts[0], lb


L = []
w = L.append
w('''/-!
# Near-field theorem on the product box `N(1/128)`

`NB` is the set of center tuples whose 18 coordinates lie within `1/128` of the dyadic candidate centers
(multiples of `2^-30`).  On `NB` the 16 weighted vertices of the stress are realized by tie points `WN G j`
(corners, side points of bisectors, circumcenters) that lie in `Q` and whose owners are nearest among all nine
centers: 162 polynomial sign conditions, each certified by kernel interval evaluation of its exact Taylor
expansion around the box center.  Covering then bounds every weighted contact by `r ^ 2`, and `S1` gives
`t* ≤ r ^ 2` (theorem `NF`).  Generated by `generators/gen_nf.py`.
-/

namespace P9

/-! ## Tie points on the sides -/

def eDx (p q : Pt) : ℝ := 2 * (q.2 - p.2)
def eNx (p q : Pt) (X : ℝ) : ℝ := ((q.1 - X) ^ 2 + q.2 ^ 2) - ((p.1 - X) ^ 2 + p.2 ^ 2)
/-- Point of the side `x = X` equidistant from `p` and `q`. -/
noncomputable def sideX (p q : Pt) (X : ℝ) : Pt := (X, eNx p q X * (eDx p q)⁻¹)
def eDy (p q : Pt) : ℝ := 2 * (q.1 - p.1)
def eNy (p q : Pt) (Y : ℝ) : ℝ := ((q.2 - Y) ^ 2 + q.1 ^ 2) - ((p.2 - Y) ^ 2 + p.1 ^ 2)
/-- Point of the side `y = Y` equidistant from `p` and `q`. -/
noncomputable def sideY (p q : Pt) (Y : ℝ) : Pt := (eNy p q Y * (eDy p q)⁻¹, Y)

lemma sideX_2 (p q : Pt) (X : ℝ) (h : eDx p q ≠ 0) : (sideX p q X).2 * eDx p q = eNx p q X := by
  simp only [sideX]; rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

lemma sideY_1 (p q : Pt) (Y : ℝ) (h : eDy p q ≠ 0) : (sideY p q Y).1 * eDy p q = eNy p q Y := by
  simp only [sideY]; rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

lemma sideX_eq (p q : Pt) (X : ℝ) (h : eDx p q ≠ 0) : sqd (sideX p q X) p = sqd (sideX p q X) q := by
  have h2 := sideX_2 p q X h
  have e1 : (sideX p q X).1 = X := rfl
  unfold sqd; rw [e1]; unfold eDx eNx at h2
  linear_combination h2

lemma sideY_eq (p q : Pt) (Y : ℝ) (h : eDy p q ≠ 0) : sqd (sideY p q Y) p = sqd (sideY p q Y) q := by
  have h1 := sideY_1 p q Y h
  have e2 : (sideY p q Y).2 = Y := rfl
  unfold sqd; rw [e2]; unfold eDy eNy at h1
  linear_combination h1

lemma circ_1 (p q r : Pt) (h : cD p q r ≠ 0) : (circ p q r).1 * cD p q r = cNx p q r := by
  simp only [circ]; rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

lemma circ_2 (p q r : Pt) (h : cD p q r ≠ 0) : (circ p q r).2 * cD p q r = cNy p q r := by
  simp only [circ]; rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

lemma orient_ne (p q r : Pt) (h : cD p q r ≠ 0) : orient p q r ≠ 0 := by
  intro h0; apply h; unfold cD; unfold orient at h0; linarith

/-! ## Distance comparison through the incircle-type polynomial `phiL` -/

def phiL (D Nx Ny : ℝ) (p l : Pt) : ℝ :=
  D * ((l.1 ^ 2 + l.2 ^ 2) - (p.1 ^ 2 + p.2 ^ 2)) - 2 * (Nx * (l.1 - p.1) + Ny * (l.2 - p.2))

lemma far_of (w p l : Pt) (D Nx Ny : ℝ) (h1 : w.1 * D = Nx) (h2 : w.2 * D = Ny) :
    D * (sqd w l - sqd w p) = phiL D Nx Ny p l := by
  unfold sqd phiL
  linear_combination (-2 * (l.1 - p.1)) * h1 + (-2 * (l.2 - p.2)) * h2

lemma le_of_phi (w p l : Pt) (D Nx Ny : ℝ) (h1 : w.1 * D = Nx) (h2 : w.2 * D = Ny)
    (hD : 0 < D) (hP : 0 < phiL D Nx Ny p l) : sqd w p ≤ sqd w l := by
  have e := far_of w p l D Nx Ny h1 h2
  rw [← e] at hP
  nlinarith

lemma le_of_phi' (w p l : Pt) (D Nx Ny : ℝ) (h1 : w.1 * D = Nx) (h2 : w.2 * D = Ny)
    (hD : 0 < -D) (hP : 0 < -phiL D Nx Ny p l) : sqd w p ≤ sqd w l := by
  have e := far_of w p l D Nx Ny h1 h2
  rw [← e] at hP
  nlinarith

lemma inQ_of (v D N : ℝ) (hv : v * D = N) (hD : 0 < D) (h0 : 0 < N) (h1 : 0 < D - N) :
    0 ≤ v ∧ v ≤ 1 := by
  constructor <;> nlinarith

lemma inQ_of' (v D N : ℝ) (hv : v * D = N) (hD : 0 < -D) (h0 : 0 < -N) (h1 : 0 < -(D - N)) :
    0 ≤ v ∧ v ≤ 1 := by
  constructor <;> nlinarith

lemma owner_le {G : Fin 9 → Pt} {r : ℝ} (hc : Cover Q G r) (w : Pt) (hw : w ∈ Q) (o : Fin 9)
    (hmin : ∀ k, sqd w (G o) ≤ sqd w (G k)) : sqd w (G o) ≤ r ^ 2 := by
  obtain ⟨k, hk⟩ := hc.2 w hw
  exact (hmin k).trans hk

lemma le_of_sub_pos {a b : ℝ} (h : 0 < b - a) : a ≤ b := by linarith

/-! ## The near-field box -/
''')
w('/-- Coordinates of a center tuple as an environment for the interval evaluator. -/')
w('noncomputable def envG (G : Fin 9 → Pt) : ℕ → ℝ := fun n =>\n  [%s].getD n 0' % ', '.join(
    '(G %d).%d' % (k // 2, k % 2 + 1) for k in range(18)))
w('/-- The box `N(1/128)` around the dyadic candidate centers (candidate labels). -/')
w('def BBN : List (ℚ × ℚ) := [%s]' % ', '.join('(%s, %s)' % (lq(CK[k] - H), lq(CK[k] + H)) for k in range(18)))
w('/-- Center tuples in the near-field box. -/')
w('def NB : Set (Fin 9 → Pt) := {G | InB BBN (envG G)}')
w('lemma gpos (e : PE) (r : ℝ) (G : Fin 9 → Pt) (hG : G ∈ NB) (hr : e.ev (envG G) = r) (hc : e.posB BBN = true) : 0 < r :=\n'
  '  hr ▸ PE.posB_sound BBN _ hG e hc')
w('/-- The 18 tie points (vertices `0` and `14` are unused placeholders). -/')
WL = []
for j in range(18):
    if j in USE and len(INC[j]) > 1: WL.append(geom(j)[4][3])
    else: WL.append('(%d, %d)' % V0[j])
w('noncomputable def WN (G : Fin 9 → Pt) : Fin 18 → Pt :=\n  ![%s]' % ', '.join(WL))

SIMPBASE = ['PE.ev', 'envG']
nconds = [0]


def cond_lemma(name, stmt, expr, defs):
    pe, lb = centered_pe(expr)
    args = [a for a in SIMPBASE + defs if a not in LINT.get(name, [])]
    w('lemma %s (G : Fin 9 → Pt) (hG : G ∈ NB) : %s :=\n  gpos %s _ G hG (by simp [%s]; ring) (by decide +kernel)'
      % (name, stmt, pe, ', '.join(args)))
    nconds[0] += 1


vert_info = {}
for j in USE:
    own = INC[j]
    if len(own) == 1:
        o = own[0]; cx, cy = V0[j]
        for l in range(9):
            if l == o: continue
            expr = (P[l][0] - cx) ** 2 + (P[l][1] - cy) ** 2 - (P[o][0] - cx) ** 2 - (P[o][1] - cy) ** 2
            cond_lemma('nc%d_%d' % (j, l), '0 < sqd (%d, %d) (G %d) - sqd (%d, %d) (G %d)' % (cx, cy, l, cx, cy, o), expr, ['sqd'])
        continue
    D, Nx, Ny, comps, (dl, nxl, nyl, wl) = geom(j)
    s = 1 if D.subs(SUB0) > 0 else -1
    vert_info[j] = (s, comps)
    neg = (lambda t: t) if s == 1 else (lambda t: '-(%s)' % t)
    defs = ['cD', 'cNx', 'cNy', 'cA'] if len(own) == 3 else (['eDx', 'eNx'] if V0[j][0] is not None else ['eDy', 'eNy'])
    cond_lemma('nD%d' % j, '0 < %s' % neg(dl), s * D, defs)
    for c in comps:
        Nc, ncl = (Nx, nxl) if c == 0 else (Ny, nyl)
        cond_lemma('nQ%d_%d_0' % (j, c), '0 < %s' % neg(ncl), s * Nc, defs)
        cond_lemma('nQ%d_%d_1' % (j, c), '0 < %s' % neg('%s - %s' % (dl, ncl)), s * (D - Nc), defs)
    o = own[0]
    for l in range(9):
        if l in own: continue
        phi = D * ((P[l][0] ** 2 + P[l][1] ** 2) - (P[o][0] ** 2 + P[o][1] ** 2)) - 2 * (Nx * (P[l][0] - P[o][0]) + Ny * (P[l][1] - P[o][1]))
        cond_lemma('nL%d_%d' % (j, l), '0 < %s' % neg('phiL (%s) (%s) (%s) (G %d) (G %d)' % (dl, nxl, nyl, o, l)), s * phi,
                   defs + ['phiL'])

# per-vertex owner bounds
for j in USE:
    own = INC[j]; o = own[0]
    concl = ' ∧ '.join('sqd (WN G %d) (G %d) ≤ r ^ 2' % (j, i) for i in own)
    w('lemma nv%d (G : Fin 9 → Pt) (hG : G ∈ NB) (r : ℝ) (hc : Cover Q G r) :\n    %s := by' % (j, concl))
    if len(own) == 1:
        cx, cy = V0[j]
        w('  have hw : WN G %d = (%d, %d) := rfl' % (j, cx, cy))
        w('  rw [hw]')
        w('  have hQ : ((%d, %d) : Pt) ∈ Q := by simp [Q]' % (cx, cy))
        w('  refine owner_le hc _ hQ %d ?_' % o)
        w('  intro k; fin_cases k')
        for k in range(9):
            if k == o: w('  · exact le_refl _')
            else: w('  · exact le_of_sub_pos (nc%d_%d G hG)' % (j, k))
        continue
    s, comps = vert_info[j]
    D, Nx, Ny, comps, (dl, nxl, nyl, wl) = geom(j)
    w('  have hw : WN G %d = %s := rfl' % (j, wl))
    w('  rw [hw]')
    w('  have hD := nD%d G hG' % j)
    w('  have hD0 : %s ≠ 0 := by intro h0; rw [h0] at hD; norm_num at hD' % dl)
    PRIME = '' if s == 1 else "'"
    if len(own) == 3:
        args = '(G %d) (G %d) (G %d)' % tuple(own)
        w('  have h1 := circ_1 %s hD0' % args)
        w('  have h2 := circ_2 %s hD0' % args)
        w('  have eq_q := circ_eq_q %s (orient_ne %s hD0)' % (args, args))
        w('  have eq_r := circ_eq_r %s (orient_ne %s hD0)' % (args, args))
        w('  have a := inQ_of%s _ _ _ h1 hD (nQ%d_0_0 G hG) (nQ%d_0_1 G hG)' % (PRIME, j, j))
        w('  have b := inQ_of%s _ _ _ h2 hD (nQ%d_1_0 G hG) (nQ%d_1_1 G hG)' % (PRIME, j, j))
        w('  have hQ : %s ∈ Q := ⟨a.1, a.2, b.1, b.2⟩' % wl)
        eqs = {own[1]: 'eq_q', own[2]: 'eq_r'}
    else:
        p, q = own; fx, fy = V0[j]
        if fx is not None:
            w('  have h2 := sideX_2 (G %d) (G %d) %d hD0' % (p, q, fx))
            w('  have h1 : (%s).1 * %s = %d * %s := rfl' % (wl, dl, fx, dl))
            w('  have eq_q := sideX_eq (G %d) (G %d) %d hD0' % (p, q, fx))
            w('  have b := inQ_of%s _ _ _ h2 hD (nQ%d_1_0 G hG) (nQ%d_1_1 G hG)' % (PRIME, j, j))
            w('  have hQ : %s ∈ Q := ⟨by simp [sideX], by simp [sideX], b.1, b.2⟩' % wl)
        else:
            w('  have h1 := sideY_1 (G %d) (G %d) %d hD0' % (p, q, fy))
            w('  have h2 : (%s).2 * %s = %d * %s := rfl' % (wl, dl, fy, dl))
            w('  have eq_q := sideY_eq (G %d) (G %d) %d hD0' % (p, q, fy))
            w('  have a := inQ_of%s _ _ _ h1 hD (nQ%d_0_0 G hG) (nQ%d_0_1 G hG)' % (PRIME, j, j))
            w('  have hQ : %s ∈ Q := ⟨a.1, a.2, by simp [sideY], by simp [sideY]⟩' % wl)
        eqs = {q: 'eq_q'}
    w('  have hmin : ∀ k, sqd (%s) (G %d) ≤ sqd (%s) (G k) := by' % (wl, o, wl))
    w('    intro k; fin_cases k')
    for k in range(9):
        if k == o: w('    · exact le_refl _')
        elif k in own: w('    · exact le_of_eq %s' % eqs[k])
        else: w('    · exact le_of_phi%s _ _ _ _ _ _ h1 h2 hD (nL%d_%d G hG)' % (PRIME, j, k))
    w('  have h3 := owner_le hc _ hQ %d hmin' % o)
    parts = ['h3'] + ['(by rw [← %s]; exact h3)' % eqs[i] for i in own[1:]]
    w('  exact ⟨%s⟩' % ', '.join(parts))

# NF theorem
E = [(j, i) for j in USE for i in INC[j]]
fixed = []
FL = ['.1', '.2']
for j in USE:
    v = V0[j]
    if v is None: continue
    for f in (0, 1):
        if v[f] is not None: fixed.append((j, f, v[f]))
w('/-- **Near-field theorem.**  Every covering of `Q` by centers in the near-field box has `t* ≤ r ^ 2`. -/')
w('theorem NF (G : Fin 9 → Pt) (hG : G ∈ NB) (r : ℝ) (hc : Cover Q G r) : rt ≤ r ^ 2 := by')
for j in USE: w('  have v%d := nv%d G hG r hc' % (j, j))
w('  refine S1 (WN G) G (r ^ 2) %s ?_' % ' '.join('rfl' for _ in fixed))
w('  intro e he')
w('  simp only [INC9, List.mem_cons, List.not_mem_nil, or_false] at he')
w('  rcases he with %s' % ' | '.join('rfl' for _ in E))
for (j, i) in E:
    k = INC[j].index(i); n = len(INC[j])
    if n == 1: acc = 'v%d' % j
    else:
        acc = 'v%d' % j + ('.2' * k) + ('.1' if k < n - 1 else '')
    w('  · exact %s' % acc)
w('\nend P9\n')
open(os.path.join(HERE, '..', 'parts', 'G_nf.lean'), 'w').write('\n'.join(L))
print('wrote G_nf.lean', len(L), 'lines;', nconds[0], 'conditions')
