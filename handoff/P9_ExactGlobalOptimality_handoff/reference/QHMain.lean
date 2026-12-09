import Mathlib

/-! ===== part `Core.lean.part` (sha256 d63c479b2a8405b7...) ===== -/

/-!
# Exact staggered candidates for unit-square p-center coverings (Qinghua handoff)

Generic part.  For an exact candidate (centers with coordinates in `ℚ(√d)`, exact
radius `R ∈ ℚ(√d)`) a certificate consists of one polygon per center (the clipped
Voronoi cell of the handoff, vertices in counter-clockwise order), a constraint tag
for every polygon edge (a side of the square or the bisector with another center),
an improving center for every polygon vertex, improvement directions `U`, and one
contact point `x0`.  `Cert.ok` checks a certificate by exact rational arithmetic in
`ℚ(√d)` (kernel evaluation, `decide +kernel`); `Cert.sound` turns a passing check into

* T1: all centers lie in `Q` and `R` is the least `r` with `Cover Q F r`;
* T2: every finite `V ⊆ Q` has `rho p V < R`.

Coverage is proved WITHOUT an area argument: a point of `Q` lies in the cell of a
nearest center, which satisfies every edge half-plane of the certified polygon; a
fan-triangulation lemma (no convexity needed) and the barycentric identity give
`sqd x (F i) ≤ R²`, with equality only at a polygon vertex.

Definitions `Pt`, `sqd`, `Q`, `Cover`, `Feas`, `rho` are verbatim copies of
`Research/AttainmentP8/Core.lean` (namespace `PC`).

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace QH

open Set Filter Topology

/-! ## Definitions (verbatim from `PC`) -/

/-- Points of the plane. -/
abbrev Pt := ℝ × ℝ

/-- Squared Euclidean distance. -/
def sqd (u v : Pt) : ℝ := (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2

/-- The closed unit square `[0,1]²`. -/
def Q : Set Pt := {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1}

/-- `F` covers `S` with closed disks of radius `r`. -/
def Cover {p : ℕ} (S : Set Pt) (F : Fin p → Pt) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ v ∈ S, ∃ i, sqd v (F i) ≤ r ^ 2

/-- Feasible radii, centers constrained to `Q`. -/
def Feas (p : ℕ) (S : Set Pt) : Set ℝ :=
  {r | ∃ F : Fin p → Pt, (∀ i, F i ∈ Q) ∧ Cover S F r}

/-- The p-center radius of `S` (centers in `Q`). -/
noncomputable def rho (p : ℕ) (S : Set Pt) : ℝ := sInf (Feas p S)

/-! ## Real plane geometry -/

lemma sqd_nonneg (u v : Pt) : 0 ≤ sqd u v := by unfold sqd; positivity

/-- Twice the signed area of the triangle `(a, b, c)`. -/
def orient (a b c : Pt) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

lemma orient_swap (a b c : Pt) : orient a b c = - orient b a c := by unfold orient; ring

lemma orient_cyc (a b c : Pt) : orient a b c = orient b c a := by unfold orient; ring

/-- `orient² ≤ |b-a|² |c-a|²` (2-D Lagrange identity). -/
lemma orient_sq_le (a b c : Pt) : orient a b c ^ 2 ≤ sqd a b * sqd c a := by
  have h : sqd a b * sqd c a = orient a b c ^ 2
      + ((b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2)) ^ 2 := by
    unfold sqd orient; ring
  rw [h]; nlinarith [sq_nonneg ((b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2))]

lemma sqd_pos_of_orient (a b c : Pt) (h : 0 < orient a b c) : 0 < sqd a b := by
  have h1 := orient_sq_le a b c
  have h2 : 0 < orient a b c ^ 2 := by positivity
  have h3 := sqd_nonneg a b
  have h4 := sqd_nonneg c a
  rcases h3.lt_or_eq with h5 | h5
  · exact h5
  · rw [← h5] at h1; nlinarith

/-- Barycentric (Cramer) identities. -/
lemma bary1 (a b c x : Pt) :
    orient a b c * x.1 = orient b c x * a.1 + orient c a x * b.1 + orient a b x * c.1 := by
  unfold orient; ring

lemma bary2 (a b c x : Pt) :
    orient a b c * x.2 = orient b c x * a.2 + orient c a x * b.2 + orient a b x * c.2 := by
  unfold orient; ring

lemma bary_sum (a b c x : Pt) :
    orient b c x + orient c a x + orient a b x = orient a b c := by
  unfold orient; ring

/-- The barycentric identity for the squared distance. -/
lemma tri_identity (a b c x f : Pt) (ρ : ℝ) :
    orient a b c ^ 2 * (ρ - sqd x f) =
      orient a b c * (orient b c x * (ρ - sqd a f) + orient c a x * (ρ - sqd b f)
        + orient a b x * (ρ - sqd c f))
      + (orient b c x * orient c a x * sqd a b + orient c a x * orient a b x * sqd b c
        + orient a b x * orient b c x * sqd c a) := by
  unfold orient sqd; ring

/-- A point of a positively oriented triangle whose vertices lie in the closed disk
`sqd · f ≤ ρ` lies in the disk, and reaches its boundary only at a vertex. -/
lemma tri (a b c x f : Pt) (ρ : ℝ) (hD : 0 < orient a b c)
    (h1 : 0 ≤ orient a b x) (h2 : 0 ≤ orient b c x) (h3 : 0 ≤ orient c a x)
    (ha : sqd a f ≤ ρ) (hb : sqd b f ≤ ρ) (hc : sqd c f ≤ ρ) :
    sqd x f ≤ ρ ∧ (sqd x f = ρ → x = a ∨ x = b ∨ x = c) := by
  have hid := tri_identity a b c x f ρ
  have hsum := bary_sum a b c x
  have hx1 := bary1 a b c x
  have hx2 := bary2 a b c x
  have dab : 0 < sqd a b := sqd_pos_of_orient a b c hD
  have dbc : 0 < sqd b c := sqd_pos_of_orient b c a (by rw [← orient_cyc]; exact hD)
  have dca : 0 < sqd c a := sqd_pos_of_orient c a b (by rw [← orient_cyc, ← orient_cyc]; exact hD)
  set D := orient a b c with hDdef
  set α := orient b c x
  set β := orient c a x
  set γ := orient a b x
  have e1 : 0 ≤ α * (ρ - sqd a f) := mul_nonneg h2 (by linarith)
  have e2 : 0 ≤ β * (ρ - sqd b f) := mul_nonneg h3 (by linarith)
  have e3 : 0 ≤ γ * (ρ - sqd c f) := mul_nonneg h1 (by linarith)
  have t1 : 0 ≤ D * (α * (ρ - sqd a f) + β * (ρ - sqd b f) + γ * (ρ - sqd c f)) :=
    mul_nonneg hD.le (by linarith)
  have p1 : 0 ≤ α * β * sqd a b := mul_nonneg (mul_nonneg h2 h3) dab.le
  have p2 : 0 ≤ β * γ * sqd b c := mul_nonneg (mul_nonneg h3 h1) dbc.le
  have p3 : 0 ≤ γ * α * sqd c a := mul_nonneg (mul_nonneg h1 h2) dca.le
  have hD2 : 0 < D ^ 2 := by positivity
  constructor
  · by_contra hneg
    rw [not_le] at hneg
    have : D ^ 2 * (ρ - sqd x f) < 0 := mul_neg_of_pos_of_neg hD2 (by linarith)
    linarith
  · intro heq
    have h0 : D ^ 2 * (ρ - sqd x f) = 0 := by rw [heq]; ring
    have q1 : α * β * sqd a b = 0 := by linarith
    have q2 : β * γ * sqd b c = 0 := by linarith
    have q3 : γ * α * sqd c a = 0 := by linarith
    have r1 : α * β = 0 := (mul_eq_zero.mp q1).resolve_right dab.ne'
    have r2 : β * γ = 0 := (mul_eq_zero.mp q2).resolve_right dbc.ne'
    have r3 : γ * α = 0 := (mul_eq_zero.mp q3).resolve_right dca.ne'
    have hDne : D ≠ 0 := hD.ne'
    by_cases hα : α = 0
    · by_cases hβ : β = 0
      · -- γ = D, x = c
        have hγ : γ = D := by linarith
        right; right
        apply Prod.ext
        · apply mul_left_cancel₀ hDne
          rw [hx1, hα, hβ, hγ]; ring
        · apply mul_left_cancel₀ hDne
          rw [hx2, hα, hβ, hγ]; ring
      · have hγ : γ = 0 := (mul_eq_zero.mp r2).resolve_left hβ
        have hβD : β = D := by linarith
        right; left
        apply Prod.ext
        · apply mul_left_cancel₀ hDne
          rw [hx1, hα, hβD, hγ]; ring
        · apply mul_left_cancel₀ hDne
          rw [hx2, hα, hβD, hγ]; ring
    · have hβ : β = 0 := (mul_eq_zero.mp r1).resolve_left hα
      have hγ : γ = 0 := (mul_eq_zero.mp r3).resolve_right hα
      have hαD : α = D := by linarith
      left
      apply Prod.ext
      · apply mul_left_cancel₀ hDne
        rw [hx1, hαD, hβ, hγ]; ring
      · apply mul_left_cancel₀ hDne
        rw [hx2, hαD, hβ, hγ]; ring

/-- Fan condition for `x` w.r.t. the polygon `w0, b, L...`: positive fan triangles,
`x` left of every edge from `b` on, including the closing edge back to `w0`. -/
def fanP (w0 x : Pt) : Pt → List Pt → Prop
  | b, [] => 0 ≤ orient b w0 x
  | b, v :: L => 0 < orient w0 b v ∧ 0 ≤ orient b v x ∧ fanP w0 x v L

/-- Fan lemma (discrete intermediate value argument over fan triangles). -/
lemma fan (w0 x f : Pt) (ρ : ℝ) (h0 : sqd w0 f ≤ ρ) :
    ∀ (L : List Pt) (b v : Pt), 0 ≤ orient w0 b x → fanP w0 x b (v :: L) →
      sqd b f ≤ ρ → (∀ u ∈ v :: L, sqd u f ≤ ρ) →
      sqd x f ≤ ρ ∧ (sqd x f = ρ → x = w0 ∨ x = b ∨ x ∈ v :: L) := by
  intro L
  induction L with
  | nil =>
    intro b v hb hfan hbd hv
    simp only [fanP] at hfan
    obtain ⟨hpos, hbv, hclose⟩ := hfan
    have h := tri w0 b v x f ρ hpos hb hbv hclose h0 hbd (hv v (by simp))
    refine ⟨h.1, fun he => ?_⟩
    rcases h.2 he with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (by simp [h']))
  | cons v' L ih =>
    intro b v hb hfan hbd hv
    simp only [fanP] at hfan
    obtain ⟨hpos, hbv, hrest⟩ := hfan
    by_cases hc : 0 ≤ orient v w0 x
    · have h := tri w0 b v x f ρ hpos hb hbv hc h0 hbd (hv v (by simp))
      refine ⟨h.1, fun he => ?_⟩
      rcases h.2 he with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (by simp [h']))
    · have hv0 : 0 ≤ orient w0 v x := by rw [orient_swap]; linarith
      have h := ih v v' hv0 hrest (hv v (by simp)) (fun u hu => hv u (List.mem_cons_of_mem _ hu))
      refine ⟨h.1, fun he => ?_⟩
      rcases h.2 he with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr (by simp [h']))
      · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h'))

/-- An edge `a → b` on the zero line of a linear form `ℓ(x) = g·x + h`, with outward
normal anti-parallel to `g`: `ℓ(x) ≥ 0` puts `x` left of the edge. -/
lemma edge_of_con (a b x g : Pt) (h : ℝ)
    (hon : g.1 * a.1 + g.2 * a.2 + h = 0)
    (hpar : (-(b.2 - a.2)) * g.2 - (b.1 - a.1) * g.1 = 0)
    (hdot : 0 < (-(b.2 - a.2)) * g.1 + (b.1 - a.1) * g.2)
    (hx : 0 ≤ g.1 * x.1 + g.2 * x.2 + h) :
    0 ≤ orient a b x := by
  have key : (g.1 ^ 2 + g.2 ^ 2) * orient a b x
      = ((-(b.2 - a.2)) * g.1 + (b.1 - a.1) * g.2) * (g.1 * x.1 + g.2 * x.2 + h) := by
    have hh : h = -(g.1 * a.1 + g.2 * a.2) := by linarith
    rw [hh]
    unfold orient
    linear_combination (-(g.1 * (x.2 - a.2) - g.2 * (x.1 - a.1))) * hpar
  have hg : 0 < g.1 ^ 2 + g.2 ^ 2 := by
    by_contra hneg
    rw [not_lt] at hneg
    have hg1 : g.1 = 0 := by nlinarith [sq_nonneg g.1, sq_nonneg g.2]
    have hg2 : g.2 = 0 := by nlinarith [sq_nonneg g.1, sq_nonneg g.2]
    rw [hg1, hg2] at hdot
    simp at hdot
  by_contra hneg
  rw [not_le] at hneg
  have : (g.1 ^ 2 + g.2 ^ 2) * orient a b x < 0 := mul_neg_of_pos_of_neg hg hneg
  have : 0 ≤ ((-(b.2 - a.2)) * g.1 + (b.1 - a.1) * g.2) * (g.1 * x.1 + g.2 * x.2 + h) :=
    mul_nonneg hdot.le hx
  linarith

/-! ## Exact arithmetic in `ℚ(√d)` -/

/-- `⟨a, b⟩` represents `a + b √d`. -/
structure QD where
  a : ℚ
  b : ℚ

namespace QD

def add (x y : QD) : QD := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : QD) : QD := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : QD) : QD := ⟨-x.a, -x.b⟩
def mul (d : ℕ) (x y : QD) : QD := ⟨x.a * y.a + (d : ℚ) * (x.b * y.b), x.a * y.b + x.b * y.a⟩

/-- Real value `a + b √d`. -/
noncomputable def val (d : ℕ) (x : QD) : ℝ := (x.a : ℝ) + (x.b : ℝ) * Real.sqrt d

/-- Sound test for `0 < a + b √d` (for `0 < d`). -/
def pos (d : ℕ) (x : QD) : Bool :=
  if 0 ≤ x.a then
    (if 0 ≤ x.b then (decide (0 < x.a) || decide (0 < x.b))
     else decide ((d : ℚ) * (x.b * x.b) < x.a * x.a))
  else
    (if 0 < x.b then decide (x.a * x.a < (d : ℚ) * (x.b * x.b)) else false)

/-- Sound test for `0 ≤ a + b √d`. -/
def nonneg (d : ℕ) (x : QD) : Bool :=
  if 0 ≤ x.a then
    (if 0 ≤ x.b then true else decide ((d : ℚ) * (x.b * x.b) ≤ x.a * x.a))
  else
    (if 0 < x.b then decide (x.a * x.a ≤ (d : ℚ) * (x.b * x.b)) else false)

/-- Sound test for `a + b √d = 0`. -/
def isZero (x : QD) : Bool := decide (x.a = 0) && decide (x.b = 0)

variable {d : ℕ}

lemma val_add (x y : QD) : val d (add x y) = val d x + val d y := by
  simp only [val, add]; push_cast; ring

lemma val_sub (x y : QD) : val d (sub x y) = val d x - val d y := by
  simp only [val, sub]; push_cast; ring

lemma val_neg (x : QD) : val d (neg x) = - val d x := by
  simp only [val, neg]; push_cast; ring

lemma val_mul (x y : QD) : val d (mul d x y) = val d x * val d y := by
  simp only [val, mul]; push_cast
  have hs : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  linear_combination (-((x.b : ℝ) * y.b)) * hs

lemma val_mk (a b : ℚ) : val d ⟨a, b⟩ = (a : ℝ) + (b : ℝ) * Real.sqrt d := rfl

lemma pos_sound (hd : 0 < d) (x : QD) (h : pos d x = true) : 0 < val d x := by
  have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hs : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  unfold pos at h
  unfold val
  split_ifs at h with ha hb hb
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    have ha' : (0 : ℝ) ≤ x.a := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ x.b := by exact_mod_cast hb
    rcases h with h | h
    · have h' : (0 : ℝ) < x.a := by exact_mod_cast h
      nlinarith [mul_nonneg hb' hs0.le]
    · have h' : (0 : ℝ) < x.b := by exact_mod_cast h
      nlinarith [mul_pos h' hs0]
  · simp only [decide_eq_true_eq] at h
    have h' : (d : ℝ) * ((x.b : ℝ) * x.b) < (x.a : ℝ) * x.a := by exact_mod_cast h
    have ha' : (0 : ℝ) ≤ x.a := by exact_mod_cast ha
    have hb' : (x.b : ℝ) < 0 := by rw [not_le] at hb; exact_mod_cast hb
    by_contra hneg
    rw [not_lt] at hneg
    have k1 : 0 ≤ -((x.b : ℝ) * Real.sqrt d) - x.a := by linarith
    have k2 : 0 ≤ -((x.b : ℝ) * Real.sqrt d) + x.a := by
      nlinarith [mul_pos (neg_pos.mpr hb') hs0]
    have k3 := mul_nonneg k1 k2
    have k4 : (-((x.b : ℝ) * Real.sqrt d)) * (-((x.b : ℝ) * Real.sqrt d))
        = (d : ℝ) * ((x.b : ℝ) * x.b) := by
      have : (-((x.b : ℝ) * Real.sqrt d)) * (-((x.b : ℝ) * Real.sqrt d))
          = ((x.b : ℝ) * x.b) * (Real.sqrt d * Real.sqrt d) := by ring
      rw [this, hs]; ring
    nlinarith
  · simp only [decide_eq_true_eq] at h
    have h' : (x.a : ℝ) * x.a < (d : ℝ) * ((x.b : ℝ) * x.b) := by exact_mod_cast h
    have ha' : (x.a : ℝ) < 0 := by rw [not_le] at ha; exact_mod_cast ha
    have hb' : (0 : ℝ) < x.b := by exact_mod_cast hb
    by_contra hneg
    rw [not_lt] at hneg
    have k1 : 0 ≤ -(x.a : ℝ) - (x.b : ℝ) * Real.sqrt d := by linarith
    have k2 : 0 ≤ -(x.a : ℝ) + (x.b : ℝ) * Real.sqrt d := by
      nlinarith [mul_pos hb' hs0]
    have k3 := mul_nonneg k1 k2
    have k4 : ((x.b : ℝ) * Real.sqrt d) * ((x.b : ℝ) * Real.sqrt d)
        = (d : ℝ) * ((x.b : ℝ) * x.b) := by
      have : ((x.b : ℝ) * Real.sqrt d) * ((x.b : ℝ) * Real.sqrt d)
          = ((x.b : ℝ) * x.b) * (Real.sqrt d * Real.sqrt d) := by ring
      rw [this, hs]; ring
    nlinarith

lemma nonneg_sound (hd : 0 < d) (x : QD) (h : nonneg d x = true) : 0 ≤ val d x := by
  have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hs : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  unfold nonneg at h
  unfold val
  split_ifs at h with ha hb hb
  · have ha' : (0 : ℝ) ≤ x.a := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ x.b := by exact_mod_cast hb
    nlinarith [mul_nonneg hb' hs0.le]
  · simp only [decide_eq_true_eq] at h
    have h' : (d : ℝ) * ((x.b : ℝ) * x.b) ≤ (x.a : ℝ) * x.a := by exact_mod_cast h
    have ha' : (0 : ℝ) ≤ x.a := by exact_mod_cast ha
    have hb' : (x.b : ℝ) < 0 := by rw [not_le] at hb; exact_mod_cast hb
    by_contra hneg
    rw [not_le] at hneg
    have k1 : 0 < -((x.b : ℝ) * Real.sqrt d) - x.a := by linarith
    have k2 : 0 < -((x.b : ℝ) * Real.sqrt d) + x.a := by
      nlinarith [mul_pos (neg_pos.mpr hb') hs0]
    have k3 := mul_pos k1 k2
    have k4 : (-((x.b : ℝ) * Real.sqrt d)) * (-((x.b : ℝ) * Real.sqrt d))
        = (d : ℝ) * ((x.b : ℝ) * x.b) := by
      have : (-((x.b : ℝ) * Real.sqrt d)) * (-((x.b : ℝ) * Real.sqrt d))
          = ((x.b : ℝ) * x.b) * (Real.sqrt d * Real.sqrt d) := by ring
      rw [this, hs]; ring
    nlinarith
  · simp only [decide_eq_true_eq] at h
    have h' : (x.a : ℝ) * x.a ≤ (d : ℝ) * ((x.b : ℝ) * x.b) := by exact_mod_cast h
    have ha' : (x.a : ℝ) < 0 := by rw [not_le] at ha; exact_mod_cast ha
    have hb' : (0 : ℝ) < x.b := by exact_mod_cast hb
    by_contra hneg
    rw [not_le] at hneg
    have k1 : 0 < -(x.a : ℝ) - (x.b : ℝ) * Real.sqrt d := by linarith
    have k2 : 0 < -(x.a : ℝ) + (x.b : ℝ) * Real.sqrt d := by
      nlinarith [mul_pos hb' hs0]
    have k3 := mul_pos k1 k2
    have k4 : ((x.b : ℝ) * Real.sqrt d) * ((x.b : ℝ) * Real.sqrt d)
        = (d : ℝ) * ((x.b : ℝ) * x.b) := by
      have : ((x.b : ℝ) * Real.sqrt d) * ((x.b : ℝ) * Real.sqrt d)
          = ((x.b : ℝ) * x.b) * (Real.sqrt d * Real.sqrt d) := by ring
      rw [this, hs]; ring
    nlinarith

lemma isZero_sound (x : QD) (h : isZero x = true) : val d x = 0 := by
  simp only [isZero, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [val, h.1, h.2]

end QD

open QD

/-- Exact points: pairs of `ℚ(√d)` numbers. -/
abbrev QP := QD × QD

/-- The zero point. -/
def qp0 : QP := (⟨0, 0⟩, ⟨0, 0⟩)

/-- Real value of an exact point. -/
noncomputable def pv (d : ℕ) (p : QP) : Pt := (val d p.1, val d p.2)

def qorient (d : ℕ) (a b c : QP) : QD :=
  sub (mul d (sub b.1 a.1) (sub c.2 a.2)) (mul d (sub b.2 a.2) (sub c.1 a.1))

def qsqd (d : ℕ) (u v : QP) : QD :=
  add (mul d (sub u.1 v.1) (sub u.1 v.1)) (mul d (sub u.2 v.2) (sub u.2 v.2))

/-- `(w - f) · u`. -/
def qdotd (d : ℕ) (w f u : QP) : QD :=
  add (mul d (sub w.1 f.1) u.1) (mul d (sub w.2 f.2) u.2)

lemma val_qorient (d : ℕ) (a b c : QP) :
    val d (qorient d a b c) = orient (pv d a) (pv d b) (pv d c) := by
  simp only [qorient, val_sub, val_mul, orient, pv]

lemma val_qsqd (d : ℕ) (u v : QP) : val d (qsqd d u v) = sqd (pv d u) (pv d v) := by
  simp only [qsqd, val_add, val_sub, val_mul, sqd, pv]; ring

lemma val_qdotd (d : ℕ) (w f u : QP) :
    val d (qdotd d w f u) = ((pv d w).1 - (pv d f).1) * (pv d u).1
      + ((pv d w).2 - (pv d f).2) * (pv d u).2 := by
  simp only [qdotd, val_add, val_sub, val_mul, pv]

/-! ## Certificates -/

/-- Real center number `j` of the exact center list `cs`. -/
noncomputable def cen (d : ℕ) (cs : List QP) (j : ℕ) : Pt := pv d (cs.getD j qp0)

/-- Constraint `c` of the cell of center `i`, as a linear form `g·x + h ≥ 0`:
`0,1,2,3` are the sides `x ≥ 0`, `x ≤ 1`, `y ≥ 0`, `y ≤ 1` of `Q`, and `j + 4` is
`sqd x (F j) - sqd x (F i) ≥ 0`. -/
def con (d : ℕ) (cs : List QP) (i : ℕ) : ℕ → QP × QD
  | 0 => ((⟨1, 0⟩, ⟨0, 0⟩), ⟨0, 0⟩)
  | 1 => ((⟨-1, 0⟩, ⟨0, 0⟩), ⟨1, 0⟩)
  | 2 => ((⟨0, 0⟩, ⟨1, 0⟩), ⟨0, 0⟩)
  | 3 => ((⟨0, 0⟩, ⟨-1, 0⟩), ⟨1, 0⟩)
  | j + 4 =>
    ((mul d ⟨2, 0⟩ (sub (cs.getD i qp0).1 (cs.getD j qp0).1),
      mul d ⟨2, 0⟩ (sub (cs.getD i qp0).2 (cs.getD j qp0).2)),
     sub (add (mul d (cs.getD j qp0).1 (cs.getD j qp0).1) (mul d (cs.getD j qp0).2 (cs.getD j qp0).2))
       (add (mul d (cs.getD i qp0).1 (cs.getD i qp0).1) (mul d (cs.getD i qp0).2 (cs.getD i qp0).2)))

/-- `x` is in the closed Voronoi region of center `i` among the first `np` centers. -/
def Near (d : ℕ) (cs : List QP) (np i : ℕ) (x : Pt) : Prop :=
  ∀ j < np, sqd x (cen d cs i) ≤ sqd x (cen d cs j)

lemma con_nonneg (d : ℕ) (cs : List QP) (np i c : ℕ) (hc : c < 4 + np) (x : Pt)
    (hx : x ∈ Q) (hn : Near d cs np i x) :
    0 ≤ val d (con d cs i c).1.1 * x.1 + val d (con d cs i c).1.2 * x.2
      + val d (con d cs i c).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  match c, hc with
  | 0, _ => simp [con, val]; exact h1
  | 1, _ => simp [con, val]; linarith
  | 2, _ => simp [con, val]; exact h3
  | 3, _ => simp [con, val]; linarith
  | j + 4, hj =>
    have hj' : j < np := by omega
    have := hn j hj'
    simp only [con, val_mul, val_sub, val_add]
    simp only [cen, sqd, pv] at this
    have h2v : val d (⟨2, 0⟩ : QD) = 2 := by simp [val]
    rw [h2v]
    nlinarith [this]

/-- One polygon vertex: exact position, constraint tag of the edge leaving it,
and the improving center used if the vertex is at distance exactly `R`. -/
structure VE where
  w : QP
  tag : ℕ
  imp : ℕ

/-- Exact edge check: the edge `a → b` lies on the zero line of constraint `c`,
with the polygon on the nonnegative side. -/
def edgeOK (d : ℕ) (cs : List QP) (np i c : ℕ) (a b : QP) : Bool :=
  decide (c < 4 + np) &&
  isZero (add (add (mul d (con d cs i c).1.1 a.1) (mul d (con d cs i c).1.2 a.2)) (con d cs i c).2) &&
  isZero (sub (mul d (neg (sub b.2 a.2)) (con d cs i c).1.2) (mul d (sub b.1 a.1) (con d cs i c).1.1)) &&
  pos d (add (mul d (neg (sub b.2 a.2)) (con d cs i c).1.1) (mul d (sub b.1 a.1) (con d cs i c).1.2))

lemma edgeOK_sound (d : ℕ) (hd : 0 < d) (cs : List QP) (np i c : ℕ) (a b : QP)
    (h : edgeOK d cs np i c a b = true) (x : Pt) (hx : x ∈ Q) (hn : Near d cs np i x) :
    0 ≤ orient (pv d a) (pv d b) x := by
  simp only [edgeOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, h1⟩, h2⟩, h3⟩ := h
  have e1 := isZero_sound (d := d) _ h1
  have e2 := isZero_sound (d := d) _ h2
  have e3 := pos_sound hd _ h3
  simp only [val_add, val_sub, val_mul, val_neg] at e1 e2 e3
  exact edge_of_con (pv d a) (pv d b) x (val d (con d cs i c).1.1, val d (con d cs i c).1.2)
    (val d (con d cs i c).2) e1 (by simpa [pv] using e2) (by simpa [pv] using e3)
    (con_nonneg d cs np i c hc x hx hn)

/-- Exact fan check (mirrors `fanP`). -/
def fanQ (d : ℕ) (cs : List QP) (np i : ℕ) (w0 : QP) : VE → List VE → Bool
  | b, [] => edgeOK d cs np i b.tag b.w w0
  | b, v :: L => pos d (qorient d w0 b.w v.w) && edgeOK d cs np i b.tag b.w v.w &&
      fanQ d cs np i w0 v L

lemma fanQ_sound (d : ℕ) (hd : 0 < d) (cs : List QP) (np i : ℕ) (w0 : QP) (x : Pt)
    (hx : x ∈ Q) (hn : Near d cs np i x) :
    ∀ (L : List VE) (b : VE), fanQ d cs np i w0 b L = true →
      fanP (pv d w0) x (pv d b.w) (L.map (fun e => pv d e.w)) := by
  intro L
  induction L with
  | nil =>
    intro b h
    simp only [fanQ] at h
    simp only [List.map_nil, fanP]
    exact edgeOK_sound d hd cs np i _ _ _ h x hx hn
  | cons v L ih =>
    intro b h
    simp only [fanQ, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [List.map_cons, fanP]
    refine ⟨?_, edgeOK_sound d hd cs np i _ _ _ h2 x hx hn, ih v h3⟩
    rw [← val_qorient]; exact pos_sound hd _ h1

/-- Exact vertex check: within `R` of the owner, and either strictly inside or improved
by center `e.imp` (within `R`, moving towards the vertex). -/
def vertOK (d : ℕ) (cs us : List QP) (np i : ℕ) (R2 : QD) (e : VE) : Bool :=
  nonneg d (sub R2 (qsqd d e.w (cs.getD i qp0))) &&
  (pos d (sub R2 (qsqd d e.w (cs.getD i qp0))) ||
    (decide (e.imp < np) && nonneg d (sub R2 (qsqd d e.w (cs.getD e.imp qp0))) &&
      pos d (qdotd d e.w (cs.getD e.imp qp0) (us.getD e.imp qp0))))

/-- Exact cell check for the polygon of center `i`. -/
def cellOK (d : ℕ) (cs us : List QP) (np i : ℕ) (R2 : QD) : List VE → Bool
  | e0 :: e1 :: e2 :: L =>
    edgeOK d cs np i e0.tag e0.w e1.w && fanQ d cs np i e0.w e1 (e2 :: L) &&
      (e0 :: e1 :: e2 :: L).all (vertOK d cs us np i R2)
  | _ => false

lemma cellOK_sound (d : ℕ) (hd : 0 < d) (cs us : List QP) (np i : ℕ) (R2 : QD)
    (cell : List VE) (h : cellOK d cs us np i R2 cell = true) (x : Pt) (hx : x ∈ Q)
    (hn : Near d cs np i x) :
    sqd x (cen d cs i) ≤ val d R2 ∧
      (sqd x (cen d cs i) = val d R2 →
        ∃ e ∈ cell, x = pv d e.w ∧ vertOK d cs us np i R2 e = true) := by
  match cell, h with
  | e0 :: e1 :: e2 :: L, h =>
    simp only [cellOK, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hdist : ∀ e ∈ e0 :: e1 :: e2 :: L, sqd (pv d e.w) (cen d cs i) ≤ val d R2 := by
      intro e he
      have := h3 e he
      simp only [vertOK, Bool.and_eq_true] at this
      have k := nonneg_sound hd _ this.1
      rw [val_sub, val_qsqd] at k
      unfold cen; linarith
    have hfan := fanQ_sound d hd cs np i e0.w x hx hn (e2 :: L) e1 h2
    simp only [List.map_cons] at hfan
    have hres := fan (pv d e0.w) x (cen d cs i) (val d R2) (hdist e0 (by simp))
      (L.map (fun e => pv d e.w)) (pv d e1.w) (pv d e2.w)
      (edgeOK_sound d hd cs np i _ _ _ h1 x hx hn) hfan (hdist e1 (by simp))
      (by
        intro u hu
        simp only [List.mem_cons, List.mem_map] at hu
        rcases hu with hu | ⟨e, he, rfl⟩
        · rw [hu]; exact hdist e2 (by simp)
        · exact hdist e (by simp [he]))
    refine ⟨hres.1, fun he => ?_⟩
    rcases hres.2 he with h' | h' | h'
    · exact ⟨e0, by simp, h', h3 e0 (by simp)⟩
    · exact ⟨e1, by simp, h', h3 e1 (by simp)⟩
    · simp only [List.mem_cons, List.mem_map] at h'
      rcases h' with h' | ⟨e, he', rfl⟩
      · exact ⟨e2, by simp, h', h3 e2 (by simp)⟩
      · exact ⟨e, by simp [he'], rfl, h3 e (by simp [he'])⟩

/-- Exact coordinate check: strictly inside `[0,1]`, or on a side with a direction
component that does not leave the interval. -/
def coordOK (d : ℕ) (c u : QD) : Bool :=
  (pos d c && pos d (sub ⟨1, 0⟩ c)) || (isZero c && nonneg d u) ||
    (isZero (sub ⟨1, 0⟩ c) && nonneg d (neg u))

/-- A full candidate certificate. -/
structure Cert where
  d : ℕ
  np : ℕ
  cs : List QP
  us : List QP
  R : QD
  cells : List (List VE)
  x0 : QP

/-- The exact check of a certificate. -/
def Cert.ok (C : Cert) : Bool :=
  decide (0 < C.d) && decide (0 < C.np) && pos C.d C.R &&
  (List.range C.np).all (fun i =>
    coordOK C.d (C.cs.getD i qp0).1 (C.us.getD i qp0).1 &&
    coordOK C.d (C.cs.getD i qp0).2 (C.us.getD i qp0).2) &&
  (List.range C.np).all (fun i =>
    cellOK C.d C.cs C.us C.np i (mul C.d C.R C.R) (C.cells.getD i [])) &&
  (nonneg C.d C.x0.1 && nonneg C.d (sub ⟨1, 0⟩ C.x0.1) &&
    nonneg C.d C.x0.2 && nonneg C.d (sub ⟨1, 0⟩ C.x0.2)) &&
  (List.range C.np).all (fun j =>
    nonneg C.d (sub (qsqd C.d C.x0 (C.cs.getD j qp0)) (mul C.d C.R C.R)))

lemma coordOK_sound {d : ℕ} (hd : 0 < d) (c u : QD) (h : coordOK d c u = true) :
    (0 < val d c ∧ val d c < 1) ∨ (val d c = 0 ∧ 0 ≤ val d u) ∨ (val d c = 1 ∧ val d u ≤ 0) := by
  have h1v : val d (⟨1, 0⟩ : QD) = 1 := by simp [val]
  simp only [coordOK, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · have k1 := pos_sound hd _ h1
    have k2 := pos_sound hd _ h2
    rw [val_sub, h1v] at k2
    exact Or.inl ⟨k1, by linarith⟩
  · exact Or.inr (Or.inl ⟨isZero_sound _ h1, nonneg_sound hd _ h2⟩)
  · have k1 := isZero_sound (d := d) _ h1
    have k2 := nonneg_sound hd _ h2
    rw [val_sub, h1v] at k1
    rw [val_neg] at k2
    exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

/-! ## Perturbation lemmas -/

/-- Center `f` moved by `t` along `u`. -/
def mv (f u : Pt) (t : ℝ) : Pt := (f.1 + t * u.1, f.2 + t * u.2)

lemma ev_strict (x f u : Pt) (ρ : ℝ) (h : sqd x f < ρ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), sqd x (mv f u t) < ρ := by
  have hc : Continuous (fun t : ℝ => sqd x (mv f u t)) := by
    unfold sqd mv; fun_prop
  have h0 : sqd x (mv f u 0) = sqd x f := by
    simp [mv]
  have ht := hc.tendsto 0
  rw [h0] at ht
  exact nhdsWithin_le_nhds (ht.eventually_lt_const h)

lemma ev_dot (x f u : Pt) (ρ : ℝ) (h : sqd x f ≤ ρ)
    (hd : 0 < (x.1 - f.1) * u.1 + (x.2 - f.2) * u.2) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), sqd x (mv f u t) < ρ := by
  have hu : 0 < u.1 ^ 2 + u.2 ^ 2 + 1 := by positivity
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) <
      2 * ((x.1 - f.1) * u.1 + (x.2 - f.2) * u.2) / (u.1 ^ 2 + u.2 ^ 2 + 1) by positivity)]
    with t ht
  have ht2 : t * (u.1 ^ 2 + u.2 ^ 2 + 1) < 2 * ((x.1 - f.1) * u.1 + (x.2 - f.2) * u.2) :=
    (lt_div_iff₀ hu).mp ht.2
  have key : sqd x (mv f u t) = sqd x f
      - t * (2 * ((x.1 - f.1) * u.1 + (x.2 - f.2) * u.2) - t * (u.1 ^ 2 + u.2 ^ 2)) := by
    simp only [sqd, mv]; ring
  have : 0 < t * (2 * ((x.1 - f.1) * u.1 + (x.2 - f.2) * u.2) - t * (u.1 ^ 2 + u.2 ^ 2)) :=
    mul_pos ht.1 (by nlinarith [ht.1])
  linarith

lemma ev_coord (c u : ℝ) (h : (0 < c ∧ c < 1) ∨ (c = 0 ∧ 0 ≤ u) ∨ (c = 1 ∧ u ≤ 0)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ c + t * u ∧ c + t * u ≤ 1 := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, hu⟩ | ⟨h0, hu⟩
  · have hc : Continuous (fun t : ℝ => c + t * u) := by fun_prop
    have ht := hc.tendsto 0
    have h00 : c + 0 * u = c := by ring
    rw [h00] at ht
    filter_upwards [nhdsWithin_le_nhds (ht.eventually_const_lt h0),
      nhdsWithin_le_nhds (ht.eventually_lt_const h1)] with t a b
    exact ⟨a.le, b.le⟩
  · subst h0
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (u + 1) by
      have : 0 < u + 1 := by linarith
      positivity)] with t ht
    have ht2 : t * (u + 1) < 1 := (lt_div_iff₀ (by linarith)).mp ht.2
    constructor <;> nlinarith [ht.1]
  · subst h0
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (-u + 1) by
      have : 0 < -u + 1 := by linarith
      positivity)] with t ht
    have ht2 : t * (-u + 1) < 1 := (lt_div_iff₀ (by linarith)).mp ht.2
    constructor <;> nlinarith [ht.1]

/-- A finite set with every point strictly improved by centers in `Q` has a strictly
smaller p-center radius. -/
lemma rho_lt_of (p : ℕ) (V : Finset Pt) (G : Fin p → Pt) (R : ℝ) (hR : 0 < R)
    (hG : ∀ i, G i ∈ Q) (hV : ∀ v ∈ V, ∃ i, sqd v (G i) < R ^ 2) :
    rho p (V : Set Pt) < R := by
  have hev : ∀ᶠ s in 𝓝[<] R, ∀ v ∈ V, ∃ i, sqd v (G i) ≤ s ^ 2 := by
    rw [eventually_all_finset]
    intro v hv
    obtain ⟨i, hi⟩ := hV v hv
    have hc : Continuous (fun s : ℝ => s ^ 2) := by fun_prop
    have ht := hc.tendsto R
    have e1 : ∀ᶠ s in 𝓝 R, sqd v (G i) < s ^ 2 := ht.eventually_const_lt hi
    have e2 : ∀ᶠ s in 𝓝[<] R, sqd v (G i) < s ^ 2 := nhdsWithin_le_nhds e1
    exact e2.mono (fun s hs => ⟨i, hs.le⟩)
  have hI : ∀ᶠ s in 𝓝[<] R, s ∈ Ioo 0 R := Ioo_mem_nhdsLT hR
  obtain ⟨s, hs1, hs2⟩ := (hev.and hI).exists
  have hmem : s ∈ Feas p (V : Set Pt) :=
    ⟨G, hG, hs2.1.le, fun v hv => hs1 v (Finset.mem_coe.mp hv)⟩
  have hbdd : BddBelow (Feas p (V : Set Pt)) := by
    refine ⟨0, fun r hr => ?_⟩
    obtain ⟨_, _, hr0, _⟩ := hr
    exact hr0
  exact lt_of_le_of_lt (csInf_le hbdd hmem) hs2.2

/-! ## Soundness of a passing certificate -/

namespace Cert

/-- Real centers. -/
noncomputable def F (C : Cert) : Fin C.np → Pt := fun i => cen C.d C.cs i

/-- Real improvement directions. -/
noncomputable def U (C : Cert) : Fin C.np → Pt := fun i => pv C.d (C.us.getD i qp0)

/-- Real radius. -/
noncomputable def Rv (C : Cert) : ℝ := val C.d C.R

lemma ok_parts (C : Cert) (h : C.ok = true) :
    0 < C.d ∧ 0 < C.np ∧ pos C.d C.R = true ∧
    (∀ i < C.np, coordOK C.d (C.cs.getD i qp0).1 (C.us.getD i qp0).1 = true ∧
      coordOK C.d (C.cs.getD i qp0).2 (C.us.getD i qp0).2 = true) ∧
    (∀ i < C.np, cellOK C.d C.cs C.us C.np i (mul C.d C.R C.R) (C.cells.getD i []) = true) ∧
    (nonneg C.d C.x0.1 = true ∧ nonneg C.d (sub ⟨1, 0⟩ C.x0.1) = true ∧
      nonneg C.d C.x0.2 = true ∧ nonneg C.d (sub ⟨1, 0⟩ C.x0.2) = true) ∧
    (∀ j < C.np, nonneg C.d (sub (qsqd C.d C.x0 (C.cs.getD j qp0)) (mul C.d C.R C.R)) = true) := by
  simp only [Cert.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hd, hnp⟩, hR⟩, hco⟩, hce⟩, ⟨⟨⟨x1, x2⟩, x3⟩, x4⟩⟩, hx0⟩ := h
  exact ⟨hd, hnp, hR, hco, hce, ⟨x1, x2, x3, x4⟩, hx0⟩

lemma Rpos (C : Cert) (h : C.ok = true) : 0 < C.Rv :=
  pos_sound (C.ok_parts h).1 _ (C.ok_parts h).2.2.1

lemma R2_eq (C : Cert) : val C.d (mul C.d C.R C.R) = C.Rv ^ 2 := by
  rw [val_mul]; unfold Rv; ring

lemma exists_near (C : Cert) (hnp : 0 < C.np) (x : Pt) :
    ∃ i : Fin C.np, Near C.d C.cs C.np i x := by
  have : Nonempty (Fin C.np) := ⟨⟨0, hnp⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin C.np => sqd x (cen C.d C.cs i)) Finset.univ_nonempty
  exact ⟨i, fun j hj => hi ⟨j, hj⟩ (Finset.mem_univ _)⟩

lemma cover_at (C : Cert) (h : C.ok = true) (x : Pt) (hx : x ∈ Q) :
    ∃ i : Fin C.np, sqd x (C.F i) ≤ C.Rv ^ 2 ∧
      (sqd x (C.F i) = C.Rv ^ 2 → ∃ e ∈ C.cells.getD i [], x = pv C.d e.w ∧
        vertOK C.d C.cs C.us C.np i (mul C.d C.R C.R) e = true) := by
  obtain ⟨hd, hnp, -, -, hce, -, -⟩ := C.ok_parts h
  obtain ⟨i, hi⟩ := C.exists_near hnp x
  have hc := cellOK_sound C.d hd C.cs C.us C.np i (mul C.d C.R C.R) _ (hce i i.2) x hx hi
  rw [C.R2_eq] at hc
  exact ⟨i, hc.1, hc.2⟩

lemma centers_mem (C : Cert) (h : C.ok = true) (i : Fin C.np) : C.F i ∈ Q := by
  obtain ⟨hd, -, -, hco, -, -, -⟩ := C.ok_parts h
  have h1 := coordOK_sound hd _ _ (hco i i.2).1
  have h2 := coordOK_sound hd _ _ (hco i i.2).2
  have k1 : 0 ≤ (C.F i).1 ∧ (C.F i).1 ≤ 1 := by
    show 0 ≤ val C.d (C.cs.getD i qp0).1 ∧ val C.d (C.cs.getD i qp0).1 ≤ 1
    rcases h1 with ⟨a, b⟩ | ⟨a, _⟩ | ⟨a, _⟩
    · exact ⟨a.le, b.le⟩
    · rw [a]; norm_num
    · rw [a]; norm_num
  have k2 : 0 ≤ (C.F i).2 ∧ (C.F i).2 ≤ 1 := by
    show 0 ≤ val C.d (C.cs.getD i qp0).2 ∧ val C.d (C.cs.getD i qp0).2 ≤ 1
    rcases h2 with ⟨a, b⟩ | ⟨a, _⟩ | ⟨a, _⟩
    · exact ⟨a.le, b.le⟩
    · rw [a]; norm_num
    · rw [a]; norm_num
  exact ⟨k1.1, k1.2, k2.1, k2.2⟩

lemma centers_ev (C : Cert) (h : C.ok = true) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : Fin C.np, mv (C.F i) (C.U i) t ∈ Q := by
  obtain ⟨hd, -, -, hco, -, -, -⟩ := C.ok_parts h
  rw [eventually_all]
  intro i
  have h1 := coordOK_sound hd _ _ (hco i i.2).1
  have h2 := coordOK_sound hd _ _ (hco i i.2).2
  filter_upwards [ev_coord _ _ h1, ev_coord _ _ h2] with t a b
  exact ⟨a.1, a.2, b.1, b.2⟩

lemma point_improve (C : Cert) (h : C.ok = true) (x : Pt) (hx : x ∈ Q) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ i : Fin C.np, sqd x (mv (C.F i) (C.U i) t) < C.Rv ^ 2 := by
  obtain ⟨hd, -, -, -, -, -, -⟩ := C.ok_parts h
  obtain ⟨i, hle, heq⟩ := C.cover_at h x hx
  rcases hle.lt_or_eq with hlt | hq
  · exact (ev_strict x (C.F i) (C.U i) _ hlt).mono (fun t ht => ⟨i, ht⟩)
  · obtain ⟨e, -, rfl, hv⟩ := heq hq
    simp only [vertOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
    rcases hv.2 with hp | ⟨⟨hj, hjd⟩, hjdot⟩
    · exfalso
      have k := pos_sound hd _ hp
      rw [val_sub, val_qsqd, C.R2_eq] at k
      have : sqd (pv C.d e.w) (C.F i) = sqd (pv C.d e.w) (pv C.d (C.cs.getD i qp0)) := rfl
      linarith
    · have k1 := nonneg_sound hd _ hjd
      rw [val_sub, val_qsqd, C.R2_eq] at k1
      have k2 := pos_sound hd _ hjdot
      rw [val_qdotd] at k2
      exact (ev_dot (pv C.d e.w) (C.F ⟨e.imp, hj⟩) (C.U ⟨e.imp, hj⟩) _
        (by show sqd _ (pv C.d (C.cs.getD e.imp qp0)) ≤ _; linarith) k2).mono
        (fun t ht => ⟨⟨e.imp, hj⟩, ht⟩)

/-- **T1** for a passing certificate. -/
theorem T1 (C : Cert) (h : C.ok = true) :
    (∀ i, C.F i ∈ Q) ∧ IsLeast {r : ℝ | Cover Q C.F r} C.Rv := by
  refine ⟨C.centers_mem h, ⟨⟨(C.Rpos h).le, fun x hx => ?_⟩, fun r hr => ?_⟩⟩
  · obtain ⟨i, hi, -⟩ := C.cover_at h x hx
    exact ⟨i, hi⟩
  · obtain ⟨hd, -, -, -, -, ⟨x1, x2, x3, x4⟩, hx0⟩ := C.ok_parts h
    have h1v : val C.d (⟨1, 0⟩ : QD) = 1 := by simp [val]
    have k1 := nonneg_sound hd _ x1
    have k2 := nonneg_sound hd _ x2
    have k3 := nonneg_sound hd _ x3
    have k4 := nonneg_sound hd _ x4
    rw [val_sub, h1v] at k2 k4
    have hx0Q : pv C.d C.x0 ∈ Q := ⟨k1, by simp only [pv]; linarith, k3, by simp only [pv]; linarith⟩
    obtain ⟨hr0, hcov⟩ := hr
    obtain ⟨i, hi⟩ := hcov _ hx0Q
    have k := nonneg_sound hd _ (hx0 i i.2)
    rw [val_sub, val_qsqd, C.R2_eq] at k
    have hRr : C.Rv ^ 2 ≤ r ^ 2 := by
      have : sqd (pv C.d C.x0) (C.F i) = sqd (pv C.d C.x0) (pv C.d (C.cs.getD i qp0)) := rfl
      linarith
    have hR := C.Rpos h
    nlinarith

/-- Upper bound on the area p-center radius. -/
theorem ub (C : Cert) (h : C.ok = true) : rho C.np Q ≤ C.Rv := by
  have hmem : C.Rv ∈ Feas C.np Q := ⟨C.F, (C.T1 h).1, (C.T1 h).2.1⟩
  have hbdd : BddBelow (Feas C.np Q) := by
    refine ⟨0, fun r hr => ?_⟩
    obtain ⟨_, _, hr0, _⟩ := hr
    exact hr0
  exact csInf_le hbdd hmem

/-- **T2** for a passing certificate. -/
theorem T2 (C : Cert) (h : C.ok = true) (V : Finset Pt) (hV : ∀ v ∈ V, v ∈ Q) :
    rho C.np (V : Set Pt) < C.Rv := by
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v ∈ V, ∃ i : Fin C.np,
      sqd v (mv (C.F i) (C.U i) t) < C.Rv ^ 2 :=
    (eventually_all_finset V).2 (fun v hv => C.point_improve h v (hV v hv))
  obtain ⟨t, ht1, ht2⟩ := (h1.and (C.centers_ev h)).exists
  exact rho_lt_of C.np V _ C.Rv (C.Rpos h) ht2 ht1

/-- **T3** for a passing certificate. -/
theorem T3 (C : Cert) (h : C.ok = true) (hQ : rho C.np Q = C.Rv) (V : Finset Pt)
    (hV : ∀ v ∈ V, v ∈ Q) : rho C.np (V : Set Pt) < rho C.np Q := by
  rw [hQ]; exact C.T2 h V hV

end Cert

end QH

/-! ===== part `DataP10.lean.part` (sha256 dda1f484836f82b1...) ===== -/

namespace QH

/-! ## p = 10: candidate `stagger_3_3` (handoff `p010/candidate_0.json`), d = 3 -/

/-- Certificate for p = 10 (generated by `generators/emit.py`; untrusted, re-checked
by `decide +kernel`). -/
def cert10 : Cert where
  d := 3
  np := 10
  cs := [(⟨1/6, 0⟩, ⟨1/3, -1/9⟩),
    (⟨1/2, 0⟩, ⟨1/3, -1/9⟩),
    (⟨5/6, 0⟩, ⟨1/3, -1/9⟩),
    (⟨0, 0⟩, ⟨1/2, 0⟩),
    (⟨1/3, 0⟩, ⟨1/2, 0⟩),
    (⟨2/3, 0⟩, ⟨1/2, 0⟩),
    (⟨1, 0⟩, ⟨1/2, 0⟩),
    (⟨1/6, 0⟩, ⟨2/3, 1/9⟩),
    (⟨1/2, 0⟩, ⟨2/3, 1/9⟩),
    (⟨5/6, 0⟩, ⟨2/3, 1/9⟩)]
  us := [(⟨-1/6, -1/9⟩, ⟨1/6, 0⟩),
    (⟨-1/6, -1/9⟩, ⟨1/6, 0⟩),
    (⟨0, 0⟩, ⟨-1/3, 0⟩),
    (⟨1/6, 1/9⟩, ⟨1/6, 0⟩),
    (⟨-1/6, -1/9⟩, ⟨1/6, 0⟩),
    (⟨-1/6, -1/9⟩, ⟨-1/6, 0⟩),
    (⟨-1/6, -1/9⟩, ⟨-1/6, 0⟩),
    (⟨0, 0⟩, ⟨1/3, 0⟩),
    (⟨1/6, 1/9⟩, ⟨-1/6, 0⟩),
    (⟨1/6, 1/9⟩, ⟨-1/6, 0⟩)]
  R := ⟨-1/6, 2/9⟩
  cells := [
    [⟨(⟨1/6, 0⟩, ⟨1/6, 1/9⟩), 7, 0⟩, ⟨(⟨0, 0⟩, ⟨2/3, -2/9⟩), 0, 0⟩, ⟨(⟨0, 0⟩, ⟨0, 0⟩), 2, 0⟩, ⟨(⟨1/3, 0⟩, ⟨0, 0⟩), 5, 1⟩, ⟨(⟨1/3, 0⟩, ⟨2/3, -2/9⟩), 8, 1⟩],
    [⟨(⟨1/2, 0⟩, ⟨1/6, 1/9⟩), 8, 5⟩, ⟨(⟨1/3, 0⟩, ⟨2/3, -2/9⟩), 4, 1⟩, ⟨(⟨1/3, 0⟩, ⟨0, 0⟩), 2, 1⟩, ⟨(⟨2/3, 0⟩, ⟨0, 0⟩), 6, 2⟩, ⟨(⟨2/3, 0⟩, ⟨2/3, -2/9⟩), 9, 5⟩],
    [⟨(⟨5/6, 0⟩, ⟨1/6, 1/9⟩), 9, 6⟩, ⟨(⟨2/3, 0⟩, ⟨2/3, -2/9⟩), 5, 5⟩, ⟨(⟨2/3, 0⟩, ⟨0, 0⟩), 2, 2⟩, ⟨(⟨1, 0⟩, ⟨0, 0⟩), 1, 2⟩, ⟨(⟨1, 0⟩, ⟨2/3, -2/9⟩), 10, 6⟩],
    [⟨(⟨0, 0⟩, ⟨1/3, 2/9⟩), 0, 3⟩, ⟨(⟨0, 0⟩, ⟨2/3, -2/9⟩), 4, 0⟩, ⟨(⟨1/6, 0⟩, ⟨1/6, 1/9⟩), 8, 0⟩, ⟨(⟨1/6, 0⟩, ⟨5/6, -1/9⟩), 11, 3⟩],
    [⟨(⟨1/3, 0⟩, ⟨1/3, 2/9⟩), 11, 4⟩, ⟨(⟨1/6, 0⟩, ⟨5/6, -1/9⟩), 7, 3⟩, ⟨(⟨1/6, 0⟩, ⟨1/6, 1/9⟩), 4, 0⟩, ⟨(⟨1/3, 0⟩, ⟨2/3, -2/9⟩), 5, 1⟩, ⟨(⟨1/2, 0⟩, ⟨1/6, 1/9⟩), 9, 5⟩, ⟨(⟨1/2, 0⟩, ⟨5/6, -1/9⟩), 12, 5⟩],
    [⟨(⟨2/3, 0⟩, ⟨1/3, 2/9⟩), 12, 8⟩, ⟨(⟨1/2, 0⟩, ⟨5/6, -1/9⟩), 8, 5⟩, ⟨(⟨1/2, 0⟩, ⟨1/6, 1/9⟩), 5, 5⟩, ⟨(⟨2/3, 0⟩, ⟨2/3, -2/9⟩), 6, 5⟩, ⟨(⟨5/6, 0⟩, ⟨1/6, 1/9⟩), 10, 6⟩, ⟨(⟨5/6, 0⟩, ⟨5/6, -1/9⟩), 13, 6⟩],
    [⟨(⟨5/6, 0⟩, ⟨5/6, -1/9⟩), 9, 6⟩, ⟨(⟨5/6, 0⟩, ⟨1/6, 1/9⟩), 6, 6⟩, ⟨(⟨1, 0⟩, ⟨2/3, -2/9⟩), 1, 6⟩, ⟨(⟨1, 0⟩, ⟨1/3, 2/9⟩), 13, 9⟩],
    [⟨(⟨0, 0⟩, ⟨1/3, 2/9⟩), 7, 3⟩, ⟨(⟨1/6, 0⟩, ⟨5/6, -1/9⟩), 8, 3⟩, ⟨(⟨1/3, 0⟩, ⟨1/3, 2/9⟩), 12, 4⟩, ⟨(⟨1/3, 0⟩, ⟨1, 0⟩), 3, 7⟩, ⟨(⟨0, 0⟩, ⟨1, 0⟩), 0, 7⟩],
    [⟨(⟨1/3, 0⟩, ⟨1/3, 2/9⟩), 8, 4⟩, ⟨(⟨1/2, 0⟩, ⟨5/6, -1/9⟩), 9, 5⟩, ⟨(⟨2/3, 0⟩, ⟨1/3, 2/9⟩), 13, 8⟩, ⟨(⟨2/3, 0⟩, ⟨1, 0⟩), 3, 8⟩, ⟨(⟨1/3, 0⟩, ⟨1, 0⟩), 11, 7⟩],
    [⟨(⟨2/3, 0⟩, ⟨1/3, 2/9⟩), 9, 8⟩, ⟨(⟨5/6, 0⟩, ⟨5/6, -1/9⟩), 10, 6⟩, ⟨(⟨1, 0⟩, ⟨1/3, 2/9⟩), 1, 9⟩, ⟨(⟨1, 0⟩, ⟨1, 0⟩), 3, 9⟩, ⟨(⟨2/3, 0⟩, ⟨1, 0⟩), 12, 8⟩]]
  x0 := (⟨0, 0⟩, ⟨0, 0⟩)

theorem cert10_ok : cert10.ok = true := by decide +kernel

/-- Exact candidate radius for p = 10. -/
noncomputable def R10 : ℝ := (-1/6 : ℝ) + (2/9 : ℝ) * Real.sqrt 3

/-- The 10 exact candidate centers (handoff order). -/
noncomputable def F10 : Fin 10 → Pt := ![
  ((1/6 : ℝ), (1/3 : ℝ) + (-1/9 : ℝ) * Real.sqrt 3),
  ((1/2 : ℝ), (1/3 : ℝ) + (-1/9 : ℝ) * Real.sqrt 3),
  ((5/6 : ℝ), (1/3 : ℝ) + (-1/9 : ℝ) * Real.sqrt 3),
  ((0 : ℝ), (1/2 : ℝ)),
  ((1/3 : ℝ), (1/2 : ℝ)),
  ((2/3 : ℝ), (1/2 : ℝ)),
  ((1 : ℝ), (1/2 : ℝ)),
  ((1/6 : ℝ), (2/3 : ℝ) + (1/9 : ℝ) * Real.sqrt 3),
  ((1/2 : ℝ), (2/3 : ℝ) + (1/9 : ℝ) * Real.sqrt 3),
  ((5/6 : ℝ), (2/3 : ℝ) + (1/9 : ℝ) * Real.sqrt 3)]

lemma R10_eq : cert10.Rv = R10 := by
  show QD.val 3 ⟨-1/6, 2/9⟩ = R10
  unfold QD.val R10; push_cast; ring

lemma F10_eq : cert10.F = F10 := by
  funext i
  fin_cases i
  · show pv 3 (⟨1/6, 0⟩, ⟨1/3, -1/9⟩) = ((1/6 : ℝ), (1/3 : ℝ) + (-1/9 : ℝ) * Real.sqrt 3)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 3 (⟨1/2, 0⟩, ⟨1/3, -1/9⟩) = ((1/2 : ℝ), (1/3 : ℝ) + (-1/9 : ℝ) * Real.sqrt 3)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 3 (⟨5/6, 0⟩, ⟨1/3, -1/9⟩) = ((5/6 : ℝ), (1/3 : ℝ) + (-1/9 : ℝ) * Real.sqrt 3)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 3 (⟨0, 0⟩, ⟨1/2, 0⟩) = ((0 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 3 (⟨1/3, 0⟩, ⟨1/2, 0⟩) = ((1/3 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 3 (⟨2/3, 0⟩, ⟨1/2, 0⟩) = ((2/3 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 3 (⟨1, 0⟩, ⟨1/2, 0⟩) = ((1 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 3 (⟨1/6, 0⟩, ⟨2/3, 1/9⟩) = ((1/6 : ℝ), (2/3 : ℝ) + (1/9 : ℝ) * Real.sqrt 3)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 3 (⟨1/2, 0⟩, ⟨2/3, 1/9⟩) = ((1/2 : ℝ), (2/3 : ℝ) + (1/9 : ℝ) * Real.sqrt 3)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 3 (⟨5/6, 0⟩, ⟨2/3, 1/9⟩) = ((5/6 : ℝ), (2/3 : ℝ) + (1/9 : ℝ) * Real.sqrt 3)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring

/-- **T1 (p = 10)**: the centers lie in `Q` and `R10` is exactly the covering radius
of the candidate. -/
theorem p10_T1 : (∀ i, F10 i ∈ Q) ∧ IsLeast {r : ℝ | Cover Q F10 r} R10 := by
  rw [← F10_eq, ← R10_eq]; exact cert10.T1 cert10_ok

/-- Upper bound `rho 10 Q ≤ R10`. -/
theorem p10_ub : rho 10 Q ≤ R10 := by
  rw [← R10_eq]; exact cert10.ub cert10_ok

/-- **T2 (p = 10)**: every finite subset of `Q` has `10`-center radius `< R10`. -/
theorem p10_T2 : ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 10 (V : Set Pt) < R10 := by
  intro V hV; rw [← R10_eq]; exact cert10.T2 cert10_ok V hV

/-- **T3 (p = 10)**: conditional finite non-attainment. -/
theorem p10_T3 : rho 10 Q = R10 →
    ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 10 (V : Set Pt) < rho 10 Q := by
  intro hQ V hV; rw [hQ]; exact p10_T2 V hV

/-- **Main theorem for p = 10** (T1, upper bound, T2, T3). -/
theorem p10_main :
    ((∀ i, F10 i ∈ Q) ∧ IsLeast {r : ℝ | Cover Q F10 r} R10) ∧ rho 10 Q ≤ R10 ∧
    (∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 10 (V : Set Pt) < R10) ∧
    (rho 10 Q = R10 →
      ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 10 (V : Set Pt) < rho 10 Q) :=
  ⟨p10_T1, p10_ub, p10_T2, p10_T3⟩

end QH

/-! ===== part `DataP22.lean.part` (sha256 6a6b93d5e35c3b85...) ===== -/

namespace QH

/-! ## p = 22: candidate `stagger_4_5` (handoff `p022/candidate_0.json`), d = 21 -/

/-- Certificate for p = 22 (generated by `generators/emit.py`; untrusted, re-checked
by `decide +kernel`). -/
def cert22 : Cert where
  d := 21
  np := 22
  cs := [(⟨1/8, 0⟩, ⟨3/10, -1/20⟩),
    (⟨3/8, 0⟩, ⟨3/10, -1/20⟩),
    (⟨5/8, 0⟩, ⟨3/10, -1/20⟩),
    (⟨7/8, 0⟩, ⟨3/10, -1/20⟩),
    (⟨0, 0⟩, ⟨2/5, -1/40⟩),
    (⟨1/4, 0⟩, ⟨2/5, -1/40⟩),
    (⟨1/2, 0⟩, ⟨2/5, -1/40⟩),
    (⟨3/4, 0⟩, ⟨2/5, -1/40⟩),
    (⟨1, 0⟩, ⟨2/5, -1/40⟩),
    (⟨1/8, 0⟩, ⟨1/2, 0⟩),
    (⟨3/8, 0⟩, ⟨1/2, 0⟩),
    (⟨5/8, 0⟩, ⟨1/2, 0⟩),
    (⟨7/8, 0⟩, ⟨1/2, 0⟩),
    (⟨0, 0⟩, ⟨3/5, 1/40⟩),
    (⟨1/4, 0⟩, ⟨3/5, 1/40⟩),
    (⟨1/2, 0⟩, ⟨3/5, 1/40⟩),
    (⟨3/4, 0⟩, ⟨3/5, 1/40⟩),
    (⟨1, 0⟩, ⟨3/5, 1/40⟩),
    (⟨1/8, 0⟩, ⟨7/10, 1/20⟩),
    (⟨3/8, 0⟩, ⟨7/10, 1/20⟩),
    (⟨5/8, 0⟩, ⟨7/10, 1/20⟩),
    (⟨7/8, 0⟩, ⟨7/10, 1/20⟩)]
  us := [(⟨-1/10, -1/40⟩, ⟨1/8, 0⟩),
    (⟨-1/10, -1/40⟩, ⟨1/8, 0⟩),
    (⟨-1/10, -1/40⟩, ⟨1/8, 0⟩),
    (⟨0, 0⟩, ⟨-1/4, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨-1/10, -1/40⟩, ⟨-1/8, 0⟩),
    (⟨-1/10, -1/40⟩, ⟨-1/8, 0⟩),
    (⟨-1/10, -1/40⟩, ⟨-1/8, 0⟩),
    (⟨0, 0⟩, ⟨-1/4, 0⟩),
    (⟨1/10, 1/40⟩, ⟨-1/8, 0⟩),
    (⟨1/10, 1/40⟩, ⟨-1/8, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨-1/4, 0⟩),
    (⟨-1/10, -1/40⟩, ⟨-1/8, 0⟩),
    (⟨-1/10, -1/40⟩, ⟨1/8, 0⟩),
    (⟨-1/10, -1/40⟩, ⟨1/8, 0⟩),
    (⟨-1/10, -1/40⟩, ⟨-1/8, 0⟩),
    (⟨-1/10, -1/40⟩, ⟨-1/8, 0⟩),
    (⟨-1/10, -1/40⟩, ⟨-1/8, 0⟩),
    (⟨0, 0⟩, ⟨1/4, 0⟩)]
  R := ⟨-1/5, 3/40⟩
  cells := [
    [⟨(⟨1/8, 0⟩, ⟨1/10, 1/40⟩), 8, 0⟩, ⟨(⟨0, 0⟩, ⟨3/5, -1/10⟩), 0, 0⟩, ⟨(⟨0, 0⟩, ⟨0, 0⟩), 2, 0⟩, ⟨(⟨1/4, 0⟩, ⟨0, 0⟩), 5, 1⟩, ⟨(⟨1/4, 0⟩, ⟨3/5, -1/10⟩), 9, 1⟩],
    [⟨(⟨3/8, 0⟩, ⟨1/10, 1/40⟩), 9, 1⟩, ⟨(⟨1/4, 0⟩, ⟨3/5, -1/10⟩), 4, 1⟩, ⟨(⟨1/4, 0⟩, ⟨0, 0⟩), 2, 1⟩, ⟨(⟨1/2, 0⟩, ⟨0, 0⟩), 6, 2⟩, ⟨(⟨1/2, 0⟩, ⟨3/5, -1/10⟩), 10, 2⟩],
    [⟨(⟨5/8, 0⟩, ⟨1/10, 1/40⟩), 10, 7⟩, ⟨(⟨1/2, 0⟩, ⟨3/5, -1/10⟩), 5, 2⟩, ⟨(⟨1/2, 0⟩, ⟨0, 0⟩), 2, 2⟩, ⟨(⟨3/4, 0⟩, ⟨0, 0⟩), 7, 3⟩, ⟨(⟨3/4, 0⟩, ⟨3/5, -1/10⟩), 11, 7⟩],
    [⟨(⟨7/8, 0⟩, ⟨1/10, 1/40⟩), 11, 8⟩, ⟨(⟨3/4, 0⟩, ⟨3/5, -1/10⟩), 6, 7⟩, ⟨(⟨3/4, 0⟩, ⟨0, 0⟩), 2, 3⟩, ⟨(⟨1, 0⟩, ⟨0, 0⟩), 1, 3⟩, ⟨(⟨1, 0⟩, ⟨3/5, -1/10⟩), 12, 8⟩],
    [⟨(⟨0, 0⟩, ⟨1/5, 1/20⟩), 0, 9⟩, ⟨(⟨0, 0⟩, ⟨3/5, -1/10⟩), 4, 0⟩, ⟨(⟨1/8, 0⟩, ⟨1/10, 1/40⟩), 9, 0⟩, ⟨(⟨1/8, 0⟩, ⟨7/10, -3/40⟩), 13, 9⟩],
    [⟨(⟨1/4, 0⟩, ⟨1/5, 1/20⟩), 13, 10⟩, ⟨(⟨1/8, 0⟩, ⟨7/10, -3/40⟩), 8, 9⟩, ⟨(⟨1/8, 0⟩, ⟨1/10, 1/40⟩), 4, 0⟩, ⟨(⟨1/4, 0⟩, ⟨3/5, -1/10⟩), 5, 1⟩, ⟨(⟨3/8, 0⟩, ⟨1/10, 1/40⟩), 10, 1⟩, ⟨(⟨3/8, 0⟩, ⟨7/10, -3/40⟩), 14, 10⟩],
    [⟨(⟨1/2, 0⟩, ⟨1/5, 1/20⟩), 14, 10⟩, ⟨(⟨3/8, 0⟩, ⟨7/10, -3/40⟩), 9, 10⟩, ⟨(⟨3/8, 0⟩, ⟨1/10, 1/40⟩), 5, 1⟩, ⟨(⟨1/2, 0⟩, ⟨3/5, -1/10⟩), 6, 2⟩, ⟨(⟨5/8, 0⟩, ⟨1/10, 1/40⟩), 11, 7⟩, ⟨(⟨5/8, 0⟩, ⟨7/10, -3/40⟩), 15, 7⟩],
    [⟨(⟨3/4, 0⟩, ⟨1/5, 1/20⟩), 15, 11⟩, ⟨(⟨5/8, 0⟩, ⟨7/10, -3/40⟩), 10, 7⟩, ⟨(⟨5/8, 0⟩, ⟨1/10, 1/40⟩), 6, 7⟩, ⟨(⟨3/4, 0⟩, ⟨3/5, -1/10⟩), 7, 7⟩, ⟨(⟨7/8, 0⟩, ⟨1/10, 1/40⟩), 12, 8⟩, ⟨(⟨7/8, 0⟩, ⟨7/10, -3/40⟩), 16, 8⟩],
    [⟨(⟨7/8, 0⟩, ⟨7/10, -3/40⟩), 11, 8⟩, ⟨(⟨7/8, 0⟩, ⟨1/10, 1/40⟩), 7, 8⟩, ⟨(⟨1, 0⟩, ⟨3/5, -1/10⟩), 1, 8⟩, ⟨(⟨1, 0⟩, ⟨1/5, 1/20⟩), 16, 12⟩],
    [⟨(⟨1/8, 0⟩, ⟨3/10, 3/40⟩), 17, 14⟩, ⟨(⟨0, 0⟩, ⟨4/5, -1/20⟩), 0, 9⟩, ⟨(⟨0, 0⟩, ⟨1/5, 1/20⟩), 8, 9⟩, ⟨(⟨1/8, 0⟩, ⟨7/10, -3/40⟩), 9, 9⟩, ⟨(⟨1/4, 0⟩, ⟨1/5, 1/20⟩), 14, 10⟩, ⟨(⟨1/4, 0⟩, ⟨4/5, -1/20⟩), 18, 14⟩],
    [⟨(⟨3/8, 0⟩, ⟨3/10, 3/40⟩), 18, 15⟩, ⟨(⟨1/4, 0⟩, ⟨4/5, -1/20⟩), 13, 14⟩, ⟨(⟨1/4, 0⟩, ⟨1/5, 1/20⟩), 9, 10⟩, ⟨(⟨3/8, 0⟩, ⟨7/10, -3/40⟩), 10, 10⟩, ⟨(⟨1/2, 0⟩, ⟨1/5, 1/20⟩), 15, 10⟩, ⟨(⟨1/2, 0⟩, ⟨4/5, -1/20⟩), 19, 15⟩],
    [⟨(⟨5/8, 0⟩, ⟨3/10, 3/40⟩), 19, 16⟩, ⟨(⟨1/2, 0⟩, ⟨4/5, -1/20⟩), 14, 15⟩, ⟨(⟨1/2, 0⟩, ⟨1/5, 1/20⟩), 10, 10⟩, ⟨(⟨5/8, 0⟩, ⟨7/10, -3/40⟩), 11, 7⟩, ⟨(⟨3/4, 0⟩, ⟨1/5, 1/20⟩), 16, 11⟩, ⟨(⟨3/4, 0⟩, ⟨4/5, -1/20⟩), 20, 11⟩],
    [⟨(⟨7/8, 0⟩, ⟨3/10, 3/40⟩), 20, 17⟩, ⟨(⟨3/4, 0⟩, ⟨4/5, -1/20⟩), 15, 11⟩, ⟨(⟨3/4, 0⟩, ⟨1/5, 1/20⟩), 11, 11⟩, ⟨(⟨7/8, 0⟩, ⟨7/10, -3/40⟩), 12, 8⟩, ⟨(⟨1, 0⟩, ⟨1/5, 1/20⟩), 1, 12⟩, ⟨(⟨1, 0⟩, ⟨4/5, -1/20⟩), 21, 12⟩],
    [⟨(⟨0, 0⟩, ⟨2/5, 1/10⟩), 0, 18⟩, ⟨(⟨0, 0⟩, ⟨4/5, -1/20⟩), 13, 9⟩, ⟨(⟨1/8, 0⟩, ⟨3/10, 3/40⟩), 18, 14⟩, ⟨(⟨1/8, 0⟩, ⟨9/10, -1/40⟩), 22, 18⟩],
    [⟨(⟨1/4, 0⟩, ⟨2/5, 1/10⟩), 22, 19⟩, ⟨(⟨1/8, 0⟩, ⟨9/10, -1/40⟩), 17, 18⟩, ⟨(⟨1/8, 0⟩, ⟨3/10, 3/40⟩), 13, 14⟩, ⟨(⟨1/4, 0⟩, ⟨4/5, -1/20⟩), 14, 14⟩, ⟨(⟨3/8, 0⟩, ⟨3/10, 3/40⟩), 19, 15⟩, ⟨(⟨3/8, 0⟩, ⟨9/10, -1/40⟩), 23, 15⟩],
    [⟨(⟨1/2, 0⟩, ⟨2/5, 1/10⟩), 23, 20⟩, ⟨(⟨3/8, 0⟩, ⟨9/10, -1/40⟩), 18, 15⟩, ⟨(⟨3/8, 0⟩, ⟨3/10, 3/40⟩), 14, 15⟩, ⟨(⟨1/2, 0⟩, ⟨4/5, -1/20⟩), 15, 15⟩, ⟨(⟨5/8, 0⟩, ⟨3/10, 3/40⟩), 20, 16⟩, ⟨(⟨5/8, 0⟩, ⟨9/10, -1/40⟩), 24, 16⟩],
    [⟨(⟨3/4, 0⟩, ⟨2/5, 1/10⟩), 24, 16⟩, ⟨(⟨5/8, 0⟩, ⟨9/10, -1/40⟩), 19, 16⟩, ⟨(⟨5/8, 0⟩, ⟨3/10, 3/40⟩), 15, 16⟩, ⟨(⟨3/4, 0⟩, ⟨4/5, -1/20⟩), 16, 11⟩, ⟨(⟨7/8, 0⟩, ⟨3/10, 3/40⟩), 21, 17⟩, ⟨(⟨7/8, 0⟩, ⟨9/10, -1/40⟩), 25, 17⟩],
    [⟨(⟨7/8, 0⟩, ⟨9/10, -1/40⟩), 20, 17⟩, ⟨(⟨7/8, 0⟩, ⟨3/10, 3/40⟩), 16, 17⟩, ⟨(⟨1, 0⟩, ⟨4/5, -1/20⟩), 1, 12⟩, ⟨(⟨1, 0⟩, ⟨2/5, 1/10⟩), 25, 17⟩],
    [⟨(⟨0, 0⟩, ⟨2/5, 1/10⟩), 17, 18⟩, ⟨(⟨1/8, 0⟩, ⟨9/10, -1/40⟩), 18, 18⟩, ⟨(⟨1/4, 0⟩, ⟨2/5, 1/10⟩), 23, 19⟩, ⟨(⟨1/4, 0⟩, ⟨1, 0⟩), 3, 19⟩, ⟨(⟨0, 0⟩, ⟨1, 0⟩), 0, 18⟩],
    [⟨(⟨1/4, 0⟩, ⟨2/5, 1/10⟩), 18, 19⟩, ⟨(⟨3/8, 0⟩, ⟨9/10, -1/40⟩), 19, 15⟩, ⟨(⟨1/2, 0⟩, ⟨2/5, 1/10⟩), 24, 20⟩, ⟨(⟨1/2, 0⟩, ⟨1, 0⟩), 3, 20⟩, ⟨(⟨1/4, 0⟩, ⟨1, 0⟩), 22, 19⟩],
    [⟨(⟨1/2, 0⟩, ⟨2/5, 1/10⟩), 19, 20⟩, ⟨(⟨5/8, 0⟩, ⟨9/10, -1/40⟩), 20, 16⟩, ⟨(⟨3/4, 0⟩, ⟨2/5, 1/10⟩), 25, 16⟩, ⟨(⟨3/4, 0⟩, ⟨1, 0⟩), 3, 21⟩, ⟨(⟨1/2, 0⟩, ⟨1, 0⟩), 23, 20⟩],
    [⟨(⟨3/4, 0⟩, ⟨2/5, 1/10⟩), 20, 16⟩, ⟨(⟨7/8, 0⟩, ⟨9/10, -1/40⟩), 21, 17⟩, ⟨(⟨1, 0⟩, ⟨2/5, 1/10⟩), 1, 17⟩, ⟨(⟨1, 0⟩, ⟨1, 0⟩), 3, 21⟩, ⟨(⟨3/4, 0⟩, ⟨1, 0⟩), 24, 21⟩]]
  x0 := (⟨0, 0⟩, ⟨0, 0⟩)

theorem cert22_ok : cert22.ok = true := by decide +kernel

/-- Exact candidate radius for p = 22. -/
noncomputable def R22 : ℝ := (-1/5 : ℝ) + (3/40 : ℝ) * Real.sqrt 21

/-- The 22 exact candidate centers (handoff order). -/
noncomputable def F22 : Fin 22 → Pt := ![
  ((1/8 : ℝ), (3/10 : ℝ) + (-1/20 : ℝ) * Real.sqrt 21),
  ((3/8 : ℝ), (3/10 : ℝ) + (-1/20 : ℝ) * Real.sqrt 21),
  ((5/8 : ℝ), (3/10 : ℝ) + (-1/20 : ℝ) * Real.sqrt 21),
  ((7/8 : ℝ), (3/10 : ℝ) + (-1/20 : ℝ) * Real.sqrt 21),
  ((0 : ℝ), (2/5 : ℝ) + (-1/40 : ℝ) * Real.sqrt 21),
  ((1/4 : ℝ), (2/5 : ℝ) + (-1/40 : ℝ) * Real.sqrt 21),
  ((1/2 : ℝ), (2/5 : ℝ) + (-1/40 : ℝ) * Real.sqrt 21),
  ((3/4 : ℝ), (2/5 : ℝ) + (-1/40 : ℝ) * Real.sqrt 21),
  ((1 : ℝ), (2/5 : ℝ) + (-1/40 : ℝ) * Real.sqrt 21),
  ((1/8 : ℝ), (1/2 : ℝ)),
  ((3/8 : ℝ), (1/2 : ℝ)),
  ((5/8 : ℝ), (1/2 : ℝ)),
  ((7/8 : ℝ), (1/2 : ℝ)),
  ((0 : ℝ), (3/5 : ℝ) + (1/40 : ℝ) * Real.sqrt 21),
  ((1/4 : ℝ), (3/5 : ℝ) + (1/40 : ℝ) * Real.sqrt 21),
  ((1/2 : ℝ), (3/5 : ℝ) + (1/40 : ℝ) * Real.sqrt 21),
  ((3/4 : ℝ), (3/5 : ℝ) + (1/40 : ℝ) * Real.sqrt 21),
  ((1 : ℝ), (3/5 : ℝ) + (1/40 : ℝ) * Real.sqrt 21),
  ((1/8 : ℝ), (7/10 : ℝ) + (1/20 : ℝ) * Real.sqrt 21),
  ((3/8 : ℝ), (7/10 : ℝ) + (1/20 : ℝ) * Real.sqrt 21),
  ((5/8 : ℝ), (7/10 : ℝ) + (1/20 : ℝ) * Real.sqrt 21),
  ((7/8 : ℝ), (7/10 : ℝ) + (1/20 : ℝ) * Real.sqrt 21)]

lemma R22_eq : cert22.Rv = R22 := by
  show QD.val 21 ⟨-1/5, 3/40⟩ = R22
  unfold QD.val R22; push_cast; ring

lemma F22_eq : cert22.F = F22 := by
  funext i
  fin_cases i
  · show pv 21 (⟨1/8, 0⟩, ⟨3/10, -1/20⟩) = ((1/8 : ℝ), (3/10 : ℝ) + (-1/20 : ℝ) * Real.sqrt 21)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨3/8, 0⟩, ⟨3/10, -1/20⟩) = ((3/8 : ℝ), (3/10 : ℝ) + (-1/20 : ℝ) * Real.sqrt 21)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨5/8, 0⟩, ⟨3/10, -1/20⟩) = ((5/8 : ℝ), (3/10 : ℝ) + (-1/20 : ℝ) * Real.sqrt 21)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨7/8, 0⟩, ⟨3/10, -1/20⟩) = ((7/8 : ℝ), (3/10 : ℝ) + (-1/20 : ℝ) * Real.sqrt 21)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨0, 0⟩, ⟨2/5, -1/40⟩) = ((0 : ℝ), (2/5 : ℝ) + (-1/40 : ℝ) * Real.sqrt 21)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨1/4, 0⟩, ⟨2/5, -1/40⟩) = ((1/4 : ℝ), (2/5 : ℝ) + (-1/40 : ℝ) * Real.sqrt 21)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨1/2, 0⟩, ⟨2/5, -1/40⟩) = ((1/2 : ℝ), (2/5 : ℝ) + (-1/40 : ℝ) * Real.sqrt 21)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨3/4, 0⟩, ⟨2/5, -1/40⟩) = ((3/4 : ℝ), (2/5 : ℝ) + (-1/40 : ℝ) * Real.sqrt 21)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨1, 0⟩, ⟨2/5, -1/40⟩) = ((1 : ℝ), (2/5 : ℝ) + (-1/40 : ℝ) * Real.sqrt 21)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨1/8, 0⟩, ⟨1/2, 0⟩) = ((1/8 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨3/8, 0⟩, ⟨1/2, 0⟩) = ((3/8 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨5/8, 0⟩, ⟨1/2, 0⟩) = ((5/8 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨7/8, 0⟩, ⟨1/2, 0⟩) = ((7/8 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨0, 0⟩, ⟨3/5, 1/40⟩) = ((0 : ℝ), (3/5 : ℝ) + (1/40 : ℝ) * Real.sqrt 21)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨1/4, 0⟩, ⟨3/5, 1/40⟩) = ((1/4 : ℝ), (3/5 : ℝ) + (1/40 : ℝ) * Real.sqrt 21)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨1/2, 0⟩, ⟨3/5, 1/40⟩) = ((1/2 : ℝ), (3/5 : ℝ) + (1/40 : ℝ) * Real.sqrt 21)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨3/4, 0⟩, ⟨3/5, 1/40⟩) = ((3/4 : ℝ), (3/5 : ℝ) + (1/40 : ℝ) * Real.sqrt 21)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨1, 0⟩, ⟨3/5, 1/40⟩) = ((1 : ℝ), (3/5 : ℝ) + (1/40 : ℝ) * Real.sqrt 21)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨1/8, 0⟩, ⟨7/10, 1/20⟩) = ((1/8 : ℝ), (7/10 : ℝ) + (1/20 : ℝ) * Real.sqrt 21)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨3/8, 0⟩, ⟨7/10, 1/20⟩) = ((3/8 : ℝ), (7/10 : ℝ) + (1/20 : ℝ) * Real.sqrt 21)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨5/8, 0⟩, ⟨7/10, 1/20⟩) = ((5/8 : ℝ), (7/10 : ℝ) + (1/20 : ℝ) * Real.sqrt 21)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 21 (⟨7/8, 0⟩, ⟨7/10, 1/20⟩) = ((7/8 : ℝ), (7/10 : ℝ) + (1/20 : ℝ) * Real.sqrt 21)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring

/-- **T1 (p = 22)**: the centers lie in `Q` and `R22` is exactly the covering radius
of the candidate. -/
theorem p22_T1 : (∀ i, F22 i ∈ Q) ∧ IsLeast {r : ℝ | Cover Q F22 r} R22 := by
  rw [← F22_eq, ← R22_eq]; exact cert22.T1 cert22_ok

/-- Upper bound `rho 22 Q ≤ R22`. -/
theorem p22_ub : rho 22 Q ≤ R22 := by
  rw [← R22_eq]; exact cert22.ub cert22_ok

/-- **T2 (p = 22)**: every finite subset of `Q` has `22`-center radius `< R22`. -/
theorem p22_T2 : ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 22 (V : Set Pt) < R22 := by
  intro V hV; rw [← R22_eq]; exact cert22.T2 cert22_ok V hV

/-- **T3 (p = 22)**: conditional finite non-attainment. -/
theorem p22_T3 : rho 22 Q = R22 →
    ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 22 (V : Set Pt) < rho 22 Q := by
  intro hQ V hV; rw [hQ]; exact p22_T2 V hV

/-- **Main theorem for p = 22** (T1, upper bound, T2, T3). -/
theorem p22_main :
    ((∀ i, F22 i ∈ Q) ∧ IsLeast {r : ℝ | Cover Q F22 r} R22) ∧ rho 22 Q ≤ R22 ∧
    (∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 22 (V : Set Pt) < R22) ∧
    (rho 22 Q = R22 →
      ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 22 (V : Set Pt) < rho 22 Q) :=
  ⟨p22_T1, p22_ub, p22_T2, p22_T3⟩

end QH

/-! ===== part `DataP27.lean.part` (sha256 8bc76778bac64dc5...) ===== -/

namespace QH

/-! ## p = 27: candidate `stagger_5_5` (handoff `p027/candidate_0.json`), d = 30 -/

/-- Certificate for p = 27 (generated by `generators/emit.py`; untrusted, re-checked
by `decide +kernel`). -/
def cert27 : Cert where
  d := 30
  np := 27
  cs := [(⟨1/10, 0⟩, ⟨3/10, -1/25⟩),
    (⟨3/10, 0⟩, ⟨3/10, -1/25⟩),
    (⟨1/2, 0⟩, ⟨3/10, -1/25⟩),
    (⟨7/10, 0⟩, ⟨3/10, -1/25⟩),
    (⟨9/10, 0⟩, ⟨3/10, -1/25⟩),
    (⟨0, 0⟩, ⟨2/5, -1/50⟩),
    (⟨1/5, 0⟩, ⟨2/5, -1/50⟩),
    (⟨2/5, 0⟩, ⟨2/5, -1/50⟩),
    (⟨3/5, 0⟩, ⟨2/5, -1/50⟩),
    (⟨4/5, 0⟩, ⟨2/5, -1/50⟩),
    (⟨1, 0⟩, ⟨2/5, -1/50⟩),
    (⟨1/10, 0⟩, ⟨1/2, 0⟩),
    (⟨3/10, 0⟩, ⟨1/2, 0⟩),
    (⟨1/2, 0⟩, ⟨1/2, 0⟩),
    (⟨7/10, 0⟩, ⟨1/2, 0⟩),
    (⟨9/10, 0⟩, ⟨1/2, 0⟩),
    (⟨0, 0⟩, ⟨3/5, 1/50⟩),
    (⟨1/5, 0⟩, ⟨3/5, 1/50⟩),
    (⟨2/5, 0⟩, ⟨3/5, 1/50⟩),
    (⟨3/5, 0⟩, ⟨3/5, 1/50⟩),
    (⟨4/5, 0⟩, ⟨3/5, 1/50⟩),
    (⟨1, 0⟩, ⟨3/5, 1/50⟩),
    (⟨1/10, 0⟩, ⟨7/10, 1/25⟩),
    (⟨3/10, 0⟩, ⟨7/10, 1/25⟩),
    (⟨1/2, 0⟩, ⟨7/10, 1/25⟩),
    (⟨7/10, 0⟩, ⟨7/10, 1/25⟩),
    (⟨9/10, 0⟩, ⟨7/10, 1/25⟩)]
  us := [(⟨-1/10, -1/50⟩, ⟨1/10, 0⟩),
    (⟨-1/10, -1/50⟩, ⟨1/10, 0⟩),
    (⟨-1/10, -1/50⟩, ⟨1/10, 0⟩),
    (⟨-1/10, -1/50⟩, ⟨1/10, 0⟩),
    (⟨0, 0⟩, ⟨-1/5, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨-1/10, -1/50⟩, ⟨1/10, 0⟩),
    (⟨-1/10, -1/50⟩, ⟨-1/10, 0⟩),
    (⟨-1/10, -1/50⟩, ⟨-1/10, 0⟩),
    (⟨-1/10, -1/50⟩, ⟨-1/10, 0⟩),
    (⟨0, 0⟩, ⟨-1/5, 0⟩),
    (⟨0, 0⟩, ⟨1/5, 0⟩),
    (⟨1/10, 1/50⟩, ⟨-1/10, 0⟩),
    (⟨1/10, 1/50⟩, ⟨-1/10, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨-1/5, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨-1/10, -1/50⟩, ⟨1/10, 0⟩),
    (⟨-1/10, -1/50⟩, ⟨1/10, 0⟩),
    (⟨-1/10, -1/50⟩, ⟨-1/10, 0⟩),
    (⟨-1/10, -1/50⟩, ⟨-1/10, 0⟩),
    (⟨-1/10, -1/50⟩, ⟨-1/10, 0⟩),
    (⟨-1/10, -1/50⟩, ⟨-1/10, 0⟩),
    (⟨0, 0⟩, ⟨1/5, 0⟩)]
  R := ⟨-1/5, 3/50⟩
  cells := [
    [⟨(⟨1/10, 0⟩, ⟨1/10, 1/50⟩), 9, 0⟩, ⟨(⟨0, 0⟩, ⟨3/5, -2/25⟩), 0, 0⟩, ⟨(⟨0, 0⟩, ⟨0, 0⟩), 2, 0⟩, ⟨(⟨1/5, 0⟩, ⟨0, 0⟩), 5, 1⟩, ⟨(⟨1/5, 0⟩, ⟨3/5, -2/25⟩), 10, 1⟩],
    [⟨(⟨3/10, 0⟩, ⟨1/10, 1/50⟩), 10, 1⟩, ⟨(⟨1/5, 0⟩, ⟨3/5, -2/25⟩), 4, 1⟩, ⟨(⟨1/5, 0⟩, ⟨0, 0⟩), 2, 1⟩, ⟨(⟨2/5, 0⟩, ⟨0, 0⟩), 6, 2⟩, ⟨(⟨2/5, 0⟩, ⟨3/5, -2/25⟩), 11, 2⟩],
    [⟨(⟨1/2, 0⟩, ⟨1/10, 1/50⟩), 11, 2⟩, ⟨(⟨2/5, 0⟩, ⟨3/5, -2/25⟩), 5, 2⟩, ⟨(⟨2/5, 0⟩, ⟨0, 0⟩), 2, 2⟩, ⟨(⟨3/5, 0⟩, ⟨0, 0⟩), 7, 3⟩, ⟨(⟨3/5, 0⟩, ⟨3/5, -2/25⟩), 12, 3⟩],
    [⟨(⟨7/10, 0⟩, ⟨1/10, 1/50⟩), 12, 9⟩, ⟨(⟨3/5, 0⟩, ⟨3/5, -2/25⟩), 6, 3⟩, ⟨(⟨3/5, 0⟩, ⟨0, 0⟩), 2, 3⟩, ⟨(⟨4/5, 0⟩, ⟨0, 0⟩), 8, 4⟩, ⟨(⟨4/5, 0⟩, ⟨3/5, -2/25⟩), 13, 9⟩],
    [⟨(⟨9/10, 0⟩, ⟨1/10, 1/50⟩), 13, 10⟩, ⟨(⟨4/5, 0⟩, ⟨3/5, -2/25⟩), 7, 9⟩, ⟨(⟨4/5, 0⟩, ⟨0, 0⟩), 2, 4⟩, ⟨(⟨1, 0⟩, ⟨0, 0⟩), 1, 4⟩, ⟨(⟨1, 0⟩, ⟨3/5, -2/25⟩), 14, 10⟩],
    [⟨(⟨0, 0⟩, ⟨1/5, 1/25⟩), 0, 11⟩, ⟨(⟨0, 0⟩, ⟨3/5, -2/25⟩), 4, 0⟩, ⟨(⟨1/10, 0⟩, ⟨1/10, 1/50⟩), 10, 0⟩, ⟨(⟨1/10, 0⟩, ⟨7/10, -3/50⟩), 15, 11⟩],
    [⟨(⟨1/5, 0⟩, ⟨1/5, 1/25⟩), 15, 12⟩, ⟨(⟨1/10, 0⟩, ⟨7/10, -3/50⟩), 9, 11⟩, ⟨(⟨1/10, 0⟩, ⟨1/10, 1/50⟩), 4, 0⟩, ⟨(⟨1/5, 0⟩, ⟨3/5, -2/25⟩), 5, 1⟩, ⟨(⟨3/10, 0⟩, ⟨1/10, 1/50⟩), 11, 1⟩, ⟨(⟨3/10, 0⟩, ⟨7/10, -3/50⟩), 16, 12⟩],
    [⟨(⟨2/5, 0⟩, ⟨1/5, 1/25⟩), 16, 12⟩, ⟨(⟨3/10, 0⟩, ⟨7/10, -3/50⟩), 10, 12⟩, ⟨(⟨3/10, 0⟩, ⟨1/10, 1/50⟩), 5, 1⟩, ⟨(⟨2/5, 0⟩, ⟨3/5, -2/25⟩), 6, 2⟩, ⟨(⟨1/2, 0⟩, ⟨1/10, 1/50⟩), 12, 2⟩, ⟨(⟨1/2, 0⟩, ⟨7/10, -3/50⟩), 17, 8⟩],
    [⟨(⟨3/5, 0⟩, ⟨1/5, 1/25⟩), 17, 8⟩, ⟨(⟨1/2, 0⟩, ⟨7/10, -3/50⟩), 11, 8⟩, ⟨(⟨1/2, 0⟩, ⟨1/10, 1/50⟩), 6, 2⟩, ⟨(⟨3/5, 0⟩, ⟨3/5, -2/25⟩), 7, 3⟩, ⟨(⟨7/10, 0⟩, ⟨1/10, 1/50⟩), 13, 9⟩, ⟨(⟨7/10, 0⟩, ⟨7/10, -3/50⟩), 18, 9⟩],
    [⟨(⟨4/5, 0⟩, ⟨1/5, 1/25⟩), 18, 14⟩, ⟨(⟨7/10, 0⟩, ⟨7/10, -3/50⟩), 12, 9⟩, ⟨(⟨7/10, 0⟩, ⟨1/10, 1/50⟩), 7, 9⟩, ⟨(⟨4/5, 0⟩, ⟨3/5, -2/25⟩), 8, 9⟩, ⟨(⟨9/10, 0⟩, ⟨1/10, 1/50⟩), 14, 10⟩, ⟨(⟨9/10, 0⟩, ⟨7/10, -3/50⟩), 19, 10⟩],
    [⟨(⟨9/10, 0⟩, ⟨7/10, -3/50⟩), 13, 10⟩, ⟨(⟨9/10, 0⟩, ⟨1/10, 1/50⟩), 8, 10⟩, ⟨(⟨1, 0⟩, ⟨3/5, -2/25⟩), 1, 10⟩, ⟨(⟨1, 0⟩, ⟨1/5, 1/25⟩), 19, 15⟩],
    [⟨(⟨1/10, 0⟩, ⟨3/10, 3/50⟩), 20, 17⟩, ⟨(⟨0, 0⟩, ⟨4/5, -1/25⟩), 0, 11⟩, ⟨(⟨0, 0⟩, ⟨1/5, 1/25⟩), 9, 11⟩, ⟨(⟨1/10, 0⟩, ⟨7/10, -3/50⟩), 10, 11⟩, ⟨(⟨1/5, 0⟩, ⟨1/5, 1/25⟩), 16, 12⟩, ⟨(⟨1/5, 0⟩, ⟨4/5, -1/25⟩), 21, 17⟩],
    [⟨(⟨3/10, 0⟩, ⟨3/10, 3/50⟩), 21, 17⟩, ⟨(⟨1/5, 0⟩, ⟨4/5, -1/25⟩), 15, 17⟩, ⟨(⟨1/5, 0⟩, ⟨1/5, 1/25⟩), 10, 12⟩, ⟨(⟨3/10, 0⟩, ⟨7/10, -3/50⟩), 11, 12⟩, ⟨(⟨2/5, 0⟩, ⟨1/5, 1/25⟩), 17, 12⟩, ⟨(⟨2/5, 0⟩, ⟨4/5, -1/25⟩), 22, 13⟩],
    [⟨(⟨1/2, 0⟩, ⟨3/10, 3/50⟩), 22, 13⟩, ⟨(⟨2/5, 0⟩, ⟨4/5, -1/25⟩), 16, 13⟩, ⟨(⟨2/5, 0⟩, ⟨1/5, 1/25⟩), 11, 12⟩, ⟨(⟨1/2, 0⟩, ⟨7/10, -3/50⟩), 12, 8⟩, ⟨(⟨3/5, 0⟩, ⟨1/5, 1/25⟩), 18, 8⟩, ⟨(⟨3/5, 0⟩, ⟨4/5, -1/25⟩), 23, 13⟩],
    [⟨(⟨7/10, 0⟩, ⟨3/10, 3/50⟩), 23, 20⟩, ⟨(⟨3/5, 0⟩, ⟨4/5, -1/25⟩), 17, 13⟩, ⟨(⟨3/5, 0⟩, ⟨1/5, 1/25⟩), 12, 8⟩, ⟨(⟨7/10, 0⟩, ⟨7/10, -3/50⟩), 13, 9⟩, ⟨(⟨4/5, 0⟩, ⟨1/5, 1/25⟩), 19, 14⟩, ⟨(⟨4/5, 0⟩, ⟨4/5, -1/25⟩), 24, 14⟩],
    [⟨(⟨9/10, 0⟩, ⟨3/10, 3/50⟩), 24, 21⟩, ⟨(⟨4/5, 0⟩, ⟨4/5, -1/25⟩), 18, 14⟩, ⟨(⟨4/5, 0⟩, ⟨1/5, 1/25⟩), 13, 14⟩, ⟨(⟨9/10, 0⟩, ⟨7/10, -3/50⟩), 14, 10⟩, ⟨(⟨1, 0⟩, ⟨1/5, 1/25⟩), 1, 15⟩, ⟨(⟨1, 0⟩, ⟨4/5, -1/25⟩), 25, 15⟩],
    [⟨(⟨0, 0⟩, ⟨2/5, 2/25⟩), 0, 22⟩, ⟨(⟨0, 0⟩, ⟨4/5, -1/25⟩), 15, 11⟩, ⟨(⟨1/10, 0⟩, ⟨3/10, 3/50⟩), 21, 17⟩, ⟨(⟨1/10, 0⟩, ⟨9/10, -1/50⟩), 26, 22⟩],
    [⟨(⟨1/5, 0⟩, ⟨2/5, 2/25⟩), 26, 23⟩, ⟨(⟨1/10, 0⟩, ⟨9/10, -1/50⟩), 20, 22⟩, ⟨(⟨1/10, 0⟩, ⟨3/10, 3/50⟩), 15, 17⟩, ⟨(⟨1/5, 0⟩, ⟨4/5, -1/25⟩), 16, 17⟩, ⟨(⟨3/10, 0⟩, ⟨3/10, 3/50⟩), 22, 17⟩, ⟨(⟨3/10, 0⟩, ⟨9/10, -1/50⟩), 27, 23⟩],
    [⟨(⟨2/5, 0⟩, ⟨2/5, 2/25⟩), 27, 24⟩, ⟨(⟨3/10, 0⟩, ⟨9/10, -1/50⟩), 21, 23⟩, ⟨(⟨3/10, 0⟩, ⟨3/10, 3/50⟩), 16, 17⟩, ⟨(⟨2/5, 0⟩, ⟨4/5, -1/25⟩), 17, 13⟩, ⟨(⟨1/2, 0⟩, ⟨3/10, 3/50⟩), 23, 13⟩, ⟨(⟨1/2, 0⟩, ⟨9/10, -1/50⟩), 28, 24⟩],
    [⟨(⟨3/5, 0⟩, ⟨2/5, 2/25⟩), 28, 25⟩, ⟨(⟨1/2, 0⟩, ⟨9/10, -1/50⟩), 22, 24⟩, ⟨(⟨1/2, 0⟩, ⟨3/10, 3/50⟩), 17, 13⟩, ⟨(⟨3/5, 0⟩, ⟨4/5, -1/25⟩), 18, 13⟩, ⟨(⟨7/10, 0⟩, ⟨3/10, 3/50⟩), 24, 20⟩, ⟨(⟨7/10, 0⟩, ⟨9/10, -1/50⟩), 29, 20⟩],
    [⟨(⟨4/5, 0⟩, ⟨2/5, 2/25⟩), 29, 20⟩, ⟨(⟨7/10, 0⟩, ⟨9/10, -1/50⟩), 23, 20⟩, ⟨(⟨7/10, 0⟩, ⟨3/10, 3/50⟩), 18, 20⟩, ⟨(⟨4/5, 0⟩, ⟨4/5, -1/25⟩), 19, 14⟩, ⟨(⟨9/10, 0⟩, ⟨3/10, 3/50⟩), 25, 21⟩, ⟨(⟨9/10, 0⟩, ⟨9/10, -1/50⟩), 30, 21⟩],
    [⟨(⟨9/10, 0⟩, ⟨9/10, -1/50⟩), 24, 21⟩, ⟨(⟨9/10, 0⟩, ⟨3/10, 3/50⟩), 19, 21⟩, ⟨(⟨1, 0⟩, ⟨4/5, -1/25⟩), 1, 15⟩, ⟨(⟨1, 0⟩, ⟨2/5, 2/25⟩), 30, 21⟩],
    [⟨(⟨0, 0⟩, ⟨2/5, 2/25⟩), 20, 22⟩, ⟨(⟨1/10, 0⟩, ⟨9/10, -1/50⟩), 21, 22⟩, ⟨(⟨1/5, 0⟩, ⟨2/5, 2/25⟩), 27, 23⟩, ⟨(⟨1/5, 0⟩, ⟨1, 0⟩), 3, 23⟩, ⟨(⟨0, 0⟩, ⟨1, 0⟩), 0, 22⟩],
    [⟨(⟨1/5, 0⟩, ⟨2/5, 2/25⟩), 21, 23⟩, ⟨(⟨3/10, 0⟩, ⟨9/10, -1/50⟩), 22, 23⟩, ⟨(⟨2/5, 0⟩, ⟨2/5, 2/25⟩), 28, 24⟩, ⟨(⟨2/5, 0⟩, ⟨1, 0⟩), 3, 24⟩, ⟨(⟨1/5, 0⟩, ⟨1, 0⟩), 26, 23⟩],
    [⟨(⟨2/5, 0⟩, ⟨2/5, 2/25⟩), 22, 24⟩, ⟨(⟨1/2, 0⟩, ⟨9/10, -1/50⟩), 23, 24⟩, ⟨(⟨3/5, 0⟩, ⟨2/5, 2/25⟩), 29, 25⟩, ⟨(⟨3/5, 0⟩, ⟨1, 0⟩), 3, 25⟩, ⟨(⟨2/5, 0⟩, ⟨1, 0⟩), 27, 24⟩],
    [⟨(⟨3/5, 0⟩, ⟨2/5, 2/25⟩), 23, 25⟩, ⟨(⟨7/10, 0⟩, ⟨9/10, -1/50⟩), 24, 20⟩, ⟨(⟨4/5, 0⟩, ⟨2/5, 2/25⟩), 30, 20⟩, ⟨(⟨4/5, 0⟩, ⟨1, 0⟩), 3, 26⟩, ⟨(⟨3/5, 0⟩, ⟨1, 0⟩), 28, 25⟩],
    [⟨(⟨4/5, 0⟩, ⟨2/5, 2/25⟩), 24, 20⟩, ⟨(⟨9/10, 0⟩, ⟨9/10, -1/50⟩), 25, 21⟩, ⟨(⟨1, 0⟩, ⟨2/5, 2/25⟩), 1, 21⟩, ⟨(⟨1, 0⟩, ⟨1, 0⟩), 3, 26⟩, ⟨(⟨4/5, 0⟩, ⟨1, 0⟩), 29, 26⟩]]
  x0 := (⟨0, 0⟩, ⟨0, 0⟩)

theorem cert27_ok : cert27.ok = true := by decide +kernel

/-- Exact candidate radius for p = 27. -/
noncomputable def R27 : ℝ := (-1/5 : ℝ) + (3/50 : ℝ) * Real.sqrt 30

/-- The 27 exact candidate centers (handoff order). -/
noncomputable def F27 : Fin 27 → Pt := ![
  ((1/10 : ℝ), (3/10 : ℝ) + (-1/25 : ℝ) * Real.sqrt 30),
  ((3/10 : ℝ), (3/10 : ℝ) + (-1/25 : ℝ) * Real.sqrt 30),
  ((1/2 : ℝ), (3/10 : ℝ) + (-1/25 : ℝ) * Real.sqrt 30),
  ((7/10 : ℝ), (3/10 : ℝ) + (-1/25 : ℝ) * Real.sqrt 30),
  ((9/10 : ℝ), (3/10 : ℝ) + (-1/25 : ℝ) * Real.sqrt 30),
  ((0 : ℝ), (2/5 : ℝ) + (-1/50 : ℝ) * Real.sqrt 30),
  ((1/5 : ℝ), (2/5 : ℝ) + (-1/50 : ℝ) * Real.sqrt 30),
  ((2/5 : ℝ), (2/5 : ℝ) + (-1/50 : ℝ) * Real.sqrt 30),
  ((3/5 : ℝ), (2/5 : ℝ) + (-1/50 : ℝ) * Real.sqrt 30),
  ((4/5 : ℝ), (2/5 : ℝ) + (-1/50 : ℝ) * Real.sqrt 30),
  ((1 : ℝ), (2/5 : ℝ) + (-1/50 : ℝ) * Real.sqrt 30),
  ((1/10 : ℝ), (1/2 : ℝ)),
  ((3/10 : ℝ), (1/2 : ℝ)),
  ((1/2 : ℝ), (1/2 : ℝ)),
  ((7/10 : ℝ), (1/2 : ℝ)),
  ((9/10 : ℝ), (1/2 : ℝ)),
  ((0 : ℝ), (3/5 : ℝ) + (1/50 : ℝ) * Real.sqrt 30),
  ((1/5 : ℝ), (3/5 : ℝ) + (1/50 : ℝ) * Real.sqrt 30),
  ((2/5 : ℝ), (3/5 : ℝ) + (1/50 : ℝ) * Real.sqrt 30),
  ((3/5 : ℝ), (3/5 : ℝ) + (1/50 : ℝ) * Real.sqrt 30),
  ((4/5 : ℝ), (3/5 : ℝ) + (1/50 : ℝ) * Real.sqrt 30),
  ((1 : ℝ), (3/5 : ℝ) + (1/50 : ℝ) * Real.sqrt 30),
  ((1/10 : ℝ), (7/10 : ℝ) + (1/25 : ℝ) * Real.sqrt 30),
  ((3/10 : ℝ), (7/10 : ℝ) + (1/25 : ℝ) * Real.sqrt 30),
  ((1/2 : ℝ), (7/10 : ℝ) + (1/25 : ℝ) * Real.sqrt 30),
  ((7/10 : ℝ), (7/10 : ℝ) + (1/25 : ℝ) * Real.sqrt 30),
  ((9/10 : ℝ), (7/10 : ℝ) + (1/25 : ℝ) * Real.sqrt 30)]

lemma R27_eq : cert27.Rv = R27 := by
  show QD.val 30 ⟨-1/5, 3/50⟩ = R27
  unfold QD.val R27; push_cast; ring

lemma F27_eq : cert27.F = F27 := by
  funext i
  fin_cases i
  · show pv 30 (⟨1/10, 0⟩, ⟨3/10, -1/25⟩) = ((1/10 : ℝ), (3/10 : ℝ) + (-1/25 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨3/10, 0⟩, ⟨3/10, -1/25⟩) = ((3/10 : ℝ), (3/10 : ℝ) + (-1/25 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨1/2, 0⟩, ⟨3/10, -1/25⟩) = ((1/2 : ℝ), (3/10 : ℝ) + (-1/25 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨7/10, 0⟩, ⟨3/10, -1/25⟩) = ((7/10 : ℝ), (3/10 : ℝ) + (-1/25 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨9/10, 0⟩, ⟨3/10, -1/25⟩) = ((9/10 : ℝ), (3/10 : ℝ) + (-1/25 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨0, 0⟩, ⟨2/5, -1/50⟩) = ((0 : ℝ), (2/5 : ℝ) + (-1/50 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨1/5, 0⟩, ⟨2/5, -1/50⟩) = ((1/5 : ℝ), (2/5 : ℝ) + (-1/50 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨2/5, 0⟩, ⟨2/5, -1/50⟩) = ((2/5 : ℝ), (2/5 : ℝ) + (-1/50 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨3/5, 0⟩, ⟨2/5, -1/50⟩) = ((3/5 : ℝ), (2/5 : ℝ) + (-1/50 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨4/5, 0⟩, ⟨2/5, -1/50⟩) = ((4/5 : ℝ), (2/5 : ℝ) + (-1/50 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨1, 0⟩, ⟨2/5, -1/50⟩) = ((1 : ℝ), (2/5 : ℝ) + (-1/50 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨1/10, 0⟩, ⟨1/2, 0⟩) = ((1/10 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨3/10, 0⟩, ⟨1/2, 0⟩) = ((3/10 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨1/2, 0⟩, ⟨1/2, 0⟩) = ((1/2 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨7/10, 0⟩, ⟨1/2, 0⟩) = ((7/10 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨9/10, 0⟩, ⟨1/2, 0⟩) = ((9/10 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨0, 0⟩, ⟨3/5, 1/50⟩) = ((0 : ℝ), (3/5 : ℝ) + (1/50 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨1/5, 0⟩, ⟨3/5, 1/50⟩) = ((1/5 : ℝ), (3/5 : ℝ) + (1/50 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨2/5, 0⟩, ⟨3/5, 1/50⟩) = ((2/5 : ℝ), (3/5 : ℝ) + (1/50 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨3/5, 0⟩, ⟨3/5, 1/50⟩) = ((3/5 : ℝ), (3/5 : ℝ) + (1/50 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨4/5, 0⟩, ⟨3/5, 1/50⟩) = ((4/5 : ℝ), (3/5 : ℝ) + (1/50 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨1, 0⟩, ⟨3/5, 1/50⟩) = ((1 : ℝ), (3/5 : ℝ) + (1/50 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨1/10, 0⟩, ⟨7/10, 1/25⟩) = ((1/10 : ℝ), (7/10 : ℝ) + (1/25 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨3/10, 0⟩, ⟨7/10, 1/25⟩) = ((3/10 : ℝ), (7/10 : ℝ) + (1/25 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨1/2, 0⟩, ⟨7/10, 1/25⟩) = ((1/2 : ℝ), (7/10 : ℝ) + (1/25 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨7/10, 0⟩, ⟨7/10, 1/25⟩) = ((7/10 : ℝ), (7/10 : ℝ) + (1/25 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 30 (⟨9/10, 0⟩, ⟨7/10, 1/25⟩) = ((9/10 : ℝ), (7/10 : ℝ) + (1/25 : ℝ) * Real.sqrt 30)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring

/-- **T1 (p = 27)**: the centers lie in `Q` and `R27` is exactly the covering radius
of the candidate. -/
theorem p27_T1 : (∀ i, F27 i ∈ Q) ∧ IsLeast {r : ℝ | Cover Q F27 r} R27 := by
  rw [← F27_eq, ← R27_eq]; exact cert27.T1 cert27_ok

/-- Upper bound `rho 27 Q ≤ R27`. -/
theorem p27_ub : rho 27 Q ≤ R27 := by
  rw [← R27_eq]; exact cert27.ub cert27_ok

/-- **T2 (p = 27)**: every finite subset of `Q` has `27`-center radius `< R27`. -/
theorem p27_T2 : ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 27 (V : Set Pt) < R27 := by
  intro V hV; rw [← R27_eq]; exact cert27.T2 cert27_ok V hV

/-- **T3 (p = 27)**: conditional finite non-attainment. -/
theorem p27_T3 : rho 27 Q = R27 →
    ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 27 (V : Set Pt) < rho 27 Q := by
  intro hQ V hV; rw [hQ]; exact p27_T2 V hV

/-- **Main theorem for p = 27** (T1, upper bound, T2, T3). -/
theorem p27_main :
    ((∀ i, F27 i ∈ Q) ∧ IsLeast {r : ℝ | Cover Q F27 r} R27) ∧ rho 27 Q ≤ R27 ∧
    (∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 27 (V : Set Pt) < R27) ∧
    (rho 27 Q = R27 →
      ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 27 (V : Set Pt) < rho 27 Q) :=
  ⟨p27_T1, p27_ub, p27_T2, p27_T3⟩

end QH

/-! ===== part `DataP45.lean.part` (sha256 50df555516bc5b6d...) ===== -/

namespace QH

/-! ## p = 45: candidate `stagger_6_7` (handoff `p045/candidate_0.json`), d = 43 -/

/-- Certificate for p = 45 (generated by `generators/emit.py`; untrusted, re-checked
by `decide +kernel`). -/
def cert45 : Cert where
  d := 43
  np := 45
  cs := [(⟨1/12, 0⟩, ⟨2/7, -1/28⟩),
    (⟨1/4, 0⟩, ⟨2/7, -1/28⟩),
    (⟨5/12, 0⟩, ⟨2/7, -1/28⟩),
    (⟨7/12, 0⟩, ⟨2/7, -1/28⟩),
    (⟨3/4, 0⟩, ⟨2/7, -1/28⟩),
    (⟨11/12, 0⟩, ⟨2/7, -1/28⟩),
    (⟨0, 0⟩, ⟨5/14, -1/42⟩),
    (⟨1/6, 0⟩, ⟨5/14, -1/42⟩),
    (⟨1/3, 0⟩, ⟨5/14, -1/42⟩),
    (⟨1/2, 0⟩, ⟨5/14, -1/42⟩),
    (⟨2/3, 0⟩, ⟨5/14, -1/42⟩),
    (⟨5/6, 0⟩, ⟨5/14, -1/42⟩),
    (⟨1, 0⟩, ⟨5/14, -1/42⟩),
    (⟨1/12, 0⟩, ⟨3/7, -1/84⟩),
    (⟨1/4, 0⟩, ⟨3/7, -1/84⟩),
    (⟨5/12, 0⟩, ⟨3/7, -1/84⟩),
    (⟨7/12, 0⟩, ⟨3/7, -1/84⟩),
    (⟨3/4, 0⟩, ⟨3/7, -1/84⟩),
    (⟨11/12, 0⟩, ⟨3/7, -1/84⟩),
    (⟨0, 0⟩, ⟨1/2, 0⟩),
    (⟨1/6, 0⟩, ⟨1/2, 0⟩),
    (⟨1/3, 0⟩, ⟨1/2, 0⟩),
    (⟨1/2, 0⟩, ⟨1/2, 0⟩),
    (⟨2/3, 0⟩, ⟨1/2, 0⟩),
    (⟨5/6, 0⟩, ⟨1/2, 0⟩),
    (⟨1, 0⟩, ⟨1/2, 0⟩),
    (⟨1/12, 0⟩, ⟨4/7, 1/84⟩),
    (⟨1/4, 0⟩, ⟨4/7, 1/84⟩),
    (⟨5/12, 0⟩, ⟨4/7, 1/84⟩),
    (⟨7/12, 0⟩, ⟨4/7, 1/84⟩),
    (⟨3/4, 0⟩, ⟨4/7, 1/84⟩),
    (⟨11/12, 0⟩, ⟨4/7, 1/84⟩),
    (⟨0, 0⟩, ⟨9/14, 1/42⟩),
    (⟨1/6, 0⟩, ⟨9/14, 1/42⟩),
    (⟨1/3, 0⟩, ⟨9/14, 1/42⟩),
    (⟨1/2, 0⟩, ⟨9/14, 1/42⟩),
    (⟨2/3, 0⟩, ⟨9/14, 1/42⟩),
    (⟨5/6, 0⟩, ⟨9/14, 1/42⟩),
    (⟨1, 0⟩, ⟨9/14, 1/42⟩),
    (⟨1/12, 0⟩, ⟨5/7, 1/28⟩),
    (⟨1/4, 0⟩, ⟨5/7, 1/28⟩),
    (⟨5/12, 0⟩, ⟨5/7, 1/28⟩),
    (⟨7/12, 0⟩, ⟨5/7, 1/28⟩),
    (⟨3/4, 0⟩, ⟨5/7, 1/28⟩),
    (⟨11/12, 0⟩, ⟨5/7, 1/28⟩)]
  us := [(⟨-1/14, -1/84⟩, ⟨1/12, 0⟩),
    (⟨-1/14, -1/84⟩, ⟨1/12, 0⟩),
    (⟨-1/14, -1/84⟩, ⟨1/12, 0⟩),
    (⟨-1/14, -1/84⟩, ⟨1/12, 0⟩),
    (⟨-1/14, -1/84⟩, ⟨1/12, 0⟩),
    (⟨0, 0⟩, ⟨-1/6, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨-1/14, -1/84⟩, ⟨1/12, 0⟩),
    (⟨-1/14, -1/84⟩, ⟨-1/12, 0⟩),
    (⟨-1/14, -1/84⟩, ⟨-1/12, 0⟩),
    (⟨-1/14, -1/84⟩, ⟨-1/12, 0⟩),
    (⟨-1/14, -1/84⟩, ⟨-1/12, 0⟩),
    (⟨-1/14, -1/84⟩, ⟨-1/12, 0⟩),
    (⟨-1/14, -1/84⟩, ⟨-1/12, 0⟩),
    (⟨1/14, 1/84⟩, ⟨1/12, 0⟩),
    (⟨1/14, 1/84⟩, ⟨1/12, 0⟩),
    (⟨1/14, 1/84⟩, ⟨1/12, 0⟩),
    (⟨1/14, 1/84⟩, ⟨1/12, 0⟩),
    (⟨1/14, 1/84⟩, ⟨1/12, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨-1/14, -1/84⟩, ⟨-1/12, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨1/6, 0⟩),
    (⟨0, 0⟩, ⟨1/6, 0⟩),
    (⟨1/14, 1/84⟩, ⟨1/12, 0⟩),
    (⟨1/14, 1/84⟩, ⟨1/12, 0⟩),
    (⟨1/14, 1/84⟩, ⟨-1/12, 0⟩),
    (⟨1/14, 1/84⟩, ⟨-1/12, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨-1/14, -1/84⟩, ⟨1/12, 0⟩),
    (⟨-1/14, -1/84⟩, ⟨1/12, 0⟩),
    (⟨-1/14, -1/84⟩, ⟨-1/12, 0⟩),
    (⟨-1/14, -1/84⟩, ⟨-1/12, 0⟩),
    (⟨-1/14, -1/84⟩, ⟨-1/12, 0⟩),
    (⟨-1/14, -1/84⟩, ⟨-1/12, 0⟩),
    (⟨-1/14, -1/84⟩, ⟨-1/12, 0⟩),
    (⟨0, 0⟩, ⟨1/6, 0⟩)]
  R := ⟨-3/14, 1/21⟩
  cells := [
    [⟨(⟨1/12, 0⟩, ⟨1/14, 1/84⟩), 10, 0⟩, ⟨(⟨0, 0⟩, ⟨4/7, -1/14⟩), 0, 0⟩, ⟨(⟨0, 0⟩, ⟨0, 0⟩), 2, 0⟩, ⟨(⟨1/6, 0⟩, ⟨0, 0⟩), 5, 1⟩, ⟨(⟨1/6, 0⟩, ⟨4/7, -1/14⟩), 11, 1⟩],
    [⟨(⟨1/4, 0⟩, ⟨1/14, 1/84⟩), 11, 1⟩, ⟨(⟨1/6, 0⟩, ⟨4/7, -1/14⟩), 4, 1⟩, ⟨(⟨1/6, 0⟩, ⟨0, 0⟩), 2, 1⟩, ⟨(⟨1/3, 0⟩, ⟨0, 0⟩), 6, 2⟩, ⟨(⟨1/3, 0⟩, ⟨4/7, -1/14⟩), 12, 2⟩],
    [⟨(⟨5/12, 0⟩, ⟨1/14, 1/84⟩), 12, 2⟩, ⟨(⟨1/3, 0⟩, ⟨4/7, -1/14⟩), 5, 2⟩, ⟨(⟨1/3, 0⟩, ⟨0, 0⟩), 2, 2⟩, ⟨(⟨1/2, 0⟩, ⟨0, 0⟩), 7, 3⟩, ⟨(⟨1/2, 0⟩, ⟨4/7, -1/14⟩), 13, 3⟩],
    [⟨(⟨7/12, 0⟩, ⟨1/14, 1/84⟩), 13, 3⟩, ⟨(⟨1/2, 0⟩, ⟨4/7, -1/14⟩), 6, 3⟩, ⟨(⟨1/2, 0⟩, ⟨0, 0⟩), 2, 3⟩, ⟨(⟨2/3, 0⟩, ⟨0, 0⟩), 8, 4⟩, ⟨(⟨2/3, 0⟩, ⟨4/7, -1/14⟩), 14, 4⟩],
    [⟨(⟨3/4, 0⟩, ⟨1/14, 1/84⟩), 14, 11⟩, ⟨(⟨2/3, 0⟩, ⟨4/7, -1/14⟩), 7, 4⟩, ⟨(⟨2/3, 0⟩, ⟨0, 0⟩), 2, 4⟩, ⟨(⟨5/6, 0⟩, ⟨0, 0⟩), 9, 5⟩, ⟨(⟨5/6, 0⟩, ⟨4/7, -1/14⟩), 15, 11⟩],
    [⟨(⟨11/12, 0⟩, ⟨1/14, 1/84⟩), 15, 12⟩, ⟨(⟨5/6, 0⟩, ⟨4/7, -1/14⟩), 8, 11⟩, ⟨(⟨5/6, 0⟩, ⟨0, 0⟩), 2, 5⟩, ⟨(⟨1, 0⟩, ⟨0, 0⟩), 1, 5⟩, ⟨(⟨1, 0⟩, ⟨4/7, -1/14⟩), 16, 12⟩],
    [⟨(⟨0, 0⟩, ⟨1/7, 1/42⟩), 0, 13⟩, ⟨(⟨0, 0⟩, ⟨4/7, -1/14⟩), 4, 0⟩, ⟨(⟨1/12, 0⟩, ⟨1/14, 1/84⟩), 11, 0⟩, ⟨(⟨1/12, 0⟩, ⟨9/14, -5/84⟩), 17, 13⟩],
    [⟨(⟨1/6, 0⟩, ⟨1/7, 1/42⟩), 17, 14⟩, ⟨(⟨1/12, 0⟩, ⟨9/14, -5/84⟩), 10, 13⟩, ⟨(⟨1/12, 0⟩, ⟨1/14, 1/84⟩), 4, 0⟩, ⟨(⟨1/6, 0⟩, ⟨4/7, -1/14⟩), 5, 1⟩, ⟨(⟨1/4, 0⟩, ⟨1/14, 1/84⟩), 12, 1⟩, ⟨(⟨1/4, 0⟩, ⟨9/14, -5/84⟩), 18, 14⟩],
    [⟨(⟨1/3, 0⟩, ⟨1/7, 1/42⟩), 18, 15⟩, ⟨(⟨1/4, 0⟩, ⟨9/14, -5/84⟩), 11, 14⟩, ⟨(⟨1/4, 0⟩, ⟨1/14, 1/84⟩), 5, 1⟩, ⟨(⟨1/3, 0⟩, ⟨4/7, -1/14⟩), 6, 2⟩, ⟨(⟨5/12, 0⟩, ⟨1/14, 1/84⟩), 13, 2⟩, ⟨(⟨5/12, 0⟩, ⟨9/14, -5/84⟩), 19, 15⟩],
    [⟨(⟨1/2, 0⟩, ⟨1/7, 1/42⟩), 19, 16⟩, ⟨(⟨5/12, 0⟩, ⟨9/14, -5/84⟩), 12, 15⟩, ⟨(⟨5/12, 0⟩, ⟨1/14, 1/84⟩), 6, 2⟩, ⟨(⟨1/2, 0⟩, ⟨4/7, -1/14⟩), 7, 3⟩, ⟨(⟨7/12, 0⟩, ⟨1/14, 1/84⟩), 14, 3⟩, ⟨(⟨7/12, 0⟩, ⟨9/14, -5/84⟩), 20, 10⟩],
    [⟨(⟨2/3, 0⟩, ⟨1/7, 1/42⟩), 20, 10⟩, ⟨(⟨7/12, 0⟩, ⟨9/14, -5/84⟩), 13, 10⟩, ⟨(⟨7/12, 0⟩, ⟨1/14, 1/84⟩), 7, 3⟩, ⟨(⟨2/3, 0⟩, ⟨4/7, -1/14⟩), 8, 4⟩, ⟨(⟨3/4, 0⟩, ⟨1/14, 1/84⟩), 15, 11⟩, ⟨(⟨3/4, 0⟩, ⟨9/14, -5/84⟩), 21, 11⟩],
    [⟨(⟨5/6, 0⟩, ⟨1/7, 1/42⟩), 21, 17⟩, ⟨(⟨3/4, 0⟩, ⟨9/14, -5/84⟩), 14, 11⟩, ⟨(⟨3/4, 0⟩, ⟨1/14, 1/84⟩), 8, 11⟩, ⟨(⟨5/6, 0⟩, ⟨4/7, -1/14⟩), 9, 11⟩, ⟨(⟨11/12, 0⟩, ⟨1/14, 1/84⟩), 16, 12⟩, ⟨(⟨11/12, 0⟩, ⟨9/14, -5/84⟩), 22, 12⟩],
    [⟨(⟨11/12, 0⟩, ⟨9/14, -5/84⟩), 15, 12⟩, ⟨(⟨11/12, 0⟩, ⟨1/14, 1/84⟩), 9, 12⟩, ⟨(⟨1, 0⟩, ⟨4/7, -1/14⟩), 1, 12⟩, ⟨(⟨1, 0⟩, ⟨1/7, 1/42⟩), 22, 18⟩],
    [⟨(⟨1/12, 0⟩, ⟨3/14, 1/28⟩), 23, 19⟩, ⟨(⟨0, 0⟩, ⟨5/7, -1/21⟩), 0, 13⟩, ⟨(⟨0, 0⟩, ⟨1/7, 1/42⟩), 10, 13⟩, ⟨(⟨1/12, 0⟩, ⟨9/14, -5/84⟩), 11, 13⟩, ⟨(⟨1/6, 0⟩, ⟨1/7, 1/42⟩), 18, 14⟩, ⟨(⟨1/6, 0⟩, ⟨5/7, -1/21⟩), 24, 14⟩],
    [⟨(⟨1/4, 0⟩, ⟨3/14, 1/28⟩), 24, 20⟩, ⟨(⟨1/6, 0⟩, ⟨5/7, -1/21⟩), 17, 14⟩, ⟨(⟨1/6, 0⟩, ⟨1/7, 1/42⟩), 11, 14⟩, ⟨(⟨1/4, 0⟩, ⟨9/14, -5/84⟩), 12, 14⟩, ⟨(⟨1/3, 0⟩, ⟨1/7, 1/42⟩), 19, 15⟩, ⟨(⟨1/3, 0⟩, ⟨5/7, -1/21⟩), 25, 15⟩],
    [⟨(⟨5/12, 0⟩, ⟨3/14, 1/28⟩), 25, 21⟩, ⟨(⟨1/3, 0⟩, ⟨5/7, -1/21⟩), 18, 15⟩, ⟨(⟨1/3, 0⟩, ⟨1/7, 1/42⟩), 12, 15⟩, ⟨(⟨5/12, 0⟩, ⟨9/14, -5/84⟩), 13, 15⟩, ⟨(⟨1/2, 0⟩, ⟨1/7, 1/42⟩), 20, 16⟩, ⟨(⟨1/2, 0⟩, ⟨5/7, -1/21⟩), 26, 16⟩],
    [⟨(⟨7/12, 0⟩, ⟨3/14, 1/28⟩), 26, 23⟩, ⟨(⟨1/2, 0⟩, ⟨5/7, -1/21⟩), 19, 16⟩, ⟨(⟨1/2, 0⟩, ⟨1/7, 1/42⟩), 13, 16⟩, ⟨(⟨7/12, 0⟩, ⟨9/14, -5/84⟩), 14, 10⟩, ⟨(⟨2/3, 0⟩, ⟨1/7, 1/42⟩), 21, 10⟩, ⟨(⟨2/3, 0⟩, ⟨5/7, -1/21⟩), 27, 23⟩],
    [⟨(⟨3/4, 0⟩, ⟨3/14, 1/28⟩), 27, 17⟩, ⟨(⟨2/3, 0⟩, ⟨5/7, -1/21⟩), 20, 23⟩, ⟨(⟨2/3, 0⟩, ⟨1/7, 1/42⟩), 14, 10⟩, ⟨(⟨3/4, 0⟩, ⟨9/14, -5/84⟩), 15, 11⟩, ⟨(⟨5/6, 0⟩, ⟨1/7, 1/42⟩), 22, 17⟩, ⟨(⟨5/6, 0⟩, ⟨5/7, -1/21⟩), 28, 17⟩],
    [⟨(⟨11/12, 0⟩, ⟨3/14, 1/28⟩), 28, 18⟩, ⟨(⟨5/6, 0⟩, ⟨5/7, -1/21⟩), 21, 17⟩, ⟨(⟨5/6, 0⟩, ⟨1/7, 1/42⟩), 15, 17⟩, ⟨(⟨11/12, 0⟩, ⟨9/14, -5/84⟩), 16, 12⟩, ⟨(⟨1, 0⟩, ⟨1/7, 1/42⟩), 1, 18⟩, ⟨(⟨1, 0⟩, ⟨5/7, -1/21⟩), 29, 18⟩],
    [⟨(⟨0, 0⟩, ⟨2/7, 1/21⟩), 0, 19⟩, ⟨(⟨0, 0⟩, ⟨5/7, -1/21⟩), 17, 13⟩, ⟨(⟨1/12, 0⟩, ⟨3/14, 1/28⟩), 24, 19⟩, ⟨(⟨1/12, 0⟩, ⟨11/14, -1/28⟩), 30, 19⟩],
    [⟨(⟨1/6, 0⟩, ⟨2/7, 1/21⟩), 30, 20⟩, ⟨(⟨1/12, 0⟩, ⟨11/14, -1/28⟩), 23, 19⟩, ⟨(⟨1/12, 0⟩, ⟨3/14, 1/28⟩), 17, 19⟩, ⟨(⟨1/6, 0⟩, ⟨5/7, -1/21⟩), 18, 14⟩, ⟨(⟨1/4, 0⟩, ⟨3/14, 1/28⟩), 25, 20⟩, ⟨(⟨1/4, 0⟩, ⟨11/14, -1/28⟩), 31, 20⟩],
    [⟨(⟨1/3, 0⟩, ⟨2/7, 1/21⟩), 31, 21⟩, ⟨(⟨1/4, 0⟩, ⟨11/14, -1/28⟩), 24, 20⟩, ⟨(⟨1/4, 0⟩, ⟨3/14, 1/28⟩), 18, 20⟩, ⟨(⟨1/3, 0⟩, ⟨5/7, -1/21⟩), 19, 15⟩, ⟨(⟨5/12, 0⟩, ⟨3/14, 1/28⟩), 26, 21⟩, ⟨(⟨5/12, 0⟩, ⟨11/14, -1/28⟩), 32, 21⟩],
    [⟨(⟨1/2, 0⟩, ⟨2/7, 1/21⟩), 32, 28⟩, ⟨(⟨5/12, 0⟩, ⟨11/14, -1/28⟩), 25, 21⟩, ⟨(⟨5/12, 0⟩, ⟨3/14, 1/28⟩), 19, 21⟩, ⟨(⟨1/2, 0⟩, ⟨5/7, -1/21⟩), 20, 16⟩, ⟨(⟨7/12, 0⟩, ⟨3/14, 1/28⟩), 27, 23⟩, ⟨(⟨7/12, 0⟩, ⟨11/14, -1/28⟩), 33, 23⟩],
    [⟨(⟨2/3, 0⟩, ⟨2/7, 1/21⟩), 33, 29⟩, ⟨(⟨7/12, 0⟩, ⟨11/14, -1/28⟩), 26, 23⟩, ⟨(⟨7/12, 0⟩, ⟨3/14, 1/28⟩), 20, 23⟩, ⟨(⟨2/3, 0⟩, ⟨5/7, -1/21⟩), 21, 23⟩, ⟨(⟨3/4, 0⟩, ⟨3/14, 1/28⟩), 28, 17⟩, ⟨(⟨3/4, 0⟩, ⟨11/14, -1/28⟩), 34, 30⟩],
    [⟨(⟨5/6, 0⟩, ⟨2/7, 1/21⟩), 34, 30⟩, ⟨(⟨3/4, 0⟩, ⟨11/14, -1/28⟩), 27, 30⟩, ⟨(⟨3/4, 0⟩, ⟨3/14, 1/28⟩), 21, 17⟩, ⟨(⟨5/6, 0⟩, ⟨5/7, -1/21⟩), 22, 17⟩, ⟨(⟨11/12, 0⟩, ⟨3/14, 1/28⟩), 29, 18⟩, ⟨(⟨11/12, 0⟩, ⟨11/14, -1/28⟩), 35, 31⟩],
    [⟨(⟨11/12, 0⟩, ⟨11/14, -1/28⟩), 28, 31⟩, ⟨(⟨11/12, 0⟩, ⟨3/14, 1/28⟩), 22, 18⟩, ⟨(⟨1, 0⟩, ⟨5/7, -1/21⟩), 1, 18⟩, ⟨(⟨1, 0⟩, ⟨2/7, 1/21⟩), 35, 31⟩],
    [⟨(⟨1/12, 0⟩, ⟨5/14, 5/84⟩), 36, 26⟩, ⟨(⟨0, 0⟩, ⟨6/7, -1/42⟩), 0, 26⟩, ⟨(⟨0, 0⟩, ⟨2/7, 1/21⟩), 23, 19⟩, ⟨(⟨1/12, 0⟩, ⟨11/14, -1/28⟩), 24, 19⟩, ⟨(⟨1/6, 0⟩, ⟨2/7, 1/21⟩), 31, 20⟩, ⟨(⟨1/6, 0⟩, ⟨6/7, -1/42⟩), 37, 26⟩],
    [⟨(⟨1/4, 0⟩, ⟨5/14, 5/84⟩), 37, 27⟩, ⟨(⟨1/6, 0⟩, ⟨6/7, -1/42⟩), 30, 26⟩, ⟨(⟨1/6, 0⟩, ⟨2/7, 1/21⟩), 24, 20⟩, ⟨(⟨1/4, 0⟩, ⟨11/14, -1/28⟩), 25, 20⟩, ⟨(⟨1/3, 0⟩, ⟨2/7, 1/21⟩), 32, 21⟩, ⟨(⟨1/3, 0⟩, ⟨6/7, -1/42⟩), 38, 27⟩],
    [⟨(⟨5/12, 0⟩, ⟨5/14, 5/84⟩), 38, 28⟩, ⟨(⟨1/3, 0⟩, ⟨6/7, -1/42⟩), 31, 27⟩, ⟨(⟨1/3, 0⟩, ⟨2/7, 1/21⟩), 25, 21⟩, ⟨(⟨5/12, 0⟩, ⟨11/14, -1/28⟩), 26, 21⟩, ⟨(⟨1/2, 0⟩, ⟨2/7, 1/21⟩), 33, 28⟩, ⟨(⟨1/2, 0⟩, ⟨6/7, -1/42⟩), 39, 28⟩],
    [⟨(⟨7/12, 0⟩, ⟨5/14, 5/84⟩), 39, 29⟩, ⟨(⟨1/2, 0⟩, ⟨6/7, -1/42⟩), 32, 28⟩, ⟨(⟨1/2, 0⟩, ⟨2/7, 1/21⟩), 26, 28⟩, ⟨(⟨7/12, 0⟩, ⟨11/14, -1/28⟩), 27, 23⟩, ⟨(⟨2/3, 0⟩, ⟨2/7, 1/21⟩), 34, 29⟩, ⟨(⟨2/3, 0⟩, ⟨6/7, -1/42⟩), 40, 29⟩],
    [⟨(⟨3/4, 0⟩, ⟨5/14, 5/84⟩), 40, 37⟩, ⟨(⟨2/3, 0⟩, ⟨6/7, -1/42⟩), 33, 29⟩, ⟨(⟨2/3, 0⟩, ⟨2/7, 1/21⟩), 27, 29⟩, ⟨(⟨3/4, 0⟩, ⟨11/14, -1/28⟩), 28, 30⟩, ⟨(⟨5/6, 0⟩, ⟨2/7, 1/21⟩), 35, 30⟩, ⟨(⟨5/6, 0⟩, ⟨6/7, -1/42⟩), 41, 30⟩],
    [⟨(⟨11/12, 0⟩, ⟨5/14, 5/84⟩), 41, 38⟩, ⟨(⟨5/6, 0⟩, ⟨6/7, -1/42⟩), 34, 30⟩, ⟨(⟨5/6, 0⟩, ⟨2/7, 1/21⟩), 28, 30⟩, ⟨(⟨11/12, 0⟩, ⟨11/14, -1/28⟩), 29, 31⟩, ⟨(⟨1, 0⟩, ⟨2/7, 1/21⟩), 1, 31⟩, ⟨(⟨1, 0⟩, ⟨6/7, -1/42⟩), 42, 31⟩],
    [⟨(⟨0, 0⟩, ⟨3/7, 1/14⟩), 0, 39⟩, ⟨(⟨0, 0⟩, ⟨6/7, -1/42⟩), 30, 26⟩, ⟨(⟨1/12, 0⟩, ⟨5/14, 5/84⟩), 37, 26⟩, ⟨(⟨1/12, 0⟩, ⟨13/14, -1/84⟩), 43, 39⟩],
    [⟨(⟨1/6, 0⟩, ⟨3/7, 1/14⟩), 43, 40⟩, ⟨(⟨1/12, 0⟩, ⟨13/14, -1/84⟩), 36, 39⟩, ⟨(⟨1/12, 0⟩, ⟨5/14, 5/84⟩), 30, 26⟩, ⟨(⟨1/6, 0⟩, ⟨6/7, -1/42⟩), 31, 26⟩, ⟨(⟨1/4, 0⟩, ⟨5/14, 5/84⟩), 38, 27⟩, ⟨(⟨1/4, 0⟩, ⟨13/14, -1/84⟩), 44, 40⟩],
    [⟨(⟨1/3, 0⟩, ⟨3/7, 1/14⟩), 44, 41⟩, ⟨(⟨1/4, 0⟩, ⟨13/14, -1/84⟩), 37, 40⟩, ⟨(⟨1/4, 0⟩, ⟨5/14, 5/84⟩), 31, 27⟩, ⟨(⟨1/3, 0⟩, ⟨6/7, -1/42⟩), 32, 27⟩, ⟨(⟨5/12, 0⟩, ⟨5/14, 5/84⟩), 39, 28⟩, ⟨(⟨5/12, 0⟩, ⟨13/14, -1/84⟩), 45, 41⟩],
    [⟨(⟨1/2, 0⟩, ⟨3/7, 1/14⟩), 45, 42⟩, ⟨(⟨5/12, 0⟩, ⟨13/14, -1/84⟩), 38, 41⟩, ⟨(⟨5/12, 0⟩, ⟨5/14, 5/84⟩), 32, 28⟩, ⟨(⟨1/2, 0⟩, ⟨6/7, -1/42⟩), 33, 28⟩, ⟨(⟨7/12, 0⟩, ⟨5/14, 5/84⟩), 40, 29⟩, ⟨(⟨7/12, 0⟩, ⟨13/14, -1/84⟩), 46, 42⟩],
    [⟨(⟨2/3, 0⟩, ⟨3/7, 1/14⟩), 46, 43⟩, ⟨(⟨7/12, 0⟩, ⟨13/14, -1/84⟩), 39, 42⟩, ⟨(⟨7/12, 0⟩, ⟨5/14, 5/84⟩), 33, 29⟩, ⟨(⟨2/3, 0⟩, ⟨6/7, -1/42⟩), 34, 29⟩, ⟨(⟨3/4, 0⟩, ⟨5/14, 5/84⟩), 41, 37⟩, ⟨(⟨3/4, 0⟩, ⟨13/14, -1/84⟩), 47, 37⟩],
    [⟨(⟨5/6, 0⟩, ⟨3/7, 1/14⟩), 47, 37⟩, ⟨(⟨3/4, 0⟩, ⟨13/14, -1/84⟩), 40, 37⟩, ⟨(⟨3/4, 0⟩, ⟨5/14, 5/84⟩), 34, 37⟩, ⟨(⟨5/6, 0⟩, ⟨6/7, -1/42⟩), 35, 30⟩, ⟨(⟨11/12, 0⟩, ⟨5/14, 5/84⟩), 42, 38⟩, ⟨(⟨11/12, 0⟩, ⟨13/14, -1/84⟩), 48, 38⟩],
    [⟨(⟨11/12, 0⟩, ⟨13/14, -1/84⟩), 41, 38⟩, ⟨(⟨11/12, 0⟩, ⟨5/14, 5/84⟩), 35, 38⟩, ⟨(⟨1, 0⟩, ⟨6/7, -1/42⟩), 1, 31⟩, ⟨(⟨1, 0⟩, ⟨3/7, 1/14⟩), 48, 38⟩],
    [⟨(⟨0, 0⟩, ⟨3/7, 1/14⟩), 36, 39⟩, ⟨(⟨1/12, 0⟩, ⟨13/14, -1/84⟩), 37, 39⟩, ⟨(⟨1/6, 0⟩, ⟨3/7, 1/14⟩), 44, 40⟩, ⟨(⟨1/6, 0⟩, ⟨1, 0⟩), 3, 40⟩, ⟨(⟨0, 0⟩, ⟨1, 0⟩), 0, 39⟩],
    [⟨(⟨1/6, 0⟩, ⟨3/7, 1/14⟩), 37, 40⟩, ⟨(⟨1/4, 0⟩, ⟨13/14, -1/84⟩), 38, 40⟩, ⟨(⟨1/3, 0⟩, ⟨3/7, 1/14⟩), 45, 41⟩, ⟨(⟨1/3, 0⟩, ⟨1, 0⟩), 3, 41⟩, ⟨(⟨1/6, 0⟩, ⟨1, 0⟩), 43, 40⟩],
    [⟨(⟨1/3, 0⟩, ⟨3/7, 1/14⟩), 38, 41⟩, ⟨(⟨5/12, 0⟩, ⟨13/14, -1/84⟩), 39, 41⟩, ⟨(⟨1/2, 0⟩, ⟨3/7, 1/14⟩), 46, 42⟩, ⟨(⟨1/2, 0⟩, ⟨1, 0⟩), 3, 42⟩, ⟨(⟨1/3, 0⟩, ⟨1, 0⟩), 44, 41⟩],
    [⟨(⟨1/2, 0⟩, ⟨3/7, 1/14⟩), 39, 42⟩, ⟨(⟨7/12, 0⟩, ⟨13/14, -1/84⟩), 40, 42⟩, ⟨(⟨2/3, 0⟩, ⟨3/7, 1/14⟩), 47, 43⟩, ⟨(⟨2/3, 0⟩, ⟨1, 0⟩), 3, 43⟩, ⟨(⟨1/2, 0⟩, ⟨1, 0⟩), 45, 42⟩],
    [⟨(⟨2/3, 0⟩, ⟨3/7, 1/14⟩), 40, 43⟩, ⟨(⟨3/4, 0⟩, ⟨13/14, -1/84⟩), 41, 37⟩, ⟨(⟨5/6, 0⟩, ⟨3/7, 1/14⟩), 48, 37⟩, ⟨(⟨5/6, 0⟩, ⟨1, 0⟩), 3, 44⟩, ⟨(⟨2/3, 0⟩, ⟨1, 0⟩), 46, 43⟩],
    [⟨(⟨5/6, 0⟩, ⟨3/7, 1/14⟩), 41, 37⟩, ⟨(⟨11/12, 0⟩, ⟨13/14, -1/84⟩), 42, 38⟩, ⟨(⟨1, 0⟩, ⟨3/7, 1/14⟩), 1, 38⟩, ⟨(⟨1, 0⟩, ⟨1, 0⟩), 3, 44⟩, ⟨(⟨5/6, 0⟩, ⟨1, 0⟩), 47, 44⟩]]
  x0 := (⟨0, 0⟩, ⟨0, 0⟩)

theorem cert45_ok : cert45.ok = true := by decide +kernel

/-- Exact candidate radius for p = 45. -/
noncomputable def R45 : ℝ := (-3/14 : ℝ) + (1/21 : ℝ) * Real.sqrt 43

/-- The 45 exact candidate centers (handoff order). -/
noncomputable def F45 : Fin 45 → Pt := ![
  ((1/12 : ℝ), (2/7 : ℝ) + (-1/28 : ℝ) * Real.sqrt 43),
  ((1/4 : ℝ), (2/7 : ℝ) + (-1/28 : ℝ) * Real.sqrt 43),
  ((5/12 : ℝ), (2/7 : ℝ) + (-1/28 : ℝ) * Real.sqrt 43),
  ((7/12 : ℝ), (2/7 : ℝ) + (-1/28 : ℝ) * Real.sqrt 43),
  ((3/4 : ℝ), (2/7 : ℝ) + (-1/28 : ℝ) * Real.sqrt 43),
  ((11/12 : ℝ), (2/7 : ℝ) + (-1/28 : ℝ) * Real.sqrt 43),
  ((0 : ℝ), (5/14 : ℝ) + (-1/42 : ℝ) * Real.sqrt 43),
  ((1/6 : ℝ), (5/14 : ℝ) + (-1/42 : ℝ) * Real.sqrt 43),
  ((1/3 : ℝ), (5/14 : ℝ) + (-1/42 : ℝ) * Real.sqrt 43),
  ((1/2 : ℝ), (5/14 : ℝ) + (-1/42 : ℝ) * Real.sqrt 43),
  ((2/3 : ℝ), (5/14 : ℝ) + (-1/42 : ℝ) * Real.sqrt 43),
  ((5/6 : ℝ), (5/14 : ℝ) + (-1/42 : ℝ) * Real.sqrt 43),
  ((1 : ℝ), (5/14 : ℝ) + (-1/42 : ℝ) * Real.sqrt 43),
  ((1/12 : ℝ), (3/7 : ℝ) + (-1/84 : ℝ) * Real.sqrt 43),
  ((1/4 : ℝ), (3/7 : ℝ) + (-1/84 : ℝ) * Real.sqrt 43),
  ((5/12 : ℝ), (3/7 : ℝ) + (-1/84 : ℝ) * Real.sqrt 43),
  ((7/12 : ℝ), (3/7 : ℝ) + (-1/84 : ℝ) * Real.sqrt 43),
  ((3/4 : ℝ), (3/7 : ℝ) + (-1/84 : ℝ) * Real.sqrt 43),
  ((11/12 : ℝ), (3/7 : ℝ) + (-1/84 : ℝ) * Real.sqrt 43),
  ((0 : ℝ), (1/2 : ℝ)),
  ((1/6 : ℝ), (1/2 : ℝ)),
  ((1/3 : ℝ), (1/2 : ℝ)),
  ((1/2 : ℝ), (1/2 : ℝ)),
  ((2/3 : ℝ), (1/2 : ℝ)),
  ((5/6 : ℝ), (1/2 : ℝ)),
  ((1 : ℝ), (1/2 : ℝ)),
  ((1/12 : ℝ), (4/7 : ℝ) + (1/84 : ℝ) * Real.sqrt 43),
  ((1/4 : ℝ), (4/7 : ℝ) + (1/84 : ℝ) * Real.sqrt 43),
  ((5/12 : ℝ), (4/7 : ℝ) + (1/84 : ℝ) * Real.sqrt 43),
  ((7/12 : ℝ), (4/7 : ℝ) + (1/84 : ℝ) * Real.sqrt 43),
  ((3/4 : ℝ), (4/7 : ℝ) + (1/84 : ℝ) * Real.sqrt 43),
  ((11/12 : ℝ), (4/7 : ℝ) + (1/84 : ℝ) * Real.sqrt 43),
  ((0 : ℝ), (9/14 : ℝ) + (1/42 : ℝ) * Real.sqrt 43),
  ((1/6 : ℝ), (9/14 : ℝ) + (1/42 : ℝ) * Real.sqrt 43),
  ((1/3 : ℝ), (9/14 : ℝ) + (1/42 : ℝ) * Real.sqrt 43),
  ((1/2 : ℝ), (9/14 : ℝ) + (1/42 : ℝ) * Real.sqrt 43),
  ((2/3 : ℝ), (9/14 : ℝ) + (1/42 : ℝ) * Real.sqrt 43),
  ((5/6 : ℝ), (9/14 : ℝ) + (1/42 : ℝ) * Real.sqrt 43),
  ((1 : ℝ), (9/14 : ℝ) + (1/42 : ℝ) * Real.sqrt 43),
  ((1/12 : ℝ), (5/7 : ℝ) + (1/28 : ℝ) * Real.sqrt 43),
  ((1/4 : ℝ), (5/7 : ℝ) + (1/28 : ℝ) * Real.sqrt 43),
  ((5/12 : ℝ), (5/7 : ℝ) + (1/28 : ℝ) * Real.sqrt 43),
  ((7/12 : ℝ), (5/7 : ℝ) + (1/28 : ℝ) * Real.sqrt 43),
  ((3/4 : ℝ), (5/7 : ℝ) + (1/28 : ℝ) * Real.sqrt 43),
  ((11/12 : ℝ), (5/7 : ℝ) + (1/28 : ℝ) * Real.sqrt 43)]

lemma R45_eq : cert45.Rv = R45 := by
  show QD.val 43 ⟨-3/14, 1/21⟩ = R45
  unfold QD.val R45; push_cast; ring

lemma F45_eq : cert45.F = F45 := by
  funext i
  fin_cases i
  · show pv 43 (⟨1/12, 0⟩, ⟨2/7, -1/28⟩) = ((1/12 : ℝ), (2/7 : ℝ) + (-1/28 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨1/4, 0⟩, ⟨2/7, -1/28⟩) = ((1/4 : ℝ), (2/7 : ℝ) + (-1/28 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨5/12, 0⟩, ⟨2/7, -1/28⟩) = ((5/12 : ℝ), (2/7 : ℝ) + (-1/28 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨7/12, 0⟩, ⟨2/7, -1/28⟩) = ((7/12 : ℝ), (2/7 : ℝ) + (-1/28 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨3/4, 0⟩, ⟨2/7, -1/28⟩) = ((3/4 : ℝ), (2/7 : ℝ) + (-1/28 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨11/12, 0⟩, ⟨2/7, -1/28⟩) = ((11/12 : ℝ), (2/7 : ℝ) + (-1/28 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨0, 0⟩, ⟨5/14, -1/42⟩) = ((0 : ℝ), (5/14 : ℝ) + (-1/42 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨1/6, 0⟩, ⟨5/14, -1/42⟩) = ((1/6 : ℝ), (5/14 : ℝ) + (-1/42 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨1/3, 0⟩, ⟨5/14, -1/42⟩) = ((1/3 : ℝ), (5/14 : ℝ) + (-1/42 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨1/2, 0⟩, ⟨5/14, -1/42⟩) = ((1/2 : ℝ), (5/14 : ℝ) + (-1/42 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨2/3, 0⟩, ⟨5/14, -1/42⟩) = ((2/3 : ℝ), (5/14 : ℝ) + (-1/42 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨5/6, 0⟩, ⟨5/14, -1/42⟩) = ((5/6 : ℝ), (5/14 : ℝ) + (-1/42 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨1, 0⟩, ⟨5/14, -1/42⟩) = ((1 : ℝ), (5/14 : ℝ) + (-1/42 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨1/12, 0⟩, ⟨3/7, -1/84⟩) = ((1/12 : ℝ), (3/7 : ℝ) + (-1/84 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨1/4, 0⟩, ⟨3/7, -1/84⟩) = ((1/4 : ℝ), (3/7 : ℝ) + (-1/84 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨5/12, 0⟩, ⟨3/7, -1/84⟩) = ((5/12 : ℝ), (3/7 : ℝ) + (-1/84 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨7/12, 0⟩, ⟨3/7, -1/84⟩) = ((7/12 : ℝ), (3/7 : ℝ) + (-1/84 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨3/4, 0⟩, ⟨3/7, -1/84⟩) = ((3/4 : ℝ), (3/7 : ℝ) + (-1/84 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨11/12, 0⟩, ⟨3/7, -1/84⟩) = ((11/12 : ℝ), (3/7 : ℝ) + (-1/84 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨0, 0⟩, ⟨1/2, 0⟩) = ((0 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨1/6, 0⟩, ⟨1/2, 0⟩) = ((1/6 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨1/3, 0⟩, ⟨1/2, 0⟩) = ((1/3 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨1/2, 0⟩, ⟨1/2, 0⟩) = ((1/2 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨2/3, 0⟩, ⟨1/2, 0⟩) = ((2/3 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨5/6, 0⟩, ⟨1/2, 0⟩) = ((5/6 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨1, 0⟩, ⟨1/2, 0⟩) = ((1 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨1/12, 0⟩, ⟨4/7, 1/84⟩) = ((1/12 : ℝ), (4/7 : ℝ) + (1/84 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨1/4, 0⟩, ⟨4/7, 1/84⟩) = ((1/4 : ℝ), (4/7 : ℝ) + (1/84 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨5/12, 0⟩, ⟨4/7, 1/84⟩) = ((5/12 : ℝ), (4/7 : ℝ) + (1/84 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨7/12, 0⟩, ⟨4/7, 1/84⟩) = ((7/12 : ℝ), (4/7 : ℝ) + (1/84 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨3/4, 0⟩, ⟨4/7, 1/84⟩) = ((3/4 : ℝ), (4/7 : ℝ) + (1/84 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨11/12, 0⟩, ⟨4/7, 1/84⟩) = ((11/12 : ℝ), (4/7 : ℝ) + (1/84 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨0, 0⟩, ⟨9/14, 1/42⟩) = ((0 : ℝ), (9/14 : ℝ) + (1/42 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨1/6, 0⟩, ⟨9/14, 1/42⟩) = ((1/6 : ℝ), (9/14 : ℝ) + (1/42 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨1/3, 0⟩, ⟨9/14, 1/42⟩) = ((1/3 : ℝ), (9/14 : ℝ) + (1/42 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨1/2, 0⟩, ⟨9/14, 1/42⟩) = ((1/2 : ℝ), (9/14 : ℝ) + (1/42 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨2/3, 0⟩, ⟨9/14, 1/42⟩) = ((2/3 : ℝ), (9/14 : ℝ) + (1/42 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨5/6, 0⟩, ⟨9/14, 1/42⟩) = ((5/6 : ℝ), (9/14 : ℝ) + (1/42 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨1, 0⟩, ⟨9/14, 1/42⟩) = ((1 : ℝ), (9/14 : ℝ) + (1/42 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨1/12, 0⟩, ⟨5/7, 1/28⟩) = ((1/12 : ℝ), (5/7 : ℝ) + (1/28 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨1/4, 0⟩, ⟨5/7, 1/28⟩) = ((1/4 : ℝ), (5/7 : ℝ) + (1/28 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨5/12, 0⟩, ⟨5/7, 1/28⟩) = ((5/12 : ℝ), (5/7 : ℝ) + (1/28 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨7/12, 0⟩, ⟨5/7, 1/28⟩) = ((7/12 : ℝ), (5/7 : ℝ) + (1/28 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨3/4, 0⟩, ⟨5/7, 1/28⟩) = ((3/4 : ℝ), (5/7 : ℝ) + (1/28 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 43 (⟨11/12, 0⟩, ⟨5/7, 1/28⟩) = ((11/12 : ℝ), (5/7 : ℝ) + (1/28 : ℝ) * Real.sqrt 43)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring

/-- **T1 (p = 45)**: the centers lie in `Q` and `R45` is exactly the covering radius
of the candidate. -/
theorem p45_T1 : (∀ i, F45 i ∈ Q) ∧ IsLeast {r : ℝ | Cover Q F45 r} R45 := by
  rw [← F45_eq, ← R45_eq]; exact cert45.T1 cert45_ok

/-- Upper bound `rho 45 Q ≤ R45`. -/
theorem p45_ub : rho 45 Q ≤ R45 := by
  rw [← R45_eq]; exact cert45.ub cert45_ok

/-- **T2 (p = 45)**: every finite subset of `Q` has `45`-center radius `< R45`. -/
theorem p45_T2 : ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 45 (V : Set Pt) < R45 := by
  intro V hV; rw [← R45_eq]; exact cert45.T2 cert45_ok V hV

/-- **T3 (p = 45)**: conditional finite non-attainment. -/
theorem p45_T3 : rho 45 Q = R45 →
    ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 45 (V : Set Pt) < rho 45 Q := by
  intro hQ V hV; rw [hQ]; exact p45_T2 V hV

/-- **Main theorem for p = 45** (T1, upper bound, T2, T3). -/
theorem p45_main :
    ((∀ i, F45 i ∈ Q) ∧ IsLeast {r : ℝ | Cover Q F45 r} R45) ∧ rho 45 Q ≤ R45 ∧
    (∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 45 (V : Set Pt) < R45) ∧
    (rho 45 Q = R45 →
      ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 45 (V : Set Pt) < rho 45 Q) :=
  ⟨p45_T1, p45_ub, p45_T2, p45_T3⟩

end QH

/-! ===== part `DataP52.lean.part` (sha256 9b826572ba039055...) ===== -/

namespace QH

/-! ## p = 52: candidate `stagger_7_7` (handoff `p052/candidate_0.json`), d = 14 -/

/-- Certificate for p = 52 (generated by `generators/emit.py`; untrusted, re-checked
by `decide +kernel`). -/
def cert52 : Cert where
  d := 14
  np := 52
  cs := [(⟨1/14, 0⟩, ⟨2/7, -3/49⟩),
    (⟨3/14, 0⟩, ⟨2/7, -3/49⟩),
    (⟨5/14, 0⟩, ⟨2/7, -3/49⟩),
    (⟨1/2, 0⟩, ⟨2/7, -3/49⟩),
    (⟨9/14, 0⟩, ⟨2/7, -3/49⟩),
    (⟨11/14, 0⟩, ⟨2/7, -3/49⟩),
    (⟨13/14, 0⟩, ⟨2/7, -3/49⟩),
    (⟨0, 0⟩, ⟨5/14, -2/49⟩),
    (⟨1/7, 0⟩, ⟨5/14, -2/49⟩),
    (⟨2/7, 0⟩, ⟨5/14, -2/49⟩),
    (⟨3/7, 0⟩, ⟨5/14, -2/49⟩),
    (⟨4/7, 0⟩, ⟨5/14, -2/49⟩),
    (⟨5/7, 0⟩, ⟨5/14, -2/49⟩),
    (⟨6/7, 0⟩, ⟨5/14, -2/49⟩),
    (⟨1, 0⟩, ⟨5/14, -2/49⟩),
    (⟨1/14, 0⟩, ⟨3/7, -1/49⟩),
    (⟨3/14, 0⟩, ⟨3/7, -1/49⟩),
    (⟨5/14, 0⟩, ⟨3/7, -1/49⟩),
    (⟨1/2, 0⟩, ⟨3/7, -1/49⟩),
    (⟨9/14, 0⟩, ⟨3/7, -1/49⟩),
    (⟨11/14, 0⟩, ⟨3/7, -1/49⟩),
    (⟨13/14, 0⟩, ⟨3/7, -1/49⟩),
    (⟨0, 0⟩, ⟨1/2, 0⟩),
    (⟨1/7, 0⟩, ⟨1/2, 0⟩),
    (⟨2/7, 0⟩, ⟨1/2, 0⟩),
    (⟨3/7, 0⟩, ⟨1/2, 0⟩),
    (⟨4/7, 0⟩, ⟨1/2, 0⟩),
    (⟨5/7, 0⟩, ⟨1/2, 0⟩),
    (⟨6/7, 0⟩, ⟨1/2, 0⟩),
    (⟨1, 0⟩, ⟨1/2, 0⟩),
    (⟨1/14, 0⟩, ⟨4/7, 1/49⟩),
    (⟨3/14, 0⟩, ⟨4/7, 1/49⟩),
    (⟨5/14, 0⟩, ⟨4/7, 1/49⟩),
    (⟨1/2, 0⟩, ⟨4/7, 1/49⟩),
    (⟨9/14, 0⟩, ⟨4/7, 1/49⟩),
    (⟨11/14, 0⟩, ⟨4/7, 1/49⟩),
    (⟨13/14, 0⟩, ⟨4/7, 1/49⟩),
    (⟨0, 0⟩, ⟨9/14, 2/49⟩),
    (⟨1/7, 0⟩, ⟨9/14, 2/49⟩),
    (⟨2/7, 0⟩, ⟨9/14, 2/49⟩),
    (⟨3/7, 0⟩, ⟨9/14, 2/49⟩),
    (⟨4/7, 0⟩, ⟨9/14, 2/49⟩),
    (⟨5/7, 0⟩, ⟨9/14, 2/49⟩),
    (⟨6/7, 0⟩, ⟨9/14, 2/49⟩),
    (⟨1, 0⟩, ⟨9/14, 2/49⟩),
    (⟨1/14, 0⟩, ⟨5/7, 3/49⟩),
    (⟨3/14, 0⟩, ⟨5/7, 3/49⟩),
    (⟨5/14, 0⟩, ⟨5/7, 3/49⟩),
    (⟨1/2, 0⟩, ⟨5/7, 3/49⟩),
    (⟨9/14, 0⟩, ⟨5/7, 3/49⟩),
    (⟨11/14, 0⟩, ⟨5/7, 3/49⟩),
    (⟨13/14, 0⟩, ⟨5/7, 3/49⟩)]
  us := [(⟨-1/14, -1/49⟩, ⟨1/14, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨1/14, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨1/14, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨1/14, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨1/14, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨1/14, 0⟩),
    (⟨0, 0⟩, ⟨-1/7, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨1/14, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨-1/14, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨-1/14, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨-1/14, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨-1/14, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨-1/14, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨-1/14, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨-1/14, 0⟩),
    (⟨1/14, 1/49⟩, ⟨1/14, 0⟩),
    (⟨1/14, 1/49⟩, ⟨1/14, 0⟩),
    (⟨1/14, 1/49⟩, ⟨1/14, 0⟩),
    (⟨1/14, 1/49⟩, ⟨1/14, 0⟩),
    (⟨1/14, 1/49⟩, ⟨1/14, 0⟩),
    (⟨1/14, 1/49⟩, ⟨1/14, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨-1/14, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨1/7, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨1/14, 0⟩),
    (⟨0, 0⟩, ⟨1/7, 0⟩),
    (⟨1/14, 1/49⟩, ⟨1/14, 0⟩),
    (⟨1/14, 1/49⟩, ⟨1/14, 0⟩),
    (⟨1/14, 1/49⟩, ⟨-1/14, 0⟩),
    (⟨1/14, 1/49⟩, ⟨-1/14, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨1/14, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨1/14, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨-1/14, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨-1/14, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨-1/14, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨-1/14, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨-1/14, 0⟩),
    (⟨-1/14, -1/49⟩, ⟨-1/14, 0⟩),
    (⟨0, 0⟩, ⟨1/7, 0⟩)]
  R := ⟨-3/14, 4/49⟩
  cells := [
    [⟨(⟨1/14, 0⟩, ⟨1/14, 1/49⟩), 11, 0⟩, ⟨(⟨0, 0⟩, ⟨4/7, -6/49⟩), 0, 0⟩, ⟨(⟨0, 0⟩, ⟨0, 0⟩), 2, 0⟩, ⟨(⟨1/7, 0⟩, ⟨0, 0⟩), 5, 1⟩, ⟨(⟨1/7, 0⟩, ⟨4/7, -6/49⟩), 12, 1⟩],
    [⟨(⟨3/14, 0⟩, ⟨1/14, 1/49⟩), 12, 1⟩, ⟨(⟨1/7, 0⟩, ⟨4/7, -6/49⟩), 4, 1⟩, ⟨(⟨1/7, 0⟩, ⟨0, 0⟩), 2, 1⟩, ⟨(⟨2/7, 0⟩, ⟨0, 0⟩), 6, 2⟩, ⟨(⟨2/7, 0⟩, ⟨4/7, -6/49⟩), 13, 2⟩],
    [⟨(⟨5/14, 0⟩, ⟨1/14, 1/49⟩), 13, 2⟩, ⟨(⟨2/7, 0⟩, ⟨4/7, -6/49⟩), 5, 2⟩, ⟨(⟨2/7, 0⟩, ⟨0, 0⟩), 2, 2⟩, ⟨(⟨3/7, 0⟩, ⟨0, 0⟩), 7, 3⟩, ⟨(⟨3/7, 0⟩, ⟨4/7, -6/49⟩), 14, 3⟩],
    [⟨(⟨1/2, 0⟩, ⟨1/14, 1/49⟩), 14, 3⟩, ⟨(⟨3/7, 0⟩, ⟨4/7, -6/49⟩), 6, 3⟩, ⟨(⟨3/7, 0⟩, ⟨0, 0⟩), 2, 3⟩, ⟨(⟨4/7, 0⟩, ⟨0, 0⟩), 8, 4⟩, ⟨(⟨4/7, 0⟩, ⟨4/7, -6/49⟩), 15, 4⟩],
    [⟨(⟨9/14, 0⟩, ⟨1/14, 1/49⟩), 15, 4⟩, ⟨(⟨4/7, 0⟩, ⟨4/7, -6/49⟩), 7, 4⟩, ⟨(⟨4/7, 0⟩, ⟨0, 0⟩), 2, 4⟩, ⟨(⟨5/7, 0⟩, ⟨0, 0⟩), 9, 5⟩, ⟨(⟨5/7, 0⟩, ⟨4/7, -6/49⟩), 16, 5⟩],
    [⟨(⟨11/14, 0⟩, ⟨1/14, 1/49⟩), 16, 13⟩, ⟨(⟨5/7, 0⟩, ⟨4/7, -6/49⟩), 8, 5⟩, ⟨(⟨5/7, 0⟩, ⟨0, 0⟩), 2, 5⟩, ⟨(⟨6/7, 0⟩, ⟨0, 0⟩), 10, 6⟩, ⟨(⟨6/7, 0⟩, ⟨4/7, -6/49⟩), 17, 13⟩],
    [⟨(⟨13/14, 0⟩, ⟨1/14, 1/49⟩), 17, 14⟩, ⟨(⟨6/7, 0⟩, ⟨4/7, -6/49⟩), 9, 13⟩, ⟨(⟨6/7, 0⟩, ⟨0, 0⟩), 2, 6⟩, ⟨(⟨1, 0⟩, ⟨0, 0⟩), 1, 6⟩, ⟨(⟨1, 0⟩, ⟨4/7, -6/49⟩), 18, 14⟩],
    [⟨(⟨0, 0⟩, ⟨1/7, 2/49⟩), 0, 15⟩, ⟨(⟨0, 0⟩, ⟨4/7, -6/49⟩), 4, 0⟩, ⟨(⟨1/14, 0⟩, ⟨1/14, 1/49⟩), 12, 0⟩, ⟨(⟨1/14, 0⟩, ⟨9/14, -5/49⟩), 19, 15⟩],
    [⟨(⟨1/7, 0⟩, ⟨1/7, 2/49⟩), 19, 16⟩, ⟨(⟨1/14, 0⟩, ⟨9/14, -5/49⟩), 11, 15⟩, ⟨(⟨1/14, 0⟩, ⟨1/14, 1/49⟩), 4, 0⟩, ⟨(⟨1/7, 0⟩, ⟨4/7, -6/49⟩), 5, 1⟩, ⟨(⟨3/14, 0⟩, ⟨1/14, 1/49⟩), 13, 1⟩, ⟨(⟨3/14, 0⟩, ⟨9/14, -5/49⟩), 20, 16⟩],
    [⟨(⟨2/7, 0⟩, ⟨1/7, 2/49⟩), 20, 17⟩, ⟨(⟨3/14, 0⟩, ⟨9/14, -5/49⟩), 12, 16⟩, ⟨(⟨3/14, 0⟩, ⟨1/14, 1/49⟩), 5, 1⟩, ⟨(⟨2/7, 0⟩, ⟨4/7, -6/49⟩), 6, 2⟩, ⟨(⟨5/14, 0⟩, ⟨1/14, 1/49⟩), 14, 2⟩, ⟨(⟨5/14, 0⟩, ⟨9/14, -5/49⟩), 21, 17⟩],
    [⟨(⟨3/7, 0⟩, ⟨1/7, 2/49⟩), 21, 18⟩, ⟨(⟨5/14, 0⟩, ⟨9/14, -5/49⟩), 13, 17⟩, ⟨(⟨5/14, 0⟩, ⟨1/14, 1/49⟩), 6, 2⟩, ⟨(⟨3/7, 0⟩, ⟨4/7, -6/49⟩), 7, 3⟩, ⟨(⟨1/2, 0⟩, ⟨1/14, 1/49⟩), 15, 3⟩, ⟨(⟨1/2, 0⟩, ⟨9/14, -5/49⟩), 22, 18⟩],
    [⟨(⟨4/7, 0⟩, ⟨1/7, 2/49⟩), 22, 19⟩, ⟨(⟨1/2, 0⟩, ⟨9/14, -5/49⟩), 14, 18⟩, ⟨(⟨1/2, 0⟩, ⟨1/14, 1/49⟩), 7, 3⟩, ⟨(⟨4/7, 0⟩, ⟨4/7, -6/49⟩), 8, 4⟩, ⟨(⟨9/14, 0⟩, ⟨1/14, 1/49⟩), 16, 4⟩, ⟨(⟨9/14, 0⟩, ⟨9/14, -5/49⟩), 23, 12⟩],
    [⟨(⟨5/7, 0⟩, ⟨1/7, 2/49⟩), 23, 12⟩, ⟨(⟨9/14, 0⟩, ⟨9/14, -5/49⟩), 15, 12⟩, ⟨(⟨9/14, 0⟩, ⟨1/14, 1/49⟩), 8, 4⟩, ⟨(⟨5/7, 0⟩, ⟨4/7, -6/49⟩), 9, 5⟩, ⟨(⟨11/14, 0⟩, ⟨1/14, 1/49⟩), 17, 13⟩, ⟨(⟨11/14, 0⟩, ⟨9/14, -5/49⟩), 24, 13⟩],
    [⟨(⟨6/7, 0⟩, ⟨1/7, 2/49⟩), 24, 20⟩, ⟨(⟨11/14, 0⟩, ⟨9/14, -5/49⟩), 16, 13⟩, ⟨(⟨11/14, 0⟩, ⟨1/14, 1/49⟩), 9, 13⟩, ⟨(⟨6/7, 0⟩, ⟨4/7, -6/49⟩), 10, 13⟩, ⟨(⟨13/14, 0⟩, ⟨1/14, 1/49⟩), 18, 14⟩, ⟨(⟨13/14, 0⟩, ⟨9/14, -5/49⟩), 25, 14⟩],
    [⟨(⟨13/14, 0⟩, ⟨9/14, -5/49⟩), 17, 14⟩, ⟨(⟨13/14, 0⟩, ⟨1/14, 1/49⟩), 10, 14⟩, ⟨(⟨1, 0⟩, ⟨4/7, -6/49⟩), 1, 14⟩, ⟨(⟨1, 0⟩, ⟨1/7, 2/49⟩), 25, 21⟩],
    [⟨(⟨1/14, 0⟩, ⟨3/14, 3/49⟩), 26, 22⟩, ⟨(⟨0, 0⟩, ⟨5/7, -4/49⟩), 0, 15⟩, ⟨(⟨0, 0⟩, ⟨1/7, 2/49⟩), 11, 15⟩, ⟨(⟨1/14, 0⟩, ⟨9/14, -5/49⟩), 12, 15⟩, ⟨(⟨1/7, 0⟩, ⟨1/7, 2/49⟩), 20, 16⟩, ⟨(⟨1/7, 0⟩, ⟨5/7, -4/49⟩), 27, 16⟩],
    [⟨(⟨3/14, 0⟩, ⟨3/14, 3/49⟩), 27, 23⟩, ⟨(⟨1/7, 0⟩, ⟨5/7, -4/49⟩), 19, 16⟩, ⟨(⟨1/7, 0⟩, ⟨1/7, 2/49⟩), 12, 16⟩, ⟨(⟨3/14, 0⟩, ⟨9/14, -5/49⟩), 13, 16⟩, ⟨(⟨2/7, 0⟩, ⟨1/7, 2/49⟩), 21, 17⟩, ⟨(⟨2/7, 0⟩, ⟨5/7, -4/49⟩), 28, 17⟩],
    [⟨(⟨5/14, 0⟩, ⟨3/14, 3/49⟩), 28, 24⟩, ⟨(⟨2/7, 0⟩, ⟨5/7, -4/49⟩), 20, 17⟩, ⟨(⟨2/7, 0⟩, ⟨1/7, 2/49⟩), 13, 17⟩, ⟨(⟨5/14, 0⟩, ⟨9/14, -5/49⟩), 14, 17⟩, ⟨(⟨3/7, 0⟩, ⟨1/7, 2/49⟩), 22, 18⟩, ⟨(⟨3/7, 0⟩, ⟨5/7, -4/49⟩), 29, 18⟩],
    [⟨(⟨1/2, 0⟩, ⟨3/14, 3/49⟩), 29, 25⟩, ⟨(⟨3/7, 0⟩, ⟨5/7, -4/49⟩), 21, 18⟩, ⟨(⟨3/7, 0⟩, ⟨1/7, 2/49⟩), 14, 18⟩, ⟨(⟨1/2, 0⟩, ⟨9/14, -5/49⟩), 15, 18⟩, ⟨(⟨4/7, 0⟩, ⟨1/7, 2/49⟩), 23, 19⟩, ⟨(⟨4/7, 0⟩, ⟨5/7, -4/49⟩), 30, 19⟩],
    [⟨(⟨9/14, 0⟩, ⟨3/14, 3/49⟩), 30, 27⟩, ⟨(⟨4/7, 0⟩, ⟨5/7, -4/49⟩), 22, 19⟩, ⟨(⟨4/7, 0⟩, ⟨1/7, 2/49⟩), 15, 19⟩, ⟨(⟨9/14, 0⟩, ⟨9/14, -5/49⟩), 16, 12⟩, ⟨(⟨5/7, 0⟩, ⟨1/7, 2/49⟩), 24, 12⟩, ⟨(⟨5/7, 0⟩, ⟨5/7, -4/49⟩), 31, 27⟩],
    [⟨(⟨11/14, 0⟩, ⟨3/14, 3/49⟩), 31, 20⟩, ⟨(⟨5/7, 0⟩, ⟨5/7, -4/49⟩), 23, 27⟩, ⟨(⟨5/7, 0⟩, ⟨1/7, 2/49⟩), 16, 12⟩, ⟨(⟨11/14, 0⟩, ⟨9/14, -5/49⟩), 17, 13⟩, ⟨(⟨6/7, 0⟩, ⟨1/7, 2/49⟩), 25, 20⟩, ⟨(⟨6/7, 0⟩, ⟨5/7, -4/49⟩), 32, 20⟩],
    [⟨(⟨13/14, 0⟩, ⟨3/14, 3/49⟩), 32, 21⟩, ⟨(⟨6/7, 0⟩, ⟨5/7, -4/49⟩), 24, 20⟩, ⟨(⟨6/7, 0⟩, ⟨1/7, 2/49⟩), 17, 20⟩, ⟨(⟨13/14, 0⟩, ⟨9/14, -5/49⟩), 18, 14⟩, ⟨(⟨1, 0⟩, ⟨1/7, 2/49⟩), 1, 21⟩, ⟨(⟨1, 0⟩, ⟨5/7, -4/49⟩), 33, 21⟩],
    [⟨(⟨0, 0⟩, ⟨2/7, 4/49⟩), 0, 22⟩, ⟨(⟨0, 0⟩, ⟨5/7, -4/49⟩), 19, 15⟩, ⟨(⟨1/14, 0⟩, ⟨3/14, 3/49⟩), 27, 22⟩, ⟨(⟨1/14, 0⟩, ⟨11/14, -3/49⟩), 34, 22⟩],
    [⟨(⟨1/7, 0⟩, ⟨2/7, 4/49⟩), 34, 23⟩, ⟨(⟨1/14, 0⟩, ⟨11/14, -3/49⟩), 26, 22⟩, ⟨(⟨1/14, 0⟩, ⟨3/14, 3/49⟩), 19, 22⟩, ⟨(⟨1/7, 0⟩, ⟨5/7, -4/49⟩), 20, 16⟩, ⟨(⟨3/14, 0⟩, ⟨3/14, 3/49⟩), 28, 23⟩, ⟨(⟨3/14, 0⟩, ⟨11/14, -3/49⟩), 35, 23⟩],
    [⟨(⟨2/7, 0⟩, ⟨2/7, 4/49⟩), 35, 24⟩, ⟨(⟨3/14, 0⟩, ⟨11/14, -3/49⟩), 27, 23⟩, ⟨(⟨3/14, 0⟩, ⟨3/14, 3/49⟩), 20, 23⟩, ⟨(⟨2/7, 0⟩, ⟨5/7, -4/49⟩), 21, 17⟩, ⟨(⟨5/14, 0⟩, ⟨3/14, 3/49⟩), 29, 24⟩, ⟨(⟨5/14, 0⟩, ⟨11/14, -3/49⟩), 36, 24⟩],
    [⟨(⟨3/7, 0⟩, ⟨2/7, 4/49⟩), 36, 25⟩, ⟨(⟨5/14, 0⟩, ⟨11/14, -3/49⟩), 28, 24⟩, ⟨(⟨5/14, 0⟩, ⟨3/14, 3/49⟩), 21, 24⟩, ⟨(⟨3/7, 0⟩, ⟨5/7, -4/49⟩), 22, 18⟩, ⟨(⟨1/2, 0⟩, ⟨3/14, 3/49⟩), 30, 25⟩, ⟨(⟨1/2, 0⟩, ⟨11/14, -3/49⟩), 37, 25⟩],
    [⟨(⟨4/7, 0⟩, ⟨2/7, 4/49⟩), 37, 33⟩, ⟨(⟨1/2, 0⟩, ⟨11/14, -3/49⟩), 29, 25⟩, ⟨(⟨1/2, 0⟩, ⟨3/14, 3/49⟩), 22, 25⟩, ⟨(⟨4/7, 0⟩, ⟨5/7, -4/49⟩), 23, 19⟩, ⟨(⟨9/14, 0⟩, ⟨3/14, 3/49⟩), 31, 27⟩, ⟨(⟨9/14, 0⟩, ⟨11/14, -3/49⟩), 38, 27⟩],
    [⟨(⟨5/7, 0⟩, ⟨2/7, 4/49⟩), 38, 34⟩, ⟨(⟨9/14, 0⟩, ⟨11/14, -3/49⟩), 30, 27⟩, ⟨(⟨9/14, 0⟩, ⟨3/14, 3/49⟩), 23, 27⟩, ⟨(⟨5/7, 0⟩, ⟨5/7, -4/49⟩), 24, 27⟩, ⟨(⟨11/14, 0⟩, ⟨3/14, 3/49⟩), 32, 20⟩, ⟨(⟨11/14, 0⟩, ⟨11/14, -3/49⟩), 39, 35⟩],
    [⟨(⟨6/7, 0⟩, ⟨2/7, 4/49⟩), 39, 35⟩, ⟨(⟨11/14, 0⟩, ⟨11/14, -3/49⟩), 31, 35⟩, ⟨(⟨11/14, 0⟩, ⟨3/14, 3/49⟩), 24, 20⟩, ⟨(⟨6/7, 0⟩, ⟨5/7, -4/49⟩), 25, 20⟩, ⟨(⟨13/14, 0⟩, ⟨3/14, 3/49⟩), 33, 21⟩, ⟨(⟨13/14, 0⟩, ⟨11/14, -3/49⟩), 40, 36⟩],
    [⟨(⟨13/14, 0⟩, ⟨11/14, -3/49⟩), 32, 36⟩, ⟨(⟨13/14, 0⟩, ⟨3/14, 3/49⟩), 25, 21⟩, ⟨(⟨1, 0⟩, ⟨5/7, -4/49⟩), 1, 21⟩, ⟨(⟨1, 0⟩, ⟨2/7, 4/49⟩), 40, 36⟩],
    [⟨(⟨1/14, 0⟩, ⟨5/14, 5/49⟩), 41, 30⟩, ⟨(⟨0, 0⟩, ⟨6/7, -2/49⟩), 0, 30⟩, ⟨(⟨0, 0⟩, ⟨2/7, 4/49⟩), 26, 22⟩, ⟨(⟨1/14, 0⟩, ⟨11/14, -3/49⟩), 27, 22⟩, ⟨(⟨1/7, 0⟩, ⟨2/7, 4/49⟩), 35, 23⟩, ⟨(⟨1/7, 0⟩, ⟨6/7, -2/49⟩), 42, 31⟩],
    [⟨(⟨3/14, 0⟩, ⟨5/14, 5/49⟩), 42, 31⟩, ⟨(⟨1/7, 0⟩, ⟨6/7, -2/49⟩), 34, 31⟩, ⟨(⟨1/7, 0⟩, ⟨2/7, 4/49⟩), 27, 23⟩, ⟨(⟨3/14, 0⟩, ⟨11/14, -3/49⟩), 28, 23⟩, ⟨(⟨2/7, 0⟩, ⟨2/7, 4/49⟩), 36, 24⟩, ⟨(⟨2/7, 0⟩, ⟨6/7, -2/49⟩), 43, 32⟩],
    [⟨(⟨5/14, 0⟩, ⟨5/14, 5/49⟩), 43, 32⟩, ⟨(⟨2/7, 0⟩, ⟨6/7, -2/49⟩), 35, 32⟩, ⟨(⟨2/7, 0⟩, ⟨2/7, 4/49⟩), 28, 24⟩, ⟨(⟨5/14, 0⟩, ⟨11/14, -3/49⟩), 29, 24⟩, ⟨(⟨3/7, 0⟩, ⟨2/7, 4/49⟩), 37, 25⟩, ⟨(⟨3/7, 0⟩, ⟨6/7, -2/49⟩), 44, 32⟩],
    [⟨(⟨1/2, 0⟩, ⟨5/14, 5/49⟩), 44, 33⟩, ⟨(⟨3/7, 0⟩, ⟨6/7, -2/49⟩), 36, 32⟩, ⟨(⟨3/7, 0⟩, ⟨2/7, 4/49⟩), 29, 25⟩, ⟨(⟨1/2, 0⟩, ⟨11/14, -3/49⟩), 30, 25⟩, ⟨(⟨4/7, 0⟩, ⟨2/7, 4/49⟩), 38, 33⟩, ⟨(⟨4/7, 0⟩, ⟨6/7, -2/49⟩), 45, 33⟩],
    [⟨(⟨9/14, 0⟩, ⟨5/14, 5/49⟩), 45, 34⟩, ⟨(⟨4/7, 0⟩, ⟨6/7, -2/49⟩), 37, 33⟩, ⟨(⟨4/7, 0⟩, ⟨2/7, 4/49⟩), 30, 33⟩, ⟨(⟨9/14, 0⟩, ⟨11/14, -3/49⟩), 31, 27⟩, ⟨(⟨5/7, 0⟩, ⟨2/7, 4/49⟩), 39, 34⟩, ⟨(⟨5/7, 0⟩, ⟨6/7, -2/49⟩), 46, 34⟩],
    [⟨(⟨11/14, 0⟩, ⟨5/14, 5/49⟩), 46, 43⟩, ⟨(⟨5/7, 0⟩, ⟨6/7, -2/49⟩), 38, 34⟩, ⟨(⟨5/7, 0⟩, ⟨2/7, 4/49⟩), 31, 34⟩, ⟨(⟨11/14, 0⟩, ⟨11/14, -3/49⟩), 32, 35⟩, ⟨(⟨6/7, 0⟩, ⟨2/7, 4/49⟩), 40, 35⟩, ⟨(⟨6/7, 0⟩, ⟨6/7, -2/49⟩), 47, 35⟩],
    [⟨(⟨13/14, 0⟩, ⟨5/14, 5/49⟩), 47, 44⟩, ⟨(⟨6/7, 0⟩, ⟨6/7, -2/49⟩), 39, 35⟩, ⟨(⟨6/7, 0⟩, ⟨2/7, 4/49⟩), 32, 35⟩, ⟨(⟨13/14, 0⟩, ⟨11/14, -3/49⟩), 33, 36⟩, ⟨(⟨1, 0⟩, ⟨2/7, 4/49⟩), 1, 36⟩, ⟨(⟨1, 0⟩, ⟨6/7, -2/49⟩), 48, 36⟩],
    [⟨(⟨0, 0⟩, ⟨3/7, 6/49⟩), 0, 45⟩, ⟨(⟨0, 0⟩, ⟨6/7, -2/49⟩), 34, 30⟩, ⟨(⟨1/14, 0⟩, ⟨5/14, 5/49⟩), 42, 30⟩, ⟨(⟨1/14, 0⟩, ⟨13/14, -1/49⟩), 49, 45⟩],
    [⟨(⟨1/7, 0⟩, ⟨3/7, 6/49⟩), 49, 46⟩, ⟨(⟨1/14, 0⟩, ⟨13/14, -1/49⟩), 41, 45⟩, ⟨(⟨1/14, 0⟩, ⟨5/14, 5/49⟩), 34, 30⟩, ⟨(⟨1/7, 0⟩, ⟨6/7, -2/49⟩), 35, 31⟩, ⟨(⟨3/14, 0⟩, ⟨5/14, 5/49⟩), 43, 31⟩, ⟨(⟨3/14, 0⟩, ⟨13/14, -1/49⟩), 50, 46⟩],
    [⟨(⟨2/7, 0⟩, ⟨3/7, 6/49⟩), 50, 47⟩, ⟨(⟨3/14, 0⟩, ⟨13/14, -1/49⟩), 42, 46⟩, ⟨(⟨3/14, 0⟩, ⟨5/14, 5/49⟩), 35, 31⟩, ⟨(⟨2/7, 0⟩, ⟨6/7, -2/49⟩), 36, 32⟩, ⟨(⟨5/14, 0⟩, ⟨5/14, 5/49⟩), 44, 32⟩, ⟨(⟨5/14, 0⟩, ⟨13/14, -1/49⟩), 51, 47⟩],
    [⟨(⟨3/7, 0⟩, ⟨3/7, 6/49⟩), 51, 48⟩, ⟨(⟨5/14, 0⟩, ⟨13/14, -1/49⟩), 43, 47⟩, ⟨(⟨5/14, 0⟩, ⟨5/14, 5/49⟩), 36, 32⟩, ⟨(⟨3/7, 0⟩, ⟨6/7, -2/49⟩), 37, 32⟩, ⟨(⟨1/2, 0⟩, ⟨5/14, 5/49⟩), 45, 33⟩, ⟨(⟨1/2, 0⟩, ⟨13/14, -1/49⟩), 52, 48⟩],
    [⟨(⟨4/7, 0⟩, ⟨3/7, 6/49⟩), 52, 49⟩, ⟨(⟨1/2, 0⟩, ⟨13/14, -1/49⟩), 44, 48⟩, ⟨(⟨1/2, 0⟩, ⟨5/14, 5/49⟩), 37, 33⟩, ⟨(⟨4/7, 0⟩, ⟨6/7, -2/49⟩), 38, 33⟩, ⟨(⟨9/14, 0⟩, ⟨5/14, 5/49⟩), 46, 34⟩, ⟨(⟨9/14, 0⟩, ⟨13/14, -1/49⟩), 53, 49⟩],
    [⟨(⟨5/7, 0⟩, ⟨3/7, 6/49⟩), 53, 50⟩, ⟨(⟨9/14, 0⟩, ⟨13/14, -1/49⟩), 45, 49⟩, ⟨(⟨9/14, 0⟩, ⟨5/14, 5/49⟩), 38, 34⟩, ⟨(⟨5/7, 0⟩, ⟨6/7, -2/49⟩), 39, 34⟩, ⟨(⟨11/14, 0⟩, ⟨5/14, 5/49⟩), 47, 43⟩, ⟨(⟨11/14, 0⟩, ⟨13/14, -1/49⟩), 54, 43⟩],
    [⟨(⟨6/7, 0⟩, ⟨3/7, 6/49⟩), 54, 43⟩, ⟨(⟨11/14, 0⟩, ⟨13/14, -1/49⟩), 46, 43⟩, ⟨(⟨11/14, 0⟩, ⟨5/14, 5/49⟩), 39, 43⟩, ⟨(⟨6/7, 0⟩, ⟨6/7, -2/49⟩), 40, 35⟩, ⟨(⟨13/14, 0⟩, ⟨5/14, 5/49⟩), 48, 44⟩, ⟨(⟨13/14, 0⟩, ⟨13/14, -1/49⟩), 55, 44⟩],
    [⟨(⟨13/14, 0⟩, ⟨13/14, -1/49⟩), 47, 44⟩, ⟨(⟨13/14, 0⟩, ⟨5/14, 5/49⟩), 40, 44⟩, ⟨(⟨1, 0⟩, ⟨6/7, -2/49⟩), 1, 36⟩, ⟨(⟨1, 0⟩, ⟨3/7, 6/49⟩), 55, 44⟩],
    [⟨(⟨0, 0⟩, ⟨3/7, 6/49⟩), 41, 45⟩, ⟨(⟨1/14, 0⟩, ⟨13/14, -1/49⟩), 42, 45⟩, ⟨(⟨1/7, 0⟩, ⟨3/7, 6/49⟩), 50, 46⟩, ⟨(⟨1/7, 0⟩, ⟨1, 0⟩), 3, 46⟩, ⟨(⟨0, 0⟩, ⟨1, 0⟩), 0, 45⟩],
    [⟨(⟨1/7, 0⟩, ⟨3/7, 6/49⟩), 42, 46⟩, ⟨(⟨3/14, 0⟩, ⟨13/14, -1/49⟩), 43, 46⟩, ⟨(⟨2/7, 0⟩, ⟨3/7, 6/49⟩), 51, 47⟩, ⟨(⟨2/7, 0⟩, ⟨1, 0⟩), 3, 47⟩, ⟨(⟨1/7, 0⟩, ⟨1, 0⟩), 49, 46⟩],
    [⟨(⟨2/7, 0⟩, ⟨3/7, 6/49⟩), 43, 47⟩, ⟨(⟨5/14, 0⟩, ⟨13/14, -1/49⟩), 44, 47⟩, ⟨(⟨3/7, 0⟩, ⟨3/7, 6/49⟩), 52, 48⟩, ⟨(⟨3/7, 0⟩, ⟨1, 0⟩), 3, 48⟩, ⟨(⟨2/7, 0⟩, ⟨1, 0⟩), 50, 47⟩],
    [⟨(⟨3/7, 0⟩, ⟨3/7, 6/49⟩), 44, 48⟩, ⟨(⟨1/2, 0⟩, ⟨13/14, -1/49⟩), 45, 48⟩, ⟨(⟨4/7, 0⟩, ⟨3/7, 6/49⟩), 53, 49⟩, ⟨(⟨4/7, 0⟩, ⟨1, 0⟩), 3, 49⟩, ⟨(⟨3/7, 0⟩, ⟨1, 0⟩), 51, 48⟩],
    [⟨(⟨4/7, 0⟩, ⟨3/7, 6/49⟩), 45, 49⟩, ⟨(⟨9/14, 0⟩, ⟨13/14, -1/49⟩), 46, 49⟩, ⟨(⟨5/7, 0⟩, ⟨3/7, 6/49⟩), 54, 50⟩, ⟨(⟨5/7, 0⟩, ⟨1, 0⟩), 3, 50⟩, ⟨(⟨4/7, 0⟩, ⟨1, 0⟩), 52, 49⟩],
    [⟨(⟨5/7, 0⟩, ⟨3/7, 6/49⟩), 46, 50⟩, ⟨(⟨11/14, 0⟩, ⟨13/14, -1/49⟩), 47, 43⟩, ⟨(⟨6/7, 0⟩, ⟨3/7, 6/49⟩), 55, 43⟩, ⟨(⟨6/7, 0⟩, ⟨1, 0⟩), 3, 51⟩, ⟨(⟨5/7, 0⟩, ⟨1, 0⟩), 53, 50⟩],
    [⟨(⟨6/7, 0⟩, ⟨3/7, 6/49⟩), 47, 43⟩, ⟨(⟨13/14, 0⟩, ⟨13/14, -1/49⟩), 48, 44⟩, ⟨(⟨1, 0⟩, ⟨3/7, 6/49⟩), 1, 44⟩, ⟨(⟨1, 0⟩, ⟨1, 0⟩), 3, 51⟩, ⟨(⟨6/7, 0⟩, ⟨1, 0⟩), 54, 51⟩]]
  x0 := (⟨0, 0⟩, ⟨0, 0⟩)

theorem cert52_ok : cert52.ok = true := by decide +kernel

/-- Exact candidate radius for p = 52. -/
noncomputable def R52 : ℝ := (-3/14 : ℝ) + (4/49 : ℝ) * Real.sqrt 14

/-- The 52 exact candidate centers (handoff order). -/
noncomputable def F52 : Fin 52 → Pt := ![
  ((1/14 : ℝ), (2/7 : ℝ) + (-3/49 : ℝ) * Real.sqrt 14),
  ((3/14 : ℝ), (2/7 : ℝ) + (-3/49 : ℝ) * Real.sqrt 14),
  ((5/14 : ℝ), (2/7 : ℝ) + (-3/49 : ℝ) * Real.sqrt 14),
  ((1/2 : ℝ), (2/7 : ℝ) + (-3/49 : ℝ) * Real.sqrt 14),
  ((9/14 : ℝ), (2/7 : ℝ) + (-3/49 : ℝ) * Real.sqrt 14),
  ((11/14 : ℝ), (2/7 : ℝ) + (-3/49 : ℝ) * Real.sqrt 14),
  ((13/14 : ℝ), (2/7 : ℝ) + (-3/49 : ℝ) * Real.sqrt 14),
  ((0 : ℝ), (5/14 : ℝ) + (-2/49 : ℝ) * Real.sqrt 14),
  ((1/7 : ℝ), (5/14 : ℝ) + (-2/49 : ℝ) * Real.sqrt 14),
  ((2/7 : ℝ), (5/14 : ℝ) + (-2/49 : ℝ) * Real.sqrt 14),
  ((3/7 : ℝ), (5/14 : ℝ) + (-2/49 : ℝ) * Real.sqrt 14),
  ((4/7 : ℝ), (5/14 : ℝ) + (-2/49 : ℝ) * Real.sqrt 14),
  ((5/7 : ℝ), (5/14 : ℝ) + (-2/49 : ℝ) * Real.sqrt 14),
  ((6/7 : ℝ), (5/14 : ℝ) + (-2/49 : ℝ) * Real.sqrt 14),
  ((1 : ℝ), (5/14 : ℝ) + (-2/49 : ℝ) * Real.sqrt 14),
  ((1/14 : ℝ), (3/7 : ℝ) + (-1/49 : ℝ) * Real.sqrt 14),
  ((3/14 : ℝ), (3/7 : ℝ) + (-1/49 : ℝ) * Real.sqrt 14),
  ((5/14 : ℝ), (3/7 : ℝ) + (-1/49 : ℝ) * Real.sqrt 14),
  ((1/2 : ℝ), (3/7 : ℝ) + (-1/49 : ℝ) * Real.sqrt 14),
  ((9/14 : ℝ), (3/7 : ℝ) + (-1/49 : ℝ) * Real.sqrt 14),
  ((11/14 : ℝ), (3/7 : ℝ) + (-1/49 : ℝ) * Real.sqrt 14),
  ((13/14 : ℝ), (3/7 : ℝ) + (-1/49 : ℝ) * Real.sqrt 14),
  ((0 : ℝ), (1/2 : ℝ)),
  ((1/7 : ℝ), (1/2 : ℝ)),
  ((2/7 : ℝ), (1/2 : ℝ)),
  ((3/7 : ℝ), (1/2 : ℝ)),
  ((4/7 : ℝ), (1/2 : ℝ)),
  ((5/7 : ℝ), (1/2 : ℝ)),
  ((6/7 : ℝ), (1/2 : ℝ)),
  ((1 : ℝ), (1/2 : ℝ)),
  ((1/14 : ℝ), (4/7 : ℝ) + (1/49 : ℝ) * Real.sqrt 14),
  ((3/14 : ℝ), (4/7 : ℝ) + (1/49 : ℝ) * Real.sqrt 14),
  ((5/14 : ℝ), (4/7 : ℝ) + (1/49 : ℝ) * Real.sqrt 14),
  ((1/2 : ℝ), (4/7 : ℝ) + (1/49 : ℝ) * Real.sqrt 14),
  ((9/14 : ℝ), (4/7 : ℝ) + (1/49 : ℝ) * Real.sqrt 14),
  ((11/14 : ℝ), (4/7 : ℝ) + (1/49 : ℝ) * Real.sqrt 14),
  ((13/14 : ℝ), (4/7 : ℝ) + (1/49 : ℝ) * Real.sqrt 14),
  ((0 : ℝ), (9/14 : ℝ) + (2/49 : ℝ) * Real.sqrt 14),
  ((1/7 : ℝ), (9/14 : ℝ) + (2/49 : ℝ) * Real.sqrt 14),
  ((2/7 : ℝ), (9/14 : ℝ) + (2/49 : ℝ) * Real.sqrt 14),
  ((3/7 : ℝ), (9/14 : ℝ) + (2/49 : ℝ) * Real.sqrt 14),
  ((4/7 : ℝ), (9/14 : ℝ) + (2/49 : ℝ) * Real.sqrt 14),
  ((5/7 : ℝ), (9/14 : ℝ) + (2/49 : ℝ) * Real.sqrt 14),
  ((6/7 : ℝ), (9/14 : ℝ) + (2/49 : ℝ) * Real.sqrt 14),
  ((1 : ℝ), (9/14 : ℝ) + (2/49 : ℝ) * Real.sqrt 14),
  ((1/14 : ℝ), (5/7 : ℝ) + (3/49 : ℝ) * Real.sqrt 14),
  ((3/14 : ℝ), (5/7 : ℝ) + (3/49 : ℝ) * Real.sqrt 14),
  ((5/14 : ℝ), (5/7 : ℝ) + (3/49 : ℝ) * Real.sqrt 14),
  ((1/2 : ℝ), (5/7 : ℝ) + (3/49 : ℝ) * Real.sqrt 14),
  ((9/14 : ℝ), (5/7 : ℝ) + (3/49 : ℝ) * Real.sqrt 14),
  ((11/14 : ℝ), (5/7 : ℝ) + (3/49 : ℝ) * Real.sqrt 14),
  ((13/14 : ℝ), (5/7 : ℝ) + (3/49 : ℝ) * Real.sqrt 14)]

lemma R52_eq : cert52.Rv = R52 := by
  show QD.val 14 ⟨-3/14, 4/49⟩ = R52
  unfold QD.val R52; push_cast; ring

lemma F52_eq : cert52.F = F52 := by
  funext i
  fin_cases i
  · show pv 14 (⟨1/14, 0⟩, ⟨2/7, -3/49⟩) = ((1/14 : ℝ), (2/7 : ℝ) + (-3/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨3/14, 0⟩, ⟨2/7, -3/49⟩) = ((3/14 : ℝ), (2/7 : ℝ) + (-3/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨5/14, 0⟩, ⟨2/7, -3/49⟩) = ((5/14 : ℝ), (2/7 : ℝ) + (-3/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨1/2, 0⟩, ⟨2/7, -3/49⟩) = ((1/2 : ℝ), (2/7 : ℝ) + (-3/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨9/14, 0⟩, ⟨2/7, -3/49⟩) = ((9/14 : ℝ), (2/7 : ℝ) + (-3/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨11/14, 0⟩, ⟨2/7, -3/49⟩) = ((11/14 : ℝ), (2/7 : ℝ) + (-3/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨13/14, 0⟩, ⟨2/7, -3/49⟩) = ((13/14 : ℝ), (2/7 : ℝ) + (-3/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨0, 0⟩, ⟨5/14, -2/49⟩) = ((0 : ℝ), (5/14 : ℝ) + (-2/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨1/7, 0⟩, ⟨5/14, -2/49⟩) = ((1/7 : ℝ), (5/14 : ℝ) + (-2/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨2/7, 0⟩, ⟨5/14, -2/49⟩) = ((2/7 : ℝ), (5/14 : ℝ) + (-2/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨3/7, 0⟩, ⟨5/14, -2/49⟩) = ((3/7 : ℝ), (5/14 : ℝ) + (-2/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨4/7, 0⟩, ⟨5/14, -2/49⟩) = ((4/7 : ℝ), (5/14 : ℝ) + (-2/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨5/7, 0⟩, ⟨5/14, -2/49⟩) = ((5/7 : ℝ), (5/14 : ℝ) + (-2/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨6/7, 0⟩, ⟨5/14, -2/49⟩) = ((6/7 : ℝ), (5/14 : ℝ) + (-2/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨1, 0⟩, ⟨5/14, -2/49⟩) = ((1 : ℝ), (5/14 : ℝ) + (-2/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨1/14, 0⟩, ⟨3/7, -1/49⟩) = ((1/14 : ℝ), (3/7 : ℝ) + (-1/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨3/14, 0⟩, ⟨3/7, -1/49⟩) = ((3/14 : ℝ), (3/7 : ℝ) + (-1/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨5/14, 0⟩, ⟨3/7, -1/49⟩) = ((5/14 : ℝ), (3/7 : ℝ) + (-1/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨1/2, 0⟩, ⟨3/7, -1/49⟩) = ((1/2 : ℝ), (3/7 : ℝ) + (-1/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨9/14, 0⟩, ⟨3/7, -1/49⟩) = ((9/14 : ℝ), (3/7 : ℝ) + (-1/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨11/14, 0⟩, ⟨3/7, -1/49⟩) = ((11/14 : ℝ), (3/7 : ℝ) + (-1/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨13/14, 0⟩, ⟨3/7, -1/49⟩) = ((13/14 : ℝ), (3/7 : ℝ) + (-1/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨0, 0⟩, ⟨1/2, 0⟩) = ((0 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨1/7, 0⟩, ⟨1/2, 0⟩) = ((1/7 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨2/7, 0⟩, ⟨1/2, 0⟩) = ((2/7 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨3/7, 0⟩, ⟨1/2, 0⟩) = ((3/7 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨4/7, 0⟩, ⟨1/2, 0⟩) = ((4/7 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨5/7, 0⟩, ⟨1/2, 0⟩) = ((5/7 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨6/7, 0⟩, ⟨1/2, 0⟩) = ((6/7 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨1, 0⟩, ⟨1/2, 0⟩) = ((1 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨1/14, 0⟩, ⟨4/7, 1/49⟩) = ((1/14 : ℝ), (4/7 : ℝ) + (1/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨3/14, 0⟩, ⟨4/7, 1/49⟩) = ((3/14 : ℝ), (4/7 : ℝ) + (1/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨5/14, 0⟩, ⟨4/7, 1/49⟩) = ((5/14 : ℝ), (4/7 : ℝ) + (1/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨1/2, 0⟩, ⟨4/7, 1/49⟩) = ((1/2 : ℝ), (4/7 : ℝ) + (1/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨9/14, 0⟩, ⟨4/7, 1/49⟩) = ((9/14 : ℝ), (4/7 : ℝ) + (1/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨11/14, 0⟩, ⟨4/7, 1/49⟩) = ((11/14 : ℝ), (4/7 : ℝ) + (1/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨13/14, 0⟩, ⟨4/7, 1/49⟩) = ((13/14 : ℝ), (4/7 : ℝ) + (1/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨0, 0⟩, ⟨9/14, 2/49⟩) = ((0 : ℝ), (9/14 : ℝ) + (2/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨1/7, 0⟩, ⟨9/14, 2/49⟩) = ((1/7 : ℝ), (9/14 : ℝ) + (2/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨2/7, 0⟩, ⟨9/14, 2/49⟩) = ((2/7 : ℝ), (9/14 : ℝ) + (2/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨3/7, 0⟩, ⟨9/14, 2/49⟩) = ((3/7 : ℝ), (9/14 : ℝ) + (2/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨4/7, 0⟩, ⟨9/14, 2/49⟩) = ((4/7 : ℝ), (9/14 : ℝ) + (2/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨5/7, 0⟩, ⟨9/14, 2/49⟩) = ((5/7 : ℝ), (9/14 : ℝ) + (2/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨6/7, 0⟩, ⟨9/14, 2/49⟩) = ((6/7 : ℝ), (9/14 : ℝ) + (2/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨1, 0⟩, ⟨9/14, 2/49⟩) = ((1 : ℝ), (9/14 : ℝ) + (2/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨1/14, 0⟩, ⟨5/7, 3/49⟩) = ((1/14 : ℝ), (5/7 : ℝ) + (3/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨3/14, 0⟩, ⟨5/7, 3/49⟩) = ((3/14 : ℝ), (5/7 : ℝ) + (3/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨5/14, 0⟩, ⟨5/7, 3/49⟩) = ((5/14 : ℝ), (5/7 : ℝ) + (3/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨1/2, 0⟩, ⟨5/7, 3/49⟩) = ((1/2 : ℝ), (5/7 : ℝ) + (3/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨9/14, 0⟩, ⟨5/7, 3/49⟩) = ((9/14 : ℝ), (5/7 : ℝ) + (3/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨11/14, 0⟩, ⟨5/7, 3/49⟩) = ((11/14 : ℝ), (5/7 : ℝ) + (3/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 14 (⟨13/14, 0⟩, ⟨5/7, 3/49⟩) = ((13/14 : ℝ), (5/7 : ℝ) + (3/49 : ℝ) * Real.sqrt 14)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring

/-- **T1 (p = 52)**: the centers lie in `Q` and `R52` is exactly the covering radius
of the candidate. -/
theorem p52_T1 : (∀ i, F52 i ∈ Q) ∧ IsLeast {r : ℝ | Cover Q F52 r} R52 := by
  rw [← F52_eq, ← R52_eq]; exact cert52.T1 cert52_ok

/-- Upper bound `rho 52 Q ≤ R52`. -/
theorem p52_ub : rho 52 Q ≤ R52 := by
  rw [← R52_eq]; exact cert52.ub cert52_ok

/-- **T2 (p = 52)**: every finite subset of `Q` has `52`-center radius `< R52`. -/
theorem p52_T2 : ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 52 (V : Set Pt) < R52 := by
  intro V hV; rw [← R52_eq]; exact cert52.T2 cert52_ok V hV

/-- **T3 (p = 52)**: conditional finite non-attainment. -/
theorem p52_T3 : rho 52 Q = R52 →
    ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 52 (V : Set Pt) < rho 52 Q := by
  intro hQ V hV; rw [hQ]; exact p52_T2 V hV

/-- **Main theorem for p = 52** (T1, upper bound, T2, T3). -/
theorem p52_main :
    ((∀ i, F52 i ∈ Q) ∧ IsLeast {r : ℝ | Cover Q F52 r} R52) ∧ rho 52 Q ≤ R52 ∧
    (∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 52 (V : Set Pt) < R52) ∧
    (rho 52 Q = R52 →
      ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 52 (V : Set Pt) < rho 52 Q) :=
  ⟨p52_T1, p52_ub, p52_T2, p52_T3⟩

end QH

/-! ===== part `DataP67.lean.part` (sha256 94f32ff379bf4463...) ===== -/

namespace QH

/-! ## p = 67: candidate `stagger_7_9` (handoff `p067/candidate_0.json`), d = 58 -/

/-- Certificate for p = 67 (generated by `generators/emit.py`; untrusted, re-checked
by `decide +kernel`). -/
def cert67 : Cert where
  d := 58
  np := 67
  cs := [(⟨1/14, 0⟩, ⟨5/18, -2/63⟩),
    (⟨3/14, 0⟩, ⟨5/18, -2/63⟩),
    (⟨5/14, 0⟩, ⟨5/18, -2/63⟩),
    (⟨1/2, 0⟩, ⟨5/18, -2/63⟩),
    (⟨9/14, 0⟩, ⟨5/18, -2/63⟩),
    (⟨11/14, 0⟩, ⟨5/18, -2/63⟩),
    (⟨13/14, 0⟩, ⟨5/18, -2/63⟩),
    (⟨0, 0⟩, ⟨1/3, -1/42⟩),
    (⟨1/7, 0⟩, ⟨1/3, -1/42⟩),
    (⟨2/7, 0⟩, ⟨1/3, -1/42⟩),
    (⟨3/7, 0⟩, ⟨1/3, -1/42⟩),
    (⟨4/7, 0⟩, ⟨1/3, -1/42⟩),
    (⟨5/7, 0⟩, ⟨1/3, -1/42⟩),
    (⟨6/7, 0⟩, ⟨1/3, -1/42⟩),
    (⟨1, 0⟩, ⟨1/3, -1/42⟩),
    (⟨1/14, 0⟩, ⟨7/18, -1/63⟩),
    (⟨3/14, 0⟩, ⟨7/18, -1/63⟩),
    (⟨5/14, 0⟩, ⟨7/18, -1/63⟩),
    (⟨1/2, 0⟩, ⟨7/18, -1/63⟩),
    (⟨9/14, 0⟩, ⟨7/18, -1/63⟩),
    (⟨11/14, 0⟩, ⟨7/18, -1/63⟩),
    (⟨13/14, 0⟩, ⟨7/18, -1/63⟩),
    (⟨0, 0⟩, ⟨4/9, -1/126⟩),
    (⟨1/7, 0⟩, ⟨4/9, -1/126⟩),
    (⟨2/7, 0⟩, ⟨4/9, -1/126⟩),
    (⟨3/7, 0⟩, ⟨4/9, -1/126⟩),
    (⟨4/7, 0⟩, ⟨4/9, -1/126⟩),
    (⟨5/7, 0⟩, ⟨4/9, -1/126⟩),
    (⟨6/7, 0⟩, ⟨4/9, -1/126⟩),
    (⟨1, 0⟩, ⟨4/9, -1/126⟩),
    (⟨1/14, 0⟩, ⟨1/2, 0⟩),
    (⟨3/14, 0⟩, ⟨1/2, 0⟩),
    (⟨5/14, 0⟩, ⟨1/2, 0⟩),
    (⟨1/2, 0⟩, ⟨1/2, 0⟩),
    (⟨9/14, 0⟩, ⟨1/2, 0⟩),
    (⟨11/14, 0⟩, ⟨1/2, 0⟩),
    (⟨13/14, 0⟩, ⟨1/2, 0⟩),
    (⟨0, 0⟩, ⟨5/9, 1/126⟩),
    (⟨1/7, 0⟩, ⟨5/9, 1/126⟩),
    (⟨2/7, 0⟩, ⟨5/9, 1/126⟩),
    (⟨3/7, 0⟩, ⟨5/9, 1/126⟩),
    (⟨4/7, 0⟩, ⟨5/9, 1/126⟩),
    (⟨5/7, 0⟩, ⟨5/9, 1/126⟩),
    (⟨6/7, 0⟩, ⟨5/9, 1/126⟩),
    (⟨1, 0⟩, ⟨5/9, 1/126⟩),
    (⟨1/14, 0⟩, ⟨11/18, 1/63⟩),
    (⟨3/14, 0⟩, ⟨11/18, 1/63⟩),
    (⟨5/14, 0⟩, ⟨11/18, 1/63⟩),
    (⟨1/2, 0⟩, ⟨11/18, 1/63⟩),
    (⟨9/14, 0⟩, ⟨11/18, 1/63⟩),
    (⟨11/14, 0⟩, ⟨11/18, 1/63⟩),
    (⟨13/14, 0⟩, ⟨11/18, 1/63⟩),
    (⟨0, 0⟩, ⟨2/3, 1/42⟩),
    (⟨1/7, 0⟩, ⟨2/3, 1/42⟩),
    (⟨2/7, 0⟩, ⟨2/3, 1/42⟩),
    (⟨3/7, 0⟩, ⟨2/3, 1/42⟩),
    (⟨4/7, 0⟩, ⟨2/3, 1/42⟩),
    (⟨5/7, 0⟩, ⟨2/3, 1/42⟩),
    (⟨6/7, 0⟩, ⟨2/3, 1/42⟩),
    (⟨1, 0⟩, ⟨2/3, 1/42⟩),
    (⟨1/14, 0⟩, ⟨13/18, 2/63⟩),
    (⟨3/14, 0⟩, ⟨13/18, 2/63⟩),
    (⟨5/14, 0⟩, ⟨13/18, 2/63⟩),
    (⟨1/2, 0⟩, ⟨13/18, 2/63⟩),
    (⟨9/14, 0⟩, ⟨13/18, 2/63⟩),
    (⟨11/14, 0⟩, ⟨13/18, 2/63⟩),
    (⟨13/14, 0⟩, ⟨13/18, 2/63⟩)]
  us := [(⟨-1/18, -1/126⟩, ⟨1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨1/14, 0⟩),
    (⟨0, 0⟩, ⟨-1/7, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨-1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨-1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨-1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨-1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨-1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨-1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨-1/14, 0⟩),
    (⟨1/18, 1/126⟩, ⟨1/14, 0⟩),
    (⟨1/18, 1/126⟩, ⟨1/14, 0⟩),
    (⟨1/18, 1/126⟩, ⟨1/14, 0⟩),
    (⟨1/18, 1/126⟩, ⟨1/14, 0⟩),
    (⟨1/18, 1/126⟩, ⟨1/14, 0⟩),
    (⟨1/18, 1/126⟩, ⟨1/14, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨-1/14, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨1/7, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨1/7, 0⟩),
    (⟨1/18, 1/126⟩, ⟨1/14, 0⟩),
    (⟨1/18, 1/126⟩, ⟨1/14, 0⟩),
    (⟨1/18, 1/126⟩, ⟨-1/14, 0⟩),
    (⟨0, 0⟩, ⟨-1/7, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨1/18, 1/126⟩, ⟨1/14, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨1/7, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨-1/7, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨-1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨-1/14, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨1/14, 0⟩),
    (⟨0, 0⟩, ⟨1/7, 0⟩),
    (⟨0, 0⟩, ⟨-1/7, 0⟩),
    (⟨1/18, 1/126⟩, ⟨-1/14, 0⟩),
    (⟨1/18, 1/126⟩, ⟨-1/14, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨-1/7, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨0, 0⟩, ⟨0, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨-1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨-1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨-1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨-1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨-1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨-1/14, 0⟩),
    (⟨-1/18, -1/126⟩, ⟨-1/14, 0⟩),
    (⟨0, 0⟩, ⟨1/7, 0⟩)]
  R := ⟨-2/9, 5/126⟩
  cells := [
    [⟨(⟨1/14, 0⟩, ⟨1/18, 1/126⟩), 11, 0⟩, ⟨(⟨0, 0⟩, ⟨5/9, -4/63⟩), 0, 0⟩, ⟨(⟨0, 0⟩, ⟨0, 0⟩), 2, 0⟩, ⟨(⟨1/7, 0⟩, ⟨0, 0⟩), 5, 1⟩, ⟨(⟨1/7, 0⟩, ⟨5/9, -4/63⟩), 12, 1⟩],
    [⟨(⟨3/14, 0⟩, ⟨1/18, 1/126⟩), 12, 1⟩, ⟨(⟨1/7, 0⟩, ⟨5/9, -4/63⟩), 4, 1⟩, ⟨(⟨1/7, 0⟩, ⟨0, 0⟩), 2, 1⟩, ⟨(⟨2/7, 0⟩, ⟨0, 0⟩), 6, 2⟩, ⟨(⟨2/7, 0⟩, ⟨5/9, -4/63⟩), 13, 2⟩],
    [⟨(⟨5/14, 0⟩, ⟨1/18, 1/126⟩), 13, 2⟩, ⟨(⟨2/7, 0⟩, ⟨5/9, -4/63⟩), 5, 2⟩, ⟨(⟨2/7, 0⟩, ⟨0, 0⟩), 2, 2⟩, ⟨(⟨3/7, 0⟩, ⟨0, 0⟩), 7, 3⟩, ⟨(⟨3/7, 0⟩, ⟨5/9, -4/63⟩), 14, 3⟩],
    [⟨(⟨1/2, 0⟩, ⟨1/18, 1/126⟩), 14, 3⟩, ⟨(⟨3/7, 0⟩, ⟨5/9, -4/63⟩), 6, 3⟩, ⟨(⟨3/7, 0⟩, ⟨0, 0⟩), 2, 3⟩, ⟨(⟨4/7, 0⟩, ⟨0, 0⟩), 8, 4⟩, ⟨(⟨4/7, 0⟩, ⟨5/9, -4/63⟩), 15, 4⟩],
    [⟨(⟨9/14, 0⟩, ⟨1/18, 1/126⟩), 15, 4⟩, ⟨(⟨4/7, 0⟩, ⟨5/9, -4/63⟩), 7, 4⟩, ⟨(⟨4/7, 0⟩, ⟨0, 0⟩), 2, 4⟩, ⟨(⟨5/7, 0⟩, ⟨0, 0⟩), 9, 5⟩, ⟨(⟨5/7, 0⟩, ⟨5/9, -4/63⟩), 16, 5⟩],
    [⟨(⟨11/14, 0⟩, ⟨1/18, 1/126⟩), 16, 13⟩, ⟨(⟨5/7, 0⟩, ⟨5/9, -4/63⟩), 8, 5⟩, ⟨(⟨5/7, 0⟩, ⟨0, 0⟩), 2, 5⟩, ⟨(⟨6/7, 0⟩, ⟨0, 0⟩), 10, 6⟩, ⟨(⟨6/7, 0⟩, ⟨5/9, -4/63⟩), 17, 13⟩],
    [⟨(⟨13/14, 0⟩, ⟨1/18, 1/126⟩), 17, 14⟩, ⟨(⟨6/7, 0⟩, ⟨5/9, -4/63⟩), 9, 13⟩, ⟨(⟨6/7, 0⟩, ⟨0, 0⟩), 2, 6⟩, ⟨(⟨1, 0⟩, ⟨0, 0⟩), 1, 6⟩, ⟨(⟨1, 0⟩, ⟨5/9, -4/63⟩), 18, 14⟩],
    [⟨(⟨0, 0⟩, ⟨1/9, 1/63⟩), 0, 15⟩, ⟨(⟨0, 0⟩, ⟨5/9, -4/63⟩), 4, 0⟩, ⟨(⟨1/14, 0⟩, ⟨1/18, 1/126⟩), 12, 0⟩, ⟨(⟨1/14, 0⟩, ⟨11/18, -1/18⟩), 19, 15⟩],
    [⟨(⟨1/7, 0⟩, ⟨1/9, 1/63⟩), 19, 16⟩, ⟨(⟨1/14, 0⟩, ⟨11/18, -1/18⟩), 11, 15⟩, ⟨(⟨1/14, 0⟩, ⟨1/18, 1/126⟩), 4, 0⟩, ⟨(⟨1/7, 0⟩, ⟨5/9, -4/63⟩), 5, 1⟩, ⟨(⟨3/14, 0⟩, ⟨1/18, 1/126⟩), 13, 1⟩, ⟨(⟨3/14, 0⟩, ⟨11/18, -1/18⟩), 20, 16⟩],
    [⟨(⟨2/7, 0⟩, ⟨1/9, 1/63⟩), 20, 17⟩, ⟨(⟨3/14, 0⟩, ⟨11/18, -1/18⟩), 12, 16⟩, ⟨(⟨3/14, 0⟩, ⟨1/18, 1/126⟩), 5, 1⟩, ⟨(⟨2/7, 0⟩, ⟨5/9, -4/63⟩), 6, 2⟩, ⟨(⟨5/14, 0⟩, ⟨1/18, 1/126⟩), 14, 2⟩, ⟨(⟨5/14, 0⟩, ⟨11/18, -1/18⟩), 21, 17⟩],
    [⟨(⟨3/7, 0⟩, ⟨1/9, 1/63⟩), 21, 18⟩, ⟨(⟨5/14, 0⟩, ⟨11/18, -1/18⟩), 13, 17⟩, ⟨(⟨5/14, 0⟩, ⟨1/18, 1/126⟩), 6, 2⟩, ⟨(⟨3/7, 0⟩, ⟨5/9, -4/63⟩), 7, 3⟩, ⟨(⟨1/2, 0⟩, ⟨1/18, 1/126⟩), 15, 3⟩, ⟨(⟨1/2, 0⟩, ⟨11/18, -1/18⟩), 22, 18⟩],
    [⟨(⟨4/7, 0⟩, ⟨1/9, 1/63⟩), 22, 19⟩, ⟨(⟨1/2, 0⟩, ⟨11/18, -1/18⟩), 14, 18⟩, ⟨(⟨1/2, 0⟩, ⟨1/18, 1/126⟩), 7, 3⟩, ⟨(⟨4/7, 0⟩, ⟨5/9, -4/63⟩), 8, 4⟩, ⟨(⟨9/14, 0⟩, ⟨1/18, 1/126⟩), 16, 4⟩, ⟨(⟨9/14, 0⟩, ⟨11/18, -1/18⟩), 23, 12⟩],
    [⟨(⟨5/7, 0⟩, ⟨1/9, 1/63⟩), 23, 12⟩, ⟨(⟨9/14, 0⟩, ⟨11/18, -1/18⟩), 15, 12⟩, ⟨(⟨9/14, 0⟩, ⟨1/18, 1/126⟩), 8, 4⟩, ⟨(⟨5/7, 0⟩, ⟨5/9, -4/63⟩), 9, 5⟩, ⟨(⟨11/14, 0⟩, ⟨1/18, 1/126⟩), 17, 13⟩, ⟨(⟨11/14, 0⟩, ⟨11/18, -1/18⟩), 24, 13⟩],
    [⟨(⟨6/7, 0⟩, ⟨1/9, 1/63⟩), 24, 20⟩, ⟨(⟨11/14, 0⟩, ⟨11/18, -1/18⟩), 16, 13⟩, ⟨(⟨11/14, 0⟩, ⟨1/18, 1/126⟩), 9, 13⟩, ⟨(⟨6/7, 0⟩, ⟨5/9, -4/63⟩), 10, 13⟩, ⟨(⟨13/14, 0⟩, ⟨1/18, 1/126⟩), 18, 14⟩, ⟨(⟨13/14, 0⟩, ⟨11/18, -1/18⟩), 25, 14⟩],
    [⟨(⟨13/14, 0⟩, ⟨11/18, -1/18⟩), 17, 14⟩, ⟨(⟨13/14, 0⟩, ⟨1/18, 1/126⟩), 10, 14⟩, ⟨(⟨1, 0⟩, ⟨5/9, -4/63⟩), 1, 14⟩, ⟨(⟨1, 0⟩, ⟨1/9, 1/63⟩), 25, 21⟩],
    [⟨(⟨1/14, 0⟩, ⟨1/6, 1/42⟩), 26, 22⟩, ⟨(⟨0, 0⟩, ⟨2/3, -1/21⟩), 0, 15⟩, ⟨(⟨0, 0⟩, ⟨1/9, 1/63⟩), 11, 15⟩, ⟨(⟨1/14, 0⟩, ⟨11/18, -1/18⟩), 12, 15⟩, ⟨(⟨1/7, 0⟩, ⟨1/9, 1/63⟩), 20, 16⟩, ⟨(⟨1/7, 0⟩, ⟨2/3, -1/21⟩), 27, 16⟩],
    [⟨(⟨3/14, 0⟩, ⟨1/6, 1/42⟩), 27, 23⟩, ⟨(⟨1/7, 0⟩, ⟨2/3, -1/21⟩), 19, 16⟩, ⟨(⟨1/7, 0⟩, ⟨1/9, 1/63⟩), 12, 16⟩, ⟨(⟨3/14, 0⟩, ⟨11/18, -1/18⟩), 13, 16⟩, ⟨(⟨2/7, 0⟩, ⟨1/9, 1/63⟩), 21, 17⟩, ⟨(⟨2/7, 0⟩, ⟨2/3, -1/21⟩), 28, 17⟩],
    [⟨(⟨5/14, 0⟩, ⟨1/6, 1/42⟩), 28, 24⟩, ⟨(⟨2/7, 0⟩, ⟨2/3, -1/21⟩), 20, 17⟩, ⟨(⟨2/7, 0⟩, ⟨1/9, 1/63⟩), 13, 17⟩, ⟨(⟨5/14, 0⟩, ⟨11/18, -1/18⟩), 14, 17⟩, ⟨(⟨3/7, 0⟩, ⟨1/9, 1/63⟩), 22, 18⟩, ⟨(⟨3/7, 0⟩, ⟨2/3, -1/21⟩), 29, 18⟩],
    [⟨(⟨1/2, 0⟩, ⟨1/6, 1/42⟩), 29, 25⟩, ⟨(⟨3/7, 0⟩, ⟨2/3, -1/21⟩), 21, 18⟩, ⟨(⟨3/7, 0⟩, ⟨1/9, 1/63⟩), 14, 18⟩, ⟨(⟨1/2, 0⟩, ⟨11/18, -1/18⟩), 15, 18⟩, ⟨(⟨4/7, 0⟩, ⟨1/9, 1/63⟩), 23, 19⟩, ⟨(⟨4/7, 0⟩, ⟨2/3, -1/21⟩), 30, 19⟩],
    [⟨(⟨9/14, 0⟩, ⟨1/6, 1/42⟩), 30, 27⟩, ⟨(⟨4/7, 0⟩, ⟨2/3, -1/21⟩), 22, 19⟩, ⟨(⟨4/7, 0⟩, ⟨1/9, 1/63⟩), 15, 19⟩, ⟨(⟨9/14, 0⟩, ⟨11/18, -1/18⟩), 16, 12⟩, ⟨(⟨5/7, 0⟩, ⟨1/9, 1/63⟩), 24, 12⟩, ⟨(⟨5/7, 0⟩, ⟨2/3, -1/21⟩), 31, 27⟩],
    [⟨(⟨11/14, 0⟩, ⟨1/6, 1/42⟩), 31, 20⟩, ⟨(⟨5/7, 0⟩, ⟨2/3, -1/21⟩), 23, 27⟩, ⟨(⟨5/7, 0⟩, ⟨1/9, 1/63⟩), 16, 12⟩, ⟨(⟨11/14, 0⟩, ⟨11/18, -1/18⟩), 17, 13⟩, ⟨(⟨6/7, 0⟩, ⟨1/9, 1/63⟩), 25, 20⟩, ⟨(⟨6/7, 0⟩, ⟨2/3, -1/21⟩), 32, 20⟩],
    [⟨(⟨13/14, 0⟩, ⟨1/6, 1/42⟩), 32, 21⟩, ⟨(⟨6/7, 0⟩, ⟨2/3, -1/21⟩), 24, 20⟩, ⟨(⟨6/7, 0⟩, ⟨1/9, 1/63⟩), 17, 20⟩, ⟨(⟨13/14, 0⟩, ⟨11/18, -1/18⟩), 18, 14⟩, ⟨(⟨1, 0⟩, ⟨1/9, 1/63⟩), 1, 21⟩, ⟨(⟨1, 0⟩, ⟨2/3, -1/21⟩), 33, 21⟩],
    [⟨(⟨0, 0⟩, ⟨2/9, 2/63⟩), 0, 22⟩, ⟨(⟨0, 0⟩, ⟨2/3, -1/21⟩), 19, 15⟩, ⟨(⟨1/14, 0⟩, ⟨1/6, 1/42⟩), 27, 22⟩, ⟨(⟨1/14, 0⟩, ⟨13/18, -5/126⟩), 34, 22⟩],
    [⟨(⟨1/7, 0⟩, ⟨2/9, 2/63⟩), 34, 23⟩, ⟨(⟨1/14, 0⟩, ⟨13/18, -5/126⟩), 26, 22⟩, ⟨(⟨1/14, 0⟩, ⟨1/6, 1/42⟩), 19, 22⟩, ⟨(⟨1/7, 0⟩, ⟨2/3, -1/21⟩), 20, 16⟩, ⟨(⟨3/14, 0⟩, ⟨1/6, 1/42⟩), 28, 23⟩, ⟨(⟨3/14, 0⟩, ⟨13/18, -5/126⟩), 35, 23⟩],
    [⟨(⟨2/7, 0⟩, ⟨2/9, 2/63⟩), 35, 24⟩, ⟨(⟨3/14, 0⟩, ⟨13/18, -5/126⟩), 27, 23⟩, ⟨(⟨3/14, 0⟩, ⟨1/6, 1/42⟩), 20, 23⟩, ⟨(⟨2/7, 0⟩, ⟨2/3, -1/21⟩), 21, 17⟩, ⟨(⟨5/14, 0⟩, ⟨1/6, 1/42⟩), 29, 24⟩, ⟨(⟨5/14, 0⟩, ⟨13/18, -5/126⟩), 36, 24⟩],
    [⟨(⟨3/7, 0⟩, ⟨2/9, 2/63⟩), 36, 25⟩, ⟨(⟨5/14, 0⟩, ⟨13/18, -5/126⟩), 28, 24⟩, ⟨(⟨5/14, 0⟩, ⟨1/6, 1/42⟩), 21, 24⟩, ⟨(⟨3/7, 0⟩, ⟨2/3, -1/21⟩), 22, 18⟩, ⟨(⟨1/2, 0⟩, ⟨1/6, 1/42⟩), 30, 25⟩, ⟨(⟨1/2, 0⟩, ⟨13/18, -5/126⟩), 37, 25⟩],
    [⟨(⟨4/7, 0⟩, ⟨2/9, 2/63⟩), 37, 33⟩, ⟨(⟨1/2, 0⟩, ⟨13/18, -5/126⟩), 29, 25⟩, ⟨(⟨1/2, 0⟩, ⟨1/6, 1/42⟩), 22, 25⟩, ⟨(⟨4/7, 0⟩, ⟨2/3, -1/21⟩), 23, 19⟩, ⟨(⟨9/14, 0⟩, ⟨1/6, 1/42⟩), 31, 27⟩, ⟨(⟨9/14, 0⟩, ⟨13/18, -5/126⟩), 38, 27⟩],
    [⟨(⟨5/7, 0⟩, ⟨2/9, 2/63⟩), 38, 34⟩, ⟨(⟨9/14, 0⟩, ⟨13/18, -5/126⟩), 30, 27⟩, ⟨(⟨9/14, 0⟩, ⟨1/6, 1/42⟩), 23, 27⟩, ⟨(⟨5/7, 0⟩, ⟨2/3, -1/21⟩), 24, 27⟩, ⟨(⟨11/14, 0⟩, ⟨1/6, 1/42⟩), 32, 20⟩, ⟨(⟨11/14, 0⟩, ⟨13/18, -5/126⟩), 39, 35⟩],
    [⟨(⟨6/7, 0⟩, ⟨2/9, 2/63⟩), 39, 35⟩, ⟨(⟨11/14, 0⟩, ⟨13/18, -5/126⟩), 31, 35⟩, ⟨(⟨11/14, 0⟩, ⟨1/6, 1/42⟩), 24, 20⟩, ⟨(⟨6/7, 0⟩, ⟨2/3, -1/21⟩), 25, 20⟩, ⟨(⟨13/14, 0⟩, ⟨1/6, 1/42⟩), 33, 21⟩, ⟨(⟨13/14, 0⟩, ⟨13/18, -5/126⟩), 40, 36⟩],
    [⟨(⟨13/14, 0⟩, ⟨13/18, -5/126⟩), 32, 36⟩, ⟨(⟨13/14, 0⟩, ⟨1/6, 1/42⟩), 25, 21⟩, ⟨(⟨1, 0⟩, ⟨2/3, -1/21⟩), 1, 21⟩, ⟨(⟨1, 0⟩, ⟨2/9, 2/63⟩), 40, 36⟩],
    [⟨(⟨1/14, 0⟩, ⟨5/18, 5/126⟩), 41, 30⟩, ⟨(⟨0, 0⟩, ⟨7/9, -2/63⟩), 0, 30⟩, ⟨(⟨0, 0⟩, ⟨2/9, 2/63⟩), 26, 22⟩, ⟨(⟨1/14, 0⟩, ⟨13/18, -5/126⟩), 27, 22⟩, ⟨(⟨1/7, 0⟩, ⟨2/9, 2/63⟩), 35, 23⟩, ⟨(⟨1/7, 0⟩, ⟨7/9, -2/63⟩), 42, 30⟩],
    [⟨(⟨3/14, 0⟩, ⟨5/18, 5/126⟩), 42, 38⟩, ⟨(⟨1/7, 0⟩, ⟨7/9, -2/63⟩), 34, 30⟩, ⟨(⟨1/7, 0⟩, ⟨2/9, 2/63⟩), 27, 23⟩, ⟨(⟨3/14, 0⟩, ⟨13/18, -5/126⟩), 28, 23⟩, ⟨(⟨2/7, 0⟩, ⟨2/9, 2/63⟩), 36, 24⟩, ⟨(⟨2/7, 0⟩, ⟨7/9, -2/63⟩), 43, 32⟩],
    [⟨(⟨5/14, 0⟩, ⟨5/18, 5/126⟩), 43, 32⟩, ⟨(⟨2/7, 0⟩, ⟨7/9, -2/63⟩), 35, 32⟩, ⟨(⟨2/7, 0⟩, ⟨2/9, 2/63⟩), 28, 24⟩, ⟨(⟨5/14, 0⟩, ⟨13/18, -5/126⟩), 29, 24⟩, ⟨(⟨3/7, 0⟩, ⟨2/9, 2/63⟩), 37, 25⟩, ⟨(⟨3/7, 0⟩, ⟨7/9, -2/63⟩), 44, 32⟩],
    [⟨(⟨1/2, 0⟩, ⟨5/18, 5/126⟩), 44, 33⟩, ⟨(⟨3/7, 0⟩, ⟨7/9, -2/63⟩), 36, 32⟩, ⟨(⟨3/7, 0⟩, ⟨2/9, 2/63⟩), 29, 25⟩, ⟨(⟨1/2, 0⟩, ⟨13/18, -5/126⟩), 30, 25⟩, ⟨(⟨4/7, 0⟩, ⟨2/9, 2/63⟩), 38, 33⟩, ⟨(⟨4/7, 0⟩, ⟨7/9, -2/63⟩), 45, 33⟩],
    [⟨(⟨9/14, 0⟩, ⟨5/18, 5/126⟩), 45, 34⟩, ⟨(⟨4/7, 0⟩, ⟨7/9, -2/63⟩), 37, 33⟩, ⟨(⟨4/7, 0⟩, ⟨2/9, 2/63⟩), 30, 33⟩, ⟨(⟨9/14, 0⟩, ⟨13/18, -5/126⟩), 31, 27⟩, ⟨(⟨5/7, 0⟩, ⟨2/9, 2/63⟩), 39, 34⟩, ⟨(⟨5/7, 0⟩, ⟨7/9, -2/63⟩), 46, 42⟩],
    [⟨(⟨11/14, 0⟩, ⟨5/18, 5/126⟩), 46, 42⟩, ⟨(⟨5/7, 0⟩, ⟨7/9, -2/63⟩), 38, 42⟩, ⟨(⟨5/7, 0⟩, ⟨2/9, 2/63⟩), 31, 34⟩, ⟨(⟨11/14, 0⟩, ⟨13/18, -5/126⟩), 32, 35⟩, ⟨(⟨6/7, 0⟩, ⟨2/9, 2/63⟩), 40, 35⟩, ⟨(⟨6/7, 0⟩, ⟨7/9, -2/63⟩), 47, 35⟩],
    [⟨(⟨13/14, 0⟩, ⟨5/18, 5/126⟩), 47, 44⟩, ⟨(⟨6/7, 0⟩, ⟨7/9, -2/63⟩), 39, 35⟩, ⟨(⟨6/7, 0⟩, ⟨2/9, 2/63⟩), 32, 35⟩, ⟨(⟨13/14, 0⟩, ⟨13/18, -5/126⟩), 33, 36⟩, ⟨(⟨1, 0⟩, ⟨2/9, 2/63⟩), 1, 36⟩, ⟨(⟨1, 0⟩, ⟨7/9, -2/63⟩), 48, 44⟩],
    [⟨(⟨0, 0⟩, ⟨1/3, 1/21⟩), 0, 45⟩, ⟨(⟨0, 0⟩, ⟨7/9, -2/63⟩), 34, 30⟩, ⟨(⟨1/14, 0⟩, ⟨5/18, 5/126⟩), 42, 30⟩, ⟨(⟨1/14, 0⟩, ⟨5/6, -1/42⟩), 49, 45⟩],
    [⟨(⟨1/7, 0⟩, ⟨1/3, 1/21⟩), 49, 38⟩, ⟨(⟨1/14, 0⟩, ⟨5/6, -1/42⟩), 41, 45⟩, ⟨(⟨1/14, 0⟩, ⟨5/18, 5/126⟩), 34, 30⟩, ⟨(⟨1/7, 0⟩, ⟨7/9, -2/63⟩), 35, 30⟩, ⟨(⟨3/14, 0⟩, ⟨5/18, 5/126⟩), 43, 38⟩, ⟨(⟨3/14, 0⟩, ⟨5/6, -1/42⟩), 50, 38⟩],
    [⟨(⟨2/7, 0⟩, ⟨1/3, 1/21⟩), 50, 47⟩, ⟨(⟨3/14, 0⟩, ⟨5/6, -1/42⟩), 42, 38⟩, ⟨(⟨3/14, 0⟩, ⟨5/18, 5/126⟩), 35, 38⟩, ⟨(⟨2/7, 0⟩, ⟨7/9, -2/63⟩), 36, 32⟩, ⟨(⟨5/14, 0⟩, ⟨5/18, 5/126⟩), 44, 32⟩, ⟨(⟨5/14, 0⟩, ⟨5/6, -1/42⟩), 51, 40⟩],
    [⟨(⟨3/7, 0⟩, ⟨1/3, 1/21⟩), 51, 40⟩, ⟨(⟨5/14, 0⟩, ⟨5/6, -1/42⟩), 43, 40⟩, ⟨(⟨5/14, 0⟩, ⟨5/18, 5/126⟩), 36, 32⟩, ⟨(⟨3/7, 0⟩, ⟨7/9, -2/63⟩), 37, 32⟩, ⟨(⟨1/2, 0⟩, ⟨5/18, 5/126⟩), 45, 33⟩, ⟨(⟨1/2, 0⟩, ⟨5/6, -1/42⟩), 52, 40⟩],
    [⟨(⟨4/7, 0⟩, ⟨1/3, 1/21⟩), 52, 49⟩, ⟨(⟨1/2, 0⟩, ⟨5/6, -1/42⟩), 44, 40⟩, ⟨(⟨1/2, 0⟩, ⟨5/18, 5/126⟩), 37, 33⟩, ⟨(⟨4/7, 0⟩, ⟨7/9, -2/63⟩), 38, 33⟩, ⟨(⟨9/14, 0⟩, ⟨5/18, 5/126⟩), 46, 34⟩, ⟨(⟨9/14, 0⟩, ⟨5/6, -1/42⟩), 53, 49⟩],
    [⟨(⟨5/7, 0⟩, ⟨1/3, 1/21⟩), 53, 49⟩, ⟨(⟨9/14, 0⟩, ⟨5/6, -1/42⟩), 45, 49⟩, ⟨(⟨9/14, 0⟩, ⟨5/18, 5/126⟩), 38, 34⟩, ⟨(⟨5/7, 0⟩, ⟨7/9, -2/63⟩), 39, 42⟩, ⟨(⟨11/14, 0⟩, ⟨5/18, 5/126⟩), 47, 42⟩, ⟨(⟨11/14, 0⟩, ⟨5/6, -1/42⟩), 54, 50⟩],
    [⟨(⟨6/7, 0⟩, ⟨1/3, 1/21⟩), 54, 50⟩, ⟨(⟨11/14, 0⟩, ⟨5/6, -1/42⟩), 46, 50⟩, ⟨(⟨11/14, 0⟩, ⟨5/18, 5/126⟩), 39, 42⟩, ⟨(⟨6/7, 0⟩, ⟨7/9, -2/63⟩), 40, 35⟩, ⟨(⟨13/14, 0⟩, ⟨5/18, 5/126⟩), 48, 44⟩, ⟨(⟨13/14, 0⟩, ⟨5/6, -1/42⟩), 55, 44⟩],
    [⟨(⟨13/14, 0⟩, ⟨5/6, -1/42⟩), 47, 44⟩, ⟨(⟨13/14, 0⟩, ⟨5/18, 5/126⟩), 40, 44⟩, ⟨(⟨1, 0⟩, ⟨7/9, -2/63⟩), 1, 44⟩, ⟨(⟨1, 0⟩, ⟨1/3, 1/21⟩), 55, 51⟩],
    [⟨(⟨1/14, 0⟩, ⟨7/18, 1/18⟩), 56, 53⟩, ⟨(⟨0, 0⟩, ⟨8/9, -1/63⟩), 0, 45⟩, ⟨(⟨0, 0⟩, ⟨1/3, 1/21⟩), 41, 45⟩, ⟨(⟨1/14, 0⟩, ⟨5/6, -1/42⟩), 42, 45⟩, ⟨(⟨1/7, 0⟩, ⟨1/3, 1/21⟩), 50, 38⟩, ⟨(⟨1/7, 0⟩, ⟨8/9, -1/63⟩), 57, 53⟩],
    [⟨(⟨3/14, 0⟩, ⟨7/18, 1/18⟩), 57, 53⟩, ⟨(⟨1/7, 0⟩, ⟨8/9, -1/63⟩), 49, 53⟩, ⟨(⟨1/7, 0⟩, ⟨1/3, 1/21⟩), 42, 38⟩, ⟨(⟨3/14, 0⟩, ⟨5/6, -1/42⟩), 43, 38⟩, ⟨(⟨2/7, 0⟩, ⟨1/3, 1/21⟩), 51, 47⟩, ⟨(⟨2/7, 0⟩, ⟨8/9, -1/63⟩), 58, 47⟩],
    [⟨(⟨5/14, 0⟩, ⟨7/18, 1/18⟩), 58, 47⟩, ⟨(⟨2/7, 0⟩, ⟨8/9, -1/63⟩), 50, 47⟩, ⟨(⟨2/7, 0⟩, ⟨1/3, 1/21⟩), 43, 47⟩, ⟨(⟨5/14, 0⟩, ⟨5/6, -1/42⟩), 44, 40⟩, ⟨(⟨3/7, 0⟩, ⟨1/3, 1/21⟩), 52, 40⟩, ⟨(⟨3/7, 0⟩, ⟨8/9, -1/63⟩), 59, 48⟩],
    [⟨(⟨1/2, 0⟩, ⟨7/18, 1/18⟩), 59, 48⟩, ⟨(⟨3/7, 0⟩, ⟨8/9, -1/63⟩), 51, 48⟩, ⟨(⟨3/7, 0⟩, ⟨1/3, 1/21⟩), 44, 40⟩, ⟨(⟨1/2, 0⟩, ⟨5/6, -1/42⟩), 45, 40⟩, ⟨(⟨4/7, 0⟩, ⟨1/3, 1/21⟩), 53, 49⟩, ⟨(⟨4/7, 0⟩, ⟨8/9, -1/63⟩), 60, 48⟩],
    [⟨(⟨9/14, 0⟩, ⟨7/18, 1/18⟩), 60, 57⟩, ⟨(⟨4/7, 0⟩, ⟨8/9, -1/63⟩), 52, 48⟩, ⟨(⟨4/7, 0⟩, ⟨1/3, 1/21⟩), 45, 49⟩, ⟨(⟨9/14, 0⟩, ⟨5/6, -1/42⟩), 46, 49⟩, ⟨(⟨5/7, 0⟩, ⟨1/3, 1/21⟩), 54, 49⟩, ⟨(⟨5/7, 0⟩, ⟨8/9, -1/63⟩), 61, 57⟩],
    [⟨(⟨11/14, 0⟩, ⟨7/18, 1/18⟩), 61, 58⟩, ⟨(⟨5/7, 0⟩, ⟨8/9, -1/63⟩), 53, 57⟩, ⟨(⟨5/7, 0⟩, ⟨1/3, 1/21⟩), 46, 49⟩, ⟨(⟨11/14, 0⟩, ⟨5/6, -1/42⟩), 47, 50⟩, ⟨(⟨6/7, 0⟩, ⟨1/3, 1/21⟩), 55, 50⟩, ⟨(⟨6/7, 0⟩, ⟨8/9, -1/63⟩), 62, 50⟩],
    [⟨(⟨13/14, 0⟩, ⟨7/18, 1/18⟩), 62, 59⟩, ⟨(⟨6/7, 0⟩, ⟨8/9, -1/63⟩), 54, 50⟩, ⟨(⟨6/7, 0⟩, ⟨1/3, 1/21⟩), 47, 50⟩, ⟨(⟨13/14, 0⟩, ⟨5/6, -1/42⟩), 48, 44⟩, ⟨(⟨1, 0⟩, ⟨1/3, 1/21⟩), 1, 51⟩, ⟨(⟨1, 0⟩, ⟨8/9, -1/63⟩), 63, 51⟩],
    [⟨(⟨0, 0⟩, ⟨4/9, 4/63⟩), 0, 60⟩, ⟨(⟨0, 0⟩, ⟨8/9, -1/63⟩), 49, 45⟩, ⟨(⟨1/14, 0⟩, ⟨7/18, 1/18⟩), 57, 53⟩, ⟨(⟨1/14, 0⟩, ⟨17/18, -1/126⟩), 64, 60⟩],
    [⟨(⟨1/7, 0⟩, ⟨4/9, 4/63⟩), 64, 61⟩, ⟨(⟨1/14, 0⟩, ⟨17/18, -1/126⟩), 56, 60⟩, ⟨(⟨1/14, 0⟩, ⟨7/18, 1/18⟩), 49, 53⟩, ⟨(⟨1/7, 0⟩, ⟨8/9, -1/63⟩), 50, 53⟩, ⟨(⟨3/14, 0⟩, ⟨7/18, 1/18⟩), 58, 53⟩, ⟨(⟨3/14, 0⟩, ⟨17/18, -1/126⟩), 65, 61⟩],
    [⟨(⟨2/7, 0⟩, ⟨4/9, 4/63⟩), 65, 62⟩, ⟨(⟨3/14, 0⟩, ⟨17/18, -1/126⟩), 57, 61⟩, ⟨(⟨3/14, 0⟩, ⟨7/18, 1/18⟩), 50, 53⟩, ⟨(⟨2/7, 0⟩, ⟨8/9, -1/63⟩), 51, 47⟩, ⟨(⟨5/14, 0⟩, ⟨7/18, 1/18⟩), 59, 47⟩, ⟨(⟨5/14, 0⟩, ⟨17/18, -1/126⟩), 66, 62⟩],
    [⟨(⟨3/7, 0⟩, ⟨4/9, 4/63⟩), 66, 63⟩, ⟨(⟨5/14, 0⟩, ⟨17/18, -1/126⟩), 58, 62⟩, ⟨(⟨5/14, 0⟩, ⟨7/18, 1/18⟩), 51, 47⟩, ⟨(⟨3/7, 0⟩, ⟨8/9, -1/63⟩), 52, 48⟩, ⟨(⟨1/2, 0⟩, ⟨7/18, 1/18⟩), 60, 48⟩, ⟨(⟨1/2, 0⟩, ⟨17/18, -1/126⟩), 67, 63⟩],
    [⟨(⟨4/7, 0⟩, ⟨4/9, 4/63⟩), 67, 64⟩, ⟨(⟨1/2, 0⟩, ⟨17/18, -1/126⟩), 59, 63⟩, ⟨(⟨1/2, 0⟩, ⟨7/18, 1/18⟩), 52, 48⟩, ⟨(⟨4/7, 0⟩, ⟨8/9, -1/63⟩), 53, 48⟩, ⟨(⟨9/14, 0⟩, ⟨7/18, 1/18⟩), 61, 57⟩, ⟨(⟨9/14, 0⟩, ⟨17/18, -1/126⟩), 68, 57⟩],
    [⟨(⟨5/7, 0⟩, ⟨4/9, 4/63⟩), 68, 65⟩, ⟨(⟨9/14, 0⟩, ⟨17/18, -1/126⟩), 60, 57⟩, ⟨(⟨9/14, 0⟩, ⟨7/18, 1/18⟩), 53, 57⟩, ⟨(⟨5/7, 0⟩, ⟨8/9, -1/63⟩), 54, 57⟩, ⟨(⟨11/14, 0⟩, ⟨7/18, 1/18⟩), 62, 58⟩, ⟨(⟨11/14, 0⟩, ⟨17/18, -1/126⟩), 69, 58⟩],
    [⟨(⟨6/7, 0⟩, ⟨4/9, 4/63⟩), 69, 58⟩, ⟨(⟨11/14, 0⟩, ⟨17/18, -1/126⟩), 61, 58⟩, ⟨(⟨11/14, 0⟩, ⟨7/18, 1/18⟩), 54, 58⟩, ⟨(⟨6/7, 0⟩, ⟨8/9, -1/63⟩), 55, 50⟩, ⟨(⟨13/14, 0⟩, ⟨7/18, 1/18⟩), 63, 59⟩, ⟨(⟨13/14, 0⟩, ⟨17/18, -1/126⟩), 70, 59⟩],
    [⟨(⟨13/14, 0⟩, ⟨17/18, -1/126⟩), 62, 59⟩, ⟨(⟨13/14, 0⟩, ⟨7/18, 1/18⟩), 55, 59⟩, ⟨(⟨1, 0⟩, ⟨8/9, -1/63⟩), 1, 51⟩, ⟨(⟨1, 0⟩, ⟨4/9, 4/63⟩), 70, 59⟩],
    [⟨(⟨0, 0⟩, ⟨4/9, 4/63⟩), 56, 60⟩, ⟨(⟨1/14, 0⟩, ⟨17/18, -1/126⟩), 57, 60⟩, ⟨(⟨1/7, 0⟩, ⟨4/9, 4/63⟩), 65, 61⟩, ⟨(⟨1/7, 0⟩, ⟨1, 0⟩), 3, 61⟩, ⟨(⟨0, 0⟩, ⟨1, 0⟩), 0, 60⟩],
    [⟨(⟨1/7, 0⟩, ⟨4/9, 4/63⟩), 57, 61⟩, ⟨(⟨3/14, 0⟩, ⟨17/18, -1/126⟩), 58, 61⟩, ⟨(⟨2/7, 0⟩, ⟨4/9, 4/63⟩), 66, 62⟩, ⟨(⟨2/7, 0⟩, ⟨1, 0⟩), 3, 62⟩, ⟨(⟨1/7, 0⟩, ⟨1, 0⟩), 64, 61⟩],
    [⟨(⟨2/7, 0⟩, ⟨4/9, 4/63⟩), 58, 62⟩, ⟨(⟨5/14, 0⟩, ⟨17/18, -1/126⟩), 59, 62⟩, ⟨(⟨3/7, 0⟩, ⟨4/9, 4/63⟩), 67, 63⟩, ⟨(⟨3/7, 0⟩, ⟨1, 0⟩), 3, 63⟩, ⟨(⟨2/7, 0⟩, ⟨1, 0⟩), 65, 62⟩],
    [⟨(⟨3/7, 0⟩, ⟨4/9, 4/63⟩), 59, 63⟩, ⟨(⟨1/2, 0⟩, ⟨17/18, -1/126⟩), 60, 63⟩, ⟨(⟨4/7, 0⟩, ⟨4/9, 4/63⟩), 68, 64⟩, ⟨(⟨4/7, 0⟩, ⟨1, 0⟩), 3, 64⟩, ⟨(⟨3/7, 0⟩, ⟨1, 0⟩), 66, 63⟩],
    [⟨(⟨4/7, 0⟩, ⟨4/9, 4/63⟩), 60, 64⟩, ⟨(⟨9/14, 0⟩, ⟨17/18, -1/126⟩), 61, 57⟩, ⟨(⟨5/7, 0⟩, ⟨4/9, 4/63⟩), 69, 65⟩, ⟨(⟨5/7, 0⟩, ⟨1, 0⟩), 3, 65⟩, ⟨(⟨4/7, 0⟩, ⟨1, 0⟩), 67, 64⟩],
    [⟨(⟨5/7, 0⟩, ⟨4/9, 4/63⟩), 61, 65⟩, ⟨(⟨11/14, 0⟩, ⟨17/18, -1/126⟩), 62, 58⟩, ⟨(⟨6/7, 0⟩, ⟨4/9, 4/63⟩), 70, 58⟩, ⟨(⟨6/7, 0⟩, ⟨1, 0⟩), 3, 66⟩, ⟨(⟨5/7, 0⟩, ⟨1, 0⟩), 68, 65⟩],
    [⟨(⟨6/7, 0⟩, ⟨4/9, 4/63⟩), 62, 58⟩, ⟨(⟨13/14, 0⟩, ⟨17/18, -1/126⟩), 63, 59⟩, ⟨(⟨1, 0⟩, ⟨4/9, 4/63⟩), 1, 59⟩, ⟨(⟨1, 0⟩, ⟨1, 0⟩), 3, 66⟩, ⟨(⟨6/7, 0⟩, ⟨1, 0⟩), 69, 66⟩]]
  x0 := (⟨0, 0⟩, ⟨0, 0⟩)

theorem cert67_ok : cert67.ok = true := by decide +kernel

/-- Exact candidate radius for p = 67. -/
noncomputable def R67 : ℝ := (-2/9 : ℝ) + (5/126 : ℝ) * Real.sqrt 58

/-- The 67 exact candidate centers (handoff order). -/
noncomputable def F67 : Fin 67 → Pt := ![
  ((1/14 : ℝ), (5/18 : ℝ) + (-2/63 : ℝ) * Real.sqrt 58),
  ((3/14 : ℝ), (5/18 : ℝ) + (-2/63 : ℝ) * Real.sqrt 58),
  ((5/14 : ℝ), (5/18 : ℝ) + (-2/63 : ℝ) * Real.sqrt 58),
  ((1/2 : ℝ), (5/18 : ℝ) + (-2/63 : ℝ) * Real.sqrt 58),
  ((9/14 : ℝ), (5/18 : ℝ) + (-2/63 : ℝ) * Real.sqrt 58),
  ((11/14 : ℝ), (5/18 : ℝ) + (-2/63 : ℝ) * Real.sqrt 58),
  ((13/14 : ℝ), (5/18 : ℝ) + (-2/63 : ℝ) * Real.sqrt 58),
  ((0 : ℝ), (1/3 : ℝ) + (-1/42 : ℝ) * Real.sqrt 58),
  ((1/7 : ℝ), (1/3 : ℝ) + (-1/42 : ℝ) * Real.sqrt 58),
  ((2/7 : ℝ), (1/3 : ℝ) + (-1/42 : ℝ) * Real.sqrt 58),
  ((3/7 : ℝ), (1/3 : ℝ) + (-1/42 : ℝ) * Real.sqrt 58),
  ((4/7 : ℝ), (1/3 : ℝ) + (-1/42 : ℝ) * Real.sqrt 58),
  ((5/7 : ℝ), (1/3 : ℝ) + (-1/42 : ℝ) * Real.sqrt 58),
  ((6/7 : ℝ), (1/3 : ℝ) + (-1/42 : ℝ) * Real.sqrt 58),
  ((1 : ℝ), (1/3 : ℝ) + (-1/42 : ℝ) * Real.sqrt 58),
  ((1/14 : ℝ), (7/18 : ℝ) + (-1/63 : ℝ) * Real.sqrt 58),
  ((3/14 : ℝ), (7/18 : ℝ) + (-1/63 : ℝ) * Real.sqrt 58),
  ((5/14 : ℝ), (7/18 : ℝ) + (-1/63 : ℝ) * Real.sqrt 58),
  ((1/2 : ℝ), (7/18 : ℝ) + (-1/63 : ℝ) * Real.sqrt 58),
  ((9/14 : ℝ), (7/18 : ℝ) + (-1/63 : ℝ) * Real.sqrt 58),
  ((11/14 : ℝ), (7/18 : ℝ) + (-1/63 : ℝ) * Real.sqrt 58),
  ((13/14 : ℝ), (7/18 : ℝ) + (-1/63 : ℝ) * Real.sqrt 58),
  ((0 : ℝ), (4/9 : ℝ) + (-1/126 : ℝ) * Real.sqrt 58),
  ((1/7 : ℝ), (4/9 : ℝ) + (-1/126 : ℝ) * Real.sqrt 58),
  ((2/7 : ℝ), (4/9 : ℝ) + (-1/126 : ℝ) * Real.sqrt 58),
  ((3/7 : ℝ), (4/9 : ℝ) + (-1/126 : ℝ) * Real.sqrt 58),
  ((4/7 : ℝ), (4/9 : ℝ) + (-1/126 : ℝ) * Real.sqrt 58),
  ((5/7 : ℝ), (4/9 : ℝ) + (-1/126 : ℝ) * Real.sqrt 58),
  ((6/7 : ℝ), (4/9 : ℝ) + (-1/126 : ℝ) * Real.sqrt 58),
  ((1 : ℝ), (4/9 : ℝ) + (-1/126 : ℝ) * Real.sqrt 58),
  ((1/14 : ℝ), (1/2 : ℝ)),
  ((3/14 : ℝ), (1/2 : ℝ)),
  ((5/14 : ℝ), (1/2 : ℝ)),
  ((1/2 : ℝ), (1/2 : ℝ)),
  ((9/14 : ℝ), (1/2 : ℝ)),
  ((11/14 : ℝ), (1/2 : ℝ)),
  ((13/14 : ℝ), (1/2 : ℝ)),
  ((0 : ℝ), (5/9 : ℝ) + (1/126 : ℝ) * Real.sqrt 58),
  ((1/7 : ℝ), (5/9 : ℝ) + (1/126 : ℝ) * Real.sqrt 58),
  ((2/7 : ℝ), (5/9 : ℝ) + (1/126 : ℝ) * Real.sqrt 58),
  ((3/7 : ℝ), (5/9 : ℝ) + (1/126 : ℝ) * Real.sqrt 58),
  ((4/7 : ℝ), (5/9 : ℝ) + (1/126 : ℝ) * Real.sqrt 58),
  ((5/7 : ℝ), (5/9 : ℝ) + (1/126 : ℝ) * Real.sqrt 58),
  ((6/7 : ℝ), (5/9 : ℝ) + (1/126 : ℝ) * Real.sqrt 58),
  ((1 : ℝ), (5/9 : ℝ) + (1/126 : ℝ) * Real.sqrt 58),
  ((1/14 : ℝ), (11/18 : ℝ) + (1/63 : ℝ) * Real.sqrt 58),
  ((3/14 : ℝ), (11/18 : ℝ) + (1/63 : ℝ) * Real.sqrt 58),
  ((5/14 : ℝ), (11/18 : ℝ) + (1/63 : ℝ) * Real.sqrt 58),
  ((1/2 : ℝ), (11/18 : ℝ) + (1/63 : ℝ) * Real.sqrt 58),
  ((9/14 : ℝ), (11/18 : ℝ) + (1/63 : ℝ) * Real.sqrt 58),
  ((11/14 : ℝ), (11/18 : ℝ) + (1/63 : ℝ) * Real.sqrt 58),
  ((13/14 : ℝ), (11/18 : ℝ) + (1/63 : ℝ) * Real.sqrt 58),
  ((0 : ℝ), (2/3 : ℝ) + (1/42 : ℝ) * Real.sqrt 58),
  ((1/7 : ℝ), (2/3 : ℝ) + (1/42 : ℝ) * Real.sqrt 58),
  ((2/7 : ℝ), (2/3 : ℝ) + (1/42 : ℝ) * Real.sqrt 58),
  ((3/7 : ℝ), (2/3 : ℝ) + (1/42 : ℝ) * Real.sqrt 58),
  ((4/7 : ℝ), (2/3 : ℝ) + (1/42 : ℝ) * Real.sqrt 58),
  ((5/7 : ℝ), (2/3 : ℝ) + (1/42 : ℝ) * Real.sqrt 58),
  ((6/7 : ℝ), (2/3 : ℝ) + (1/42 : ℝ) * Real.sqrt 58),
  ((1 : ℝ), (2/3 : ℝ) + (1/42 : ℝ) * Real.sqrt 58),
  ((1/14 : ℝ), (13/18 : ℝ) + (2/63 : ℝ) * Real.sqrt 58),
  ((3/14 : ℝ), (13/18 : ℝ) + (2/63 : ℝ) * Real.sqrt 58),
  ((5/14 : ℝ), (13/18 : ℝ) + (2/63 : ℝ) * Real.sqrt 58),
  ((1/2 : ℝ), (13/18 : ℝ) + (2/63 : ℝ) * Real.sqrt 58),
  ((9/14 : ℝ), (13/18 : ℝ) + (2/63 : ℝ) * Real.sqrt 58),
  ((11/14 : ℝ), (13/18 : ℝ) + (2/63 : ℝ) * Real.sqrt 58),
  ((13/14 : ℝ), (13/18 : ℝ) + (2/63 : ℝ) * Real.sqrt 58)]

lemma R67_eq : cert67.Rv = R67 := by
  show QD.val 58 ⟨-2/9, 5/126⟩ = R67
  unfold QD.val R67; push_cast; ring

lemma F67_eq : cert67.F = F67 := by
  funext i
  fin_cases i
  · show pv 58 (⟨1/14, 0⟩, ⟨5/18, -2/63⟩) = ((1/14 : ℝ), (5/18 : ℝ) + (-2/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨3/14, 0⟩, ⟨5/18, -2/63⟩) = ((3/14 : ℝ), (5/18 : ℝ) + (-2/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨5/14, 0⟩, ⟨5/18, -2/63⟩) = ((5/14 : ℝ), (5/18 : ℝ) + (-2/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨1/2, 0⟩, ⟨5/18, -2/63⟩) = ((1/2 : ℝ), (5/18 : ℝ) + (-2/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨9/14, 0⟩, ⟨5/18, -2/63⟩) = ((9/14 : ℝ), (5/18 : ℝ) + (-2/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨11/14, 0⟩, ⟨5/18, -2/63⟩) = ((11/14 : ℝ), (5/18 : ℝ) + (-2/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨13/14, 0⟩, ⟨5/18, -2/63⟩) = ((13/14 : ℝ), (5/18 : ℝ) + (-2/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨0, 0⟩, ⟨1/3, -1/42⟩) = ((0 : ℝ), (1/3 : ℝ) + (-1/42 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨1/7, 0⟩, ⟨1/3, -1/42⟩) = ((1/7 : ℝ), (1/3 : ℝ) + (-1/42 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨2/7, 0⟩, ⟨1/3, -1/42⟩) = ((2/7 : ℝ), (1/3 : ℝ) + (-1/42 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨3/7, 0⟩, ⟨1/3, -1/42⟩) = ((3/7 : ℝ), (1/3 : ℝ) + (-1/42 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨4/7, 0⟩, ⟨1/3, -1/42⟩) = ((4/7 : ℝ), (1/3 : ℝ) + (-1/42 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨5/7, 0⟩, ⟨1/3, -1/42⟩) = ((5/7 : ℝ), (1/3 : ℝ) + (-1/42 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨6/7, 0⟩, ⟨1/3, -1/42⟩) = ((6/7 : ℝ), (1/3 : ℝ) + (-1/42 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨1, 0⟩, ⟨1/3, -1/42⟩) = ((1 : ℝ), (1/3 : ℝ) + (-1/42 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨1/14, 0⟩, ⟨7/18, -1/63⟩) = ((1/14 : ℝ), (7/18 : ℝ) + (-1/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨3/14, 0⟩, ⟨7/18, -1/63⟩) = ((3/14 : ℝ), (7/18 : ℝ) + (-1/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨5/14, 0⟩, ⟨7/18, -1/63⟩) = ((5/14 : ℝ), (7/18 : ℝ) + (-1/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨1/2, 0⟩, ⟨7/18, -1/63⟩) = ((1/2 : ℝ), (7/18 : ℝ) + (-1/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨9/14, 0⟩, ⟨7/18, -1/63⟩) = ((9/14 : ℝ), (7/18 : ℝ) + (-1/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨11/14, 0⟩, ⟨7/18, -1/63⟩) = ((11/14 : ℝ), (7/18 : ℝ) + (-1/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨13/14, 0⟩, ⟨7/18, -1/63⟩) = ((13/14 : ℝ), (7/18 : ℝ) + (-1/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨0, 0⟩, ⟨4/9, -1/126⟩) = ((0 : ℝ), (4/9 : ℝ) + (-1/126 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨1/7, 0⟩, ⟨4/9, -1/126⟩) = ((1/7 : ℝ), (4/9 : ℝ) + (-1/126 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨2/7, 0⟩, ⟨4/9, -1/126⟩) = ((2/7 : ℝ), (4/9 : ℝ) + (-1/126 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨3/7, 0⟩, ⟨4/9, -1/126⟩) = ((3/7 : ℝ), (4/9 : ℝ) + (-1/126 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨4/7, 0⟩, ⟨4/9, -1/126⟩) = ((4/7 : ℝ), (4/9 : ℝ) + (-1/126 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨5/7, 0⟩, ⟨4/9, -1/126⟩) = ((5/7 : ℝ), (4/9 : ℝ) + (-1/126 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨6/7, 0⟩, ⟨4/9, -1/126⟩) = ((6/7 : ℝ), (4/9 : ℝ) + (-1/126 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨1, 0⟩, ⟨4/9, -1/126⟩) = ((1 : ℝ), (4/9 : ℝ) + (-1/126 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨1/14, 0⟩, ⟨1/2, 0⟩) = ((1/14 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨3/14, 0⟩, ⟨1/2, 0⟩) = ((3/14 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨5/14, 0⟩, ⟨1/2, 0⟩) = ((5/14 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨1/2, 0⟩, ⟨1/2, 0⟩) = ((1/2 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨9/14, 0⟩, ⟨1/2, 0⟩) = ((9/14 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨11/14, 0⟩, ⟨1/2, 0⟩) = ((11/14 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨13/14, 0⟩, ⟨1/2, 0⟩) = ((13/14 : ℝ), (1/2 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨0, 0⟩, ⟨5/9, 1/126⟩) = ((0 : ℝ), (5/9 : ℝ) + (1/126 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨1/7, 0⟩, ⟨5/9, 1/126⟩) = ((1/7 : ℝ), (5/9 : ℝ) + (1/126 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨2/7, 0⟩, ⟨5/9, 1/126⟩) = ((2/7 : ℝ), (5/9 : ℝ) + (1/126 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨3/7, 0⟩, ⟨5/9, 1/126⟩) = ((3/7 : ℝ), (5/9 : ℝ) + (1/126 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨4/7, 0⟩, ⟨5/9, 1/126⟩) = ((4/7 : ℝ), (5/9 : ℝ) + (1/126 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨5/7, 0⟩, ⟨5/9, 1/126⟩) = ((5/7 : ℝ), (5/9 : ℝ) + (1/126 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨6/7, 0⟩, ⟨5/9, 1/126⟩) = ((6/7 : ℝ), (5/9 : ℝ) + (1/126 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨1, 0⟩, ⟨5/9, 1/126⟩) = ((1 : ℝ), (5/9 : ℝ) + (1/126 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨1/14, 0⟩, ⟨11/18, 1/63⟩) = ((1/14 : ℝ), (11/18 : ℝ) + (1/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨3/14, 0⟩, ⟨11/18, 1/63⟩) = ((3/14 : ℝ), (11/18 : ℝ) + (1/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨5/14, 0⟩, ⟨11/18, 1/63⟩) = ((5/14 : ℝ), (11/18 : ℝ) + (1/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨1/2, 0⟩, ⟨11/18, 1/63⟩) = ((1/2 : ℝ), (11/18 : ℝ) + (1/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨9/14, 0⟩, ⟨11/18, 1/63⟩) = ((9/14 : ℝ), (11/18 : ℝ) + (1/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨11/14, 0⟩, ⟨11/18, 1/63⟩) = ((11/14 : ℝ), (11/18 : ℝ) + (1/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨13/14, 0⟩, ⟨11/18, 1/63⟩) = ((13/14 : ℝ), (11/18 : ℝ) + (1/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨0, 0⟩, ⟨2/3, 1/42⟩) = ((0 : ℝ), (2/3 : ℝ) + (1/42 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨1/7, 0⟩, ⟨2/3, 1/42⟩) = ((1/7 : ℝ), (2/3 : ℝ) + (1/42 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨2/7, 0⟩, ⟨2/3, 1/42⟩) = ((2/7 : ℝ), (2/3 : ℝ) + (1/42 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨3/7, 0⟩, ⟨2/3, 1/42⟩) = ((3/7 : ℝ), (2/3 : ℝ) + (1/42 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨4/7, 0⟩, ⟨2/3, 1/42⟩) = ((4/7 : ℝ), (2/3 : ℝ) + (1/42 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨5/7, 0⟩, ⟨2/3, 1/42⟩) = ((5/7 : ℝ), (2/3 : ℝ) + (1/42 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨6/7, 0⟩, ⟨2/3, 1/42⟩) = ((6/7 : ℝ), (2/3 : ℝ) + (1/42 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨1, 0⟩, ⟨2/3, 1/42⟩) = ((1 : ℝ), (2/3 : ℝ) + (1/42 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨1/14, 0⟩, ⟨13/18, 2/63⟩) = ((1/14 : ℝ), (13/18 : ℝ) + (2/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨3/14, 0⟩, ⟨13/18, 2/63⟩) = ((3/14 : ℝ), (13/18 : ℝ) + (2/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨5/14, 0⟩, ⟨13/18, 2/63⟩) = ((5/14 : ℝ), (13/18 : ℝ) + (2/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨1/2, 0⟩, ⟨13/18, 2/63⟩) = ((1/2 : ℝ), (13/18 : ℝ) + (2/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨9/14, 0⟩, ⟨13/18, 2/63⟩) = ((9/14 : ℝ), (13/18 : ℝ) + (2/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨11/14, 0⟩, ⟨13/18, 2/63⟩) = ((11/14 : ℝ), (13/18 : ℝ) + (2/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring
  · show pv 58 (⟨13/14, 0⟩, ⟨13/18, 2/63⟩) = ((13/14 : ℝ), (13/18 : ℝ) + (2/63 : ℝ) * Real.sqrt 58)
    refine Prod.ext ?_ ?_ <;> simp only [pv, QD.val] <;> push_cast <;> ring

/-- **T1 (p = 67)**: the centers lie in `Q` and `R67` is exactly the covering radius
of the candidate. -/
theorem p67_T1 : (∀ i, F67 i ∈ Q) ∧ IsLeast {r : ℝ | Cover Q F67 r} R67 := by
  rw [← F67_eq, ← R67_eq]; exact cert67.T1 cert67_ok

/-- Upper bound `rho 67 Q ≤ R67`. -/
theorem p67_ub : rho 67 Q ≤ R67 := by
  rw [← R67_eq]; exact cert67.ub cert67_ok

/-- **T2 (p = 67)**: every finite subset of `Q` has `67`-center radius `< R67`. -/
theorem p67_T2 : ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 67 (V : Set Pt) < R67 := by
  intro V hV; rw [← R67_eq]; exact cert67.T2 cert67_ok V hV

/-- **T3 (p = 67)**: conditional finite non-attainment. -/
theorem p67_T3 : rho 67 Q = R67 →
    ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 67 (V : Set Pt) < rho 67 Q := by
  intro hQ V hV; rw [hQ]; exact p67_T2 V hV

/-- **Main theorem for p = 67** (T1, upper bound, T2, T3). -/
theorem p67_main :
    ((∀ i, F67 i ∈ Q) ∧ IsLeast {r : ℝ | Cover Q F67 r} R67) ∧ rho 67 Q ≤ R67 ∧
    (∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 67 (V : Set Pt) < R67) ∧
    (rho 67 Q = R67 →
      ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 67 (V : Set Pt) < rho 67 Q) :=
  ⟨p67_T1, p67_ub, p67_T2, p67_T3⟩

end QH

/-! ===== part `Summary.lean.part` (sha256 6feb722a110efe80...) ===== -/

namespace QH

/-! ## Summary -/

/-- **All six handoff candidates** (p = 10, 22, 27, 45, 52, 67): for each, T1 (centers in
`Q`, `R_p` is exactly the candidate's covering radius), the upper bound `rho p Q ≤ R_p`,
T2 (every finite `V ⊆ Q` has `rho p V < R_p`) and T3 (conditional finite
non-attainment). -/
theorem qh_main :
    (((∀ i, F10 i ∈ Q) ∧ IsLeast {r : ℝ | Cover Q F10 r} R10) ∧ rho 10 Q ≤ R10 ∧
      (∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 10 (V : Set Pt) < R10) ∧
      (rho 10 Q = R10 →
        ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 10 (V : Set Pt) < rho 10 Q)) ∧
    (((∀ i, F22 i ∈ Q) ∧ IsLeast {r : ℝ | Cover Q F22 r} R22) ∧ rho 22 Q ≤ R22 ∧
      (∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 22 (V : Set Pt) < R22) ∧
      (rho 22 Q = R22 →
        ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 22 (V : Set Pt) < rho 22 Q)) ∧
    (((∀ i, F27 i ∈ Q) ∧ IsLeast {r : ℝ | Cover Q F27 r} R27) ∧ rho 27 Q ≤ R27 ∧
      (∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 27 (V : Set Pt) < R27) ∧
      (rho 27 Q = R27 →
        ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 27 (V : Set Pt) < rho 27 Q)) ∧
    (((∀ i, F45 i ∈ Q) ∧ IsLeast {r : ℝ | Cover Q F45 r} R45) ∧ rho 45 Q ≤ R45 ∧
      (∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 45 (V : Set Pt) < R45) ∧
      (rho 45 Q = R45 →
        ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 45 (V : Set Pt) < rho 45 Q)) ∧
    (((∀ i, F52 i ∈ Q) ∧ IsLeast {r : ℝ | Cover Q F52 r} R52) ∧ rho 52 Q ≤ R52 ∧
      (∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 52 (V : Set Pt) < R52) ∧
      (rho 52 Q = R52 →
        ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 52 (V : Set Pt) < rho 52 Q)) ∧
    (((∀ i, F67 i ∈ Q) ∧ IsLeast {r : ℝ | Cover Q F67 r} R67) ∧ rho 67 Q ≤ R67 ∧
      (∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 67 (V : Set Pt) < R67) ∧
      (rho 67 Q = R67 →
        ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 67 (V : Set Pt) < rho 67 Q)) :=
  ⟨p10_main, p22_main, p27_main, p45_main, p52_main, p67_main⟩

end QH
