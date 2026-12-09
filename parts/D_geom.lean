/-!
# Plane geometry: orientation, the barycentric triangle lemma, the fan lemma

`orient`, `bary1`, `bary2`, `bary_sum`, `tri_identity`, `tri`, `fanP`, `fan` and `edge_of_con`
are verbatim copies from `QHMain.lean` (namespace `QH`).  `edge_bis`, the four side lemmas and
the circumcenter `circ` are new.
-/

namespace P9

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

/-- Edge on the bisector of `fi` (owner) and `fj`. -/
lemma edge_bis (a b x fi fj : Pt) (ha : sqd a fi = sqd a fj) (hb : sqd b fi = sqd b fj)
    (hdot : 0 < (-(b.2 - a.2)) * (2 * (fi.1 - fj.1)) + (b.1 - a.1) * (2 * (fi.2 - fj.2)))
    (hx : sqd x fi ≤ sqd x fj) : 0 ≤ orient a b x := by
  refine edge_of_con a b x (2 * (fi.1 - fj.1), 2 * (fi.2 - fj.2))
    ((fj.1 ^ 2 + fj.2 ^ 2) - (fi.1 ^ 2 + fi.2 ^ 2)) ?_ ?_ hdot ?_
  · simp only [sqd] at ha; linarith
  · simp only [sqd] at ha hb; linarith
  · simp only [sqd] at hx; linarith

lemma edge_x0 (a b x : Pt) (ha : a.1 = 0) (hb : b.1 = 0) (hd : b.2 < a.2) (hx : 0 ≤ x.1) :
    0 ≤ orient a b x := by
  unfold orient; rw [ha, hb]; nlinarith

lemma edge_x1 (a b x : Pt) (ha : a.1 = 1) (hb : b.1 = 1) (hd : a.2 < b.2) (hx : x.1 ≤ 1) :
    0 ≤ orient a b x := by
  unfold orient; rw [ha, hb]; nlinarith

lemma edge_y0 (a b x : Pt) (ha : a.2 = 0) (hb : b.2 = 0) (hd : a.1 < b.1) (hx : 0 ≤ x.2) :
    0 ≤ orient a b x := by
  unfold orient; rw [ha, hb]; nlinarith

lemma edge_y1 (a b x : Pt) (ha : a.2 = 1) (hb : b.2 = 1) (hd : b.1 < a.1) (hx : x.2 ≤ 1) :
    0 ≤ orient a b x := by
  unfold orient; rw [ha, hb]; nlinarith

/-- Circumcenter of `p q r` (meaningful when `orient p q r ≠ 0`). -/
def cD (p q r : Pt) : ℝ := 2 * ((q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1))
def cA (p q : Pt) : ℝ := (q.1 ^ 2 + q.2 ^ 2) - (p.1 ^ 2 + p.2 ^ 2)
def cNx (p q r : Pt) : ℝ := cA p q * (r.2 - p.2) - cA p r * (q.2 - p.2)
def cNy (p q r : Pt) : ℝ := (q.1 - p.1) * cA p r - (r.1 - p.1) * cA p q
noncomputable def circ (p q r : Pt) : Pt := (cNx p q r * (cD p q r)⁻¹, cNy p q r * (cD p q r)⁻¹)

lemma circ_lin (p q r : Pt) (h : orient p q r ≠ 0) :
    2 * ((q.1 - p.1) * (circ p q r).1 + (q.2 - p.2) * (circ p q r).2) = cA p q ∧
    2 * ((r.1 - p.1) * (circ p q r).1 + (r.2 - p.2) * (circ p q r).2) = cA p r := by
  have hD : cD p q r ≠ 0 := by
    unfold cD; unfold orient at h; intro h0; apply h; linarith
  have k1 : 2 * ((q.1 - p.1) * cNx p q r + (q.2 - p.2) * cNy p q r) = cA p q * cD p q r := by
    unfold cNx cNy cD; ring
  have k2 : 2 * ((r.1 - p.1) * cNx p q r + (r.2 - p.2) * cNy p q r) = cA p r * cD p q r := by
    unfold cNx cNy cD; ring
  simp only [circ]
  constructor
  · calc 2 * ((q.1 - p.1) * (cNx p q r * (cD p q r)⁻¹) + (q.2 - p.2) * (cNy p q r * (cD p q r)⁻¹))
        = (2 * ((q.1 - p.1) * cNx p q r + (q.2 - p.2) * cNy p q r)) * (cD p q r)⁻¹ := by ring
      _ = cA p q := by rw [k1, mul_assoc, mul_inv_cancel₀ hD, mul_one]
  · calc 2 * ((r.1 - p.1) * (cNx p q r * (cD p q r)⁻¹) + (r.2 - p.2) * (cNy p q r * (cD p q r)⁻¹))
        = (2 * ((r.1 - p.1) * cNx p q r + (r.2 - p.2) * cNy p q r)) * (cD p q r)⁻¹ := by ring
      _ = cA p r := by rw [k2, mul_assoc, mul_inv_cancel₀ hD, mul_one]

lemma circ_eq_q (p q r : Pt) (h : orient p q r ≠ 0) : sqd (circ p q r) p = sqd (circ p q r) q := by
  have h1 := (circ_lin p q r h).1
  have e : sqd (circ p q r) p - sqd (circ p q r) q
      = -cA p q + 2 * ((q.1 - p.1) * (circ p q r).1 + (q.2 - p.2) * (circ p q r).2) := by
    unfold sqd cA; ring
  linarith

lemma circ_eq_r (p q r : Pt) (h : orient p q r ≠ 0) : sqd (circ p q r) p = sqd (circ p q r) r := by
  have h1 := (circ_lin p q r h).2
  have e : sqd (circ p q r) p - sqd (circ p q r) r
      = -cA p r + 2 * ((r.1 - p.1) * (circ p q r).1 + (r.2 - p.2) * (circ p q r).2) := by
    unfold sqd cA; ring
  linarith

end P9
