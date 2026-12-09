/-!
# Verified rational interval evaluation of polynomial expressions

`PE` is a syntax of polynomial expressions with rational constants and variables indexed by
`ℕ`.  `PE.ev` evaluates over the reals, `PE.iv` computes a rational interval enclosure from a
rational box, and `PE.iv_sound` proves the enclosure.  Sign conditions at the root box are
then checked by kernel evaluation (`decide +kernel`) of `PE.iv`.
-/

namespace P9

/-- Polynomial expressions. -/
inductive PE : Type
  | cst : ℚ → PE
  | var : ℕ → PE
  | add : PE → PE → PE
  | sub : PE → PE → PE
  | mul : PE → PE → PE
  | neg : PE → PE
  | sq : PE → PE
  | inv : PE → PE
  deriving Inhabited

/-- Real evaluation. -/
noncomputable def PE.ev (x : ℕ → ℝ) : PE → ℝ
  | .cst q => (q : ℝ)
  | .var i => x i
  | .add a b => a.ev x + b.ev x
  | .sub a b => a.ev x - b.ev x
  | .mul a b => a.ev x * b.ev x
  | .neg a => - a.ev x
  | .sq a => a.ev x ^ 2
  | .inv a => (a.ev x)⁻¹

/-- Interval product. -/
def imul (p q : ℚ × ℚ) : ℚ × ℚ :=
  (min (min (p.1 * q.1) (p.1 * q.2)) (min (p.2 * q.1) (p.2 * q.2)),
   max (max (p.1 * q.1) (p.1 * q.2)) (max (p.2 * q.1) (p.2 * q.2)))

/-- Interval square. -/
def isq (p : ℚ × ℚ) : ℚ × ℚ :=
  if 0 ≤ p.1 then (p.1 * p.1, p.2 * p.2)
  else if p.2 ≤ 0 then (p.2 * p.2, p.1 * p.1)
  else (0, max (p.1 * p.1) (p.2 * p.2))

/-- Interval enclosure over the box `B` (variable `i` ranges over `B.getD i (0,0)`). -/
def PE.iv (B : List (ℚ × ℚ)) : PE → ℚ × ℚ
  | .cst q => (q, q)
  | .var i => B.getD i (0, 0)
  | .add a b => ((a.iv B).1 + (b.iv B).1, (a.iv B).2 + (b.iv B).2)
  | .sub a b => ((a.iv B).1 - (b.iv B).2, (a.iv B).2 - (b.iv B).1)
  | .mul a b => imul (a.iv B) (b.iv B)
  | .neg a => (-(a.iv B).2, -(a.iv B).1)
  | .sq a => isq (a.iv B)
  | .inv a => (1 / (a.iv B).2, 1 / (a.iv B).1)

/-- Validity: every reciprocal is taken of an interval not containing `0`. -/
def PE.ok (B : List (ℚ × ℚ)) : PE → Bool
  | .cst _ => true
  | .var _ => true
  | .add a b => a.ok B && b.ok B
  | .sub a b => a.ok B && b.ok B
  | .mul a b => a.ok B && b.ok B
  | .neg a => a.ok B
  | .sq a => a.ok B
  | .inv a => a.ok B && (decide (0 < (a.iv B).1) || decide ((a.iv B).2 < 0))

/-- A real point lies in the rational box. -/
def InB (B : List (ℚ × ℚ)) (x : ℕ → ℝ) : Prop :=
  ∀ i, ((B.getD i (0, 0)).1 : ℝ) ≤ x i ∧ x i ≤ ((B.getD i (0, 0)).2 : ℝ)

lemma mul_lo_aux (x y l1 h1 l2 h2 : ℝ) (hx1 : l1 ≤ x) (hx2 : x ≤ h1) (hy1 : l2 ≤ y)
    (hy2 : y ≤ h2) :
    min (min (l1 * l2) (l1 * h2)) (min (h1 * l2) (h1 * h2)) ≤ x * y := by
  have A : min (l1 * y) (h1 * y) ≤ x * y := by
    rcases le_total 0 y with hy | hy
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have B1 : min (l1 * l2) (l1 * h2) ≤ l1 * y := by
    rcases le_total 0 l1 with hl | hl
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have B2 : min (h1 * l2) (h1 * h2) ≤ h1 * y := by
    rcases le_total 0 h1 with hl | hl
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  calc min (min (l1 * l2) (l1 * h2)) (min (h1 * l2) (h1 * h2))
      ≤ min (l1 * y) (h1 * y) := min_le_min B1 B2
    _ ≤ x * y := A

lemma mul_hi_aux (x y l1 h1 l2 h2 : ℝ) (hx1 : l1 ≤ x) (hx2 : x ≤ h1) (hy1 : l2 ≤ y)
    (hy2 : y ≤ h2) :
    x * y ≤ max (max (l1 * l2) (l1 * h2)) (max (h1 * l2) (h1 * h2)) := by
  have A : x * y ≤ max (l1 * y) (h1 * y) := by
    rcases le_total 0 y with hy | hy
    · exact (by nlinarith : x * y ≤ h1 * y).trans (le_max_right _ _)
    · exact (by nlinarith : x * y ≤ l1 * y).trans (le_max_left _ _)
  have B1 : l1 * y ≤ max (l1 * l2) (l1 * h2) := by
    rcases le_total 0 l1 with hl | hl
    · exact (by nlinarith : l1 * y ≤ l1 * h2).trans (le_max_right _ _)
    · exact (by nlinarith : l1 * y ≤ l1 * l2).trans (le_max_left _ _)
  have B2 : h1 * y ≤ max (h1 * l2) (h1 * h2) := by
    rcases le_total 0 h1 with hl | hl
    · exact (by nlinarith : h1 * y ≤ h1 * h2).trans (le_max_right _ _)
    · exact (by nlinarith : h1 * y ≤ h1 * l2).trans (le_max_left _ _)
  calc x * y ≤ max (l1 * y) (h1 * y) := A
    _ ≤ max (max (l1 * l2) (l1 * h2)) (max (h1 * l2) (h1 * h2)) := max_le_max B1 B2

lemma imul_sound (p q : ℚ × ℚ) (x y : ℝ) (hx : (p.1 : ℝ) ≤ x ∧ x ≤ (p.2 : ℝ))
    (hy : (q.1 : ℝ) ≤ y ∧ y ≤ (q.2 : ℝ)) :
    ((imul p q).1 : ℝ) ≤ x * y ∧ x * y ≤ ((imul p q).2 : ℝ) := by
  unfold imul
  simp only [Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  exact ⟨mul_lo_aux x y _ _ _ _ hx.1 hx.2 hy.1 hy.2, mul_hi_aux x y _ _ _ _ hx.1 hx.2 hy.1 hy.2⟩

lemma isq_sound (p : ℚ × ℚ) (x : ℝ) (hx : (p.1 : ℝ) ≤ x ∧ x ≤ (p.2 : ℝ)) :
    ((isq p).1 : ℝ) ≤ x ^ 2 ∧ x ^ 2 ≤ ((isq p).2 : ℝ) := by
  obtain ⟨h1, h2⟩ := hx
  unfold isq
  split_ifs with ha hb
  · have ha' : (0 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast ha
    simp only [Rat.cast_mul]
    constructor <;> nlinarith
  · have hb' : (p.2 : ℝ) ≤ 0 := by exact_mod_cast hb
    simp only [Rat.cast_mul]
    constructor <;> nlinarith
  · simp only [Rat.cast_zero, Rat.cast_max, Rat.cast_mul]
    refine ⟨sq_nonneg x, ?_⟩
    rcases le_total 0 x with hx0 | hx0
    · exact (by nlinarith : x ^ 2 ≤ (p.2 : ℝ) * p.2).trans (le_max_right _ _)
    · exact (by nlinarith : x ^ 2 ≤ (p.1 : ℝ) * p.1).trans (le_max_left _ _)

lemma inv_sound (p : ℚ × ℚ) (y : ℝ) (hy : (p.1 : ℝ) ≤ y ∧ y ≤ (p.2 : ℝ))
    (hp : 0 < p.1 ∨ p.2 < 0) :
    ((1 / p.2 : ℚ) : ℝ) ≤ y⁻¹ ∧ y⁻¹ ≤ ((1 / p.1 : ℚ) : ℝ) := by
  obtain ⟨h1, h2⟩ := hy
  simp only [one_div, Rat.cast_inv]
  rcases hp with hp | hp
  · have hp' : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp
    have hy0 : 0 < y := lt_of_lt_of_le hp' h1
    exact ⟨inv_anti₀ hy0 h2, inv_anti₀ hp' h1⟩
  · have hp' : (p.2 : ℝ) < 0 := by exact_mod_cast hp
    have hy0 : y < 0 := lt_of_le_of_lt h2 hp'
    constructor
    · rw [inv_le_inv_of_neg hp' hy0]; exact h2
    · rw [inv_le_inv_of_neg hy0 (lt_of_le_of_lt h1 (lt_of_le_of_lt h2 hp'))]; exact h1

/-- Soundness of the interval enclosure. -/
theorem PE.iv_sound (B : List (ℚ × ℚ)) (x : ℕ → ℝ) (hB : InB B x) :
    ∀ e : PE, e.ok B = true → ((e.iv B).1 : ℝ) ≤ e.ev x ∧ e.ev x ≤ ((e.iv B).2 : ℝ)
  | .cst q, _ => by simp [PE.iv, PE.ev]
  | .var i, _ => by simpa [PE.iv, PE.ev] using hB i
  | .add a b, h => by
      simp only [PE.ok, Bool.and_eq_true] at h
      have ha := PE.iv_sound B x hB a h.1
      have hb := PE.iv_sound B x hB b h.2
      simp only [PE.iv, PE.ev, Rat.cast_add]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  | .sub a b, h => by
      simp only [PE.ok, Bool.and_eq_true] at h
      have ha := PE.iv_sound B x hB a h.1
      have hb := PE.iv_sound B x hB b h.2
      simp only [PE.iv, PE.ev, Rat.cast_sub]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  | .mul a b, h => by
      simp only [PE.ok, Bool.and_eq_true] at h
      simp only [PE.iv, PE.ev]
      exact imul_sound _ _ _ _ (PE.iv_sound B x hB a h.1) (PE.iv_sound B x hB b h.2)
  | .neg a, h => by
      simp only [PE.ok] at h
      have ha := PE.iv_sound B x hB a h
      simp only [PE.iv, PE.ev, Rat.cast_neg]
      constructor <;> linarith [ha.1, ha.2]
  | .sq a, h => by
      simp only [PE.ok] at h
      simp only [PE.iv, PE.ev]
      exact isq_sound _ _ (PE.iv_sound B x hB a h)
  | .inv a, h => by
      simp only [PE.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      simp only [PE.iv, PE.ev]
      exact inv_sound _ _ (PE.iv_sound B x hB a h.1) h.2

/-- Positivity check. -/
def PE.posB (B : List (ℚ × ℚ)) (e : PE) : Bool := e.ok B && decide (0 < (e.iv B).1)

/-- Nonnegativity check. -/
def PE.nonnegB (B : List (ℚ × ℚ)) (e : PE) : Bool := e.ok B && decide (0 ≤ (e.iv B).1)

/-- Upper check `e ≤ u`. -/
def PE.leB (B : List (ℚ × ℚ)) (e : PE) (u : ℚ) : Bool := e.ok B && decide ((e.iv B).2 ≤ u)

theorem PE.posB_sound (B : List (ℚ × ℚ)) (x : ℕ → ℝ) (hB : InB B x) (e : PE)
    (h : e.posB B = true) : 0 < e.ev x := by
  simp only [PE.posB, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (0 : ℚ) < (e.iv B).1 := h.2
  have h2 := (PE.iv_sound B x hB e h.1).1
  have h3 : (0 : ℝ) < ((e.iv B).1 : ℝ) := by exact_mod_cast h1
  linarith

theorem PE.nonnegB_sound (B : List (ℚ × ℚ)) (x : ℕ → ℝ) (hB : InB B x) (e : PE)
    (h : e.nonnegB B = true) : 0 ≤ e.ev x := by
  simp only [PE.nonnegB, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (0 : ℚ) ≤ (e.iv B).1 := h.2
  have h2 := (PE.iv_sound B x hB e h.1).1
  have h3 : (0 : ℝ) ≤ ((e.iv B).1 : ℝ) := by exact_mod_cast h1
  linarith

theorem PE.leB_sound (B : List (ℚ × ℚ)) (x : ℕ → ℝ) (hB : InB B x) (e : PE) (u : ℚ)
    (h : e.leB B u = true) : e.ev x ≤ (u : ℝ) := by
  simp only [PE.leB, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (e.iv B).2 ≤ u := h.2
  have h2 := (PE.iv_sound B x hB e h.1).2
  have h3 : ((e.iv B).2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast h1
  linarith

end P9
