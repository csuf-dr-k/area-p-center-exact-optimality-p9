/-!
# p = 9: exact global optimality of the nine-disk covering of the unit square

Definitions.  `Pt`, `sqd`, `Q`, `Cover`, `Feas`, `rho` are verbatim copies of the
`QHMain.lean` conventions (namespace `QH` there).  The root system `f1 … f4, g` and the
isolating box are transcribed from the frozen claim (journal entry 4).

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P9

open Set Filter Topology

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

lemma sqd_nonneg (u v : Pt) : 0 ≤ sqd u v := by unfold sqd; positivity

/-! ## The root system (variables `a b c k t`, `H = 1/2`, `d = (H - b)/2`) -/

noncomputable def f1 (a b _c _k t : ℝ) : ℝ := a ^ 2 + ((1 / 2 - b) / 2) ^ 2 - t
noncomputable def f2 (_a b c _k t : ℝ) : ℝ := c ^ 2 + b ^ 2 - t
noncomputable def f3 (a _b _c k t : ℝ) : ℝ := k ^ 2 + (1 / 2 - 2 * a) ^ 2 - t
noncomputable def f4 (_a b c k t : ℝ) : ℝ := (2 * b - k) ^ 2 + (1 / 2 - 2 * c) ^ 2 - t
def g0 (a b c k : ℝ) : ℝ :=
  16 * a * b ^ 2 * c - 8 * a * b * c * k - 8 * a * b * c - 8 * a * b * k
    + 16 * a * c * k ^ 2 + 4 * a * c * k - 4 * b ^ 2 * c + 2 * b * c * k + 2 * b * c - c * k

/-- The system as a map `ℝ⁵ → ℝ⁵` (coordinates `0 … 4` = `a b c k t`). -/
noncomputable def sys (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![f1 (x 0) (x 1) (x 2) (x 3) (x 4), f2 (x 0) (x 1) (x 2) (x 3) (x 4),
    f3 (x 0) (x 1) (x 2) (x 3) (x 4), f4 (x 0) (x 1) (x 2) (x 3) (x 4),
    g0 (x 0) (x 1) (x 2) (x 3)]

/-- Center of the isolating box (exact decimals of the frozen claim). -/
def mQ : Fin 5 → ℚ :=
  ![1434279479829035245085390 / 10 ^ 25, 1387697896827959256213709 / 10 ^ 25,
    1842181802793414222985732 / 10 ^ 25, 881077941472857645636994 / 10 ^ 25,
    531933924740393514302257 / 10 ^ 25]

/-- The closed isolating box, half-width `10⁻²⁰` in every coordinate. -/
def Bx : Set (Fin 5 → ℝ) := {x | ∀ i, |x i - (mQ i : ℝ)| ≤ 1 / 10 ^ 20}

end P9
