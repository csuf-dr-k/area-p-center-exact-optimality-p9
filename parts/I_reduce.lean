/-!
# Stage I: reduction of the lower bound (L) to a good root box

Certificate-independent part of the global assembly.  For a covering `Cover Q F r` with `r < R9`:

* **projection**: clamping the centers to `Q` keeps the covering (`proj`, reused from p = 10);
* **anchor labeling**: the nine anchors `(i/2, j/2)` (label `3 i + j`) are pairwise at squared
  distance `≥ 1/4`, and `4 r² < 1/4`, so nine distinct centers cover them; after relabeling,
  center `k` covers anchor `k` (`LCover`);
* **D4 normalization**: the reflections `x ↦ 1 - x`, `y ↦ 1 - y` and the diagonal swap act on
  labeled coverings (anchor 4 = (1/2, 1/2) is fixed), so center 4 can be put in `1/2 ≤ x ≤ y`;
* **root box**: center `k ≠ 4` then lies in the square of half-width `RT = Ln / Ld` around anchor `k`
  (clipped to `Q`) and center 4 in `[1/2, 1/2 + RT]²` (`rootOK`);
* **acceptance**: a box whose facility boxes, read in candidate labels, lie in the near-field box `NB`
  (`accNB`), or whose center-4 box lies strictly below the diagonal (`accSym`), is good for `Goal9`;
  boxes inside boxes already known to be good are good (`accR`);
* `L_of_root`: if a root box passing `rootOK` is good for `Goal9`, then `R9 ≤ r` for every covering
  `Cover Q F r` (unrestricted centers), by the near-field theorem `NF`.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P9

open P9X

/-! ## Bridges between the checker and the claim conventions -/

lemma sqDist_eq (x y : Pt) : P9X.sqDist x y = sqd x y := rfl

lemma inUnit_iff (x : Pt) : P9X.inUnitSquare x ↔ x ∈ Q := Iff.rfl

/-! ## Projection onto the square

Reused from `Research/ExactOptimalityP10/parts/A_defs.lean:116-145` (`clamp01`, `clamp01_mem`,
`clamp01_sq_le`, `proj`, `proj_inSquare`, `sqDist_proj_le`), adapted to `Pt`, `sqd`, `Q`. -/

/-- Clamp a coordinate to `[0,1]`. -/
noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min t 1)

theorem clamp01_mem (t : ℝ) : 0 ≤ clamp01 t ∧ clamp01 t ≤ 1 := by
  unfold clamp01
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)

theorem clamp01_sq_le (x t : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (x - clamp01 t) ^ 2 ≤ (x - t) ^ 2 := by
  unfold clamp01
  rcases le_total t 1 with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total 0 t with h0 | h0
    · rw [max_eq_right h0]
    · rw [max_eq_left h0]; nlinarith
  · rw [min_eq_right h1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]; nlinarith

/-- Coordinatewise projection of a point onto the closed unit square. -/
noncomputable def proj (c : Pt) : Pt := (clamp01 c.1, clamp01 c.2)

theorem proj_mem (c : Pt) : proj c ∈ Q :=
  ⟨(clamp01_mem _).1, (clamp01_mem _).2, (clamp01_mem _).1, (clamp01_mem _).2⟩

theorem sqd_proj_le (x c : Pt) (hx : x ∈ Q) : sqd x (proj c) ≤ sqd x c := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  unfold sqd proj
  exact add_le_add (clamp01_sq_le _ _ h1 h2) (clamp01_sq_le _ _ h3 h4)

/-! ## Anchors

Pattern of `Research/AttainmentP8/parts/Assembly.lean.part` (`anchorQ`, `anchor_eq`, `anchorQ_sep`,
`anchorQ_in`, `anchors_separated`, `anchor_in_square`, `same_disk_pair_bound`), for the nine anchors. -/

/-- The anchors as rational points. -/
def anchorQ (k : Fin 9) : ℚ × ℚ := (((ancN k).1 : ℚ) / SC, ((ancN k).2 : ℚ) / SC)

theorem anchor_eq (k : Fin 9) : anchor k = (((anchorQ k).1 : ℝ), ((anchorQ k).2 : ℝ)) := by
  simp [anchor, anchorQ, ptN]

theorem anchorQ_sep : ∀ i j : Fin 9, i ≠ j →
    (1 / 4 : ℚ) ≤ ((anchorQ i).1 - (anchorQ j).1) ^ 2 + ((anchorQ i).2 - (anchorQ j).2) ^ 2 := by
  decide +kernel

theorem anchorQ_in : ∀ k : Fin 9,
    0 ≤ (anchorQ k).1 ∧ (anchorQ k).1 ≤ 1 ∧ 0 ≤ (anchorQ k).2 ∧ (anchorQ k).2 ≤ 1 := by
  decide +kernel

theorem anchor_sep (i j : Fin 9) (hij : i ≠ j) : (1 / 4 : ℝ) ≤ sqd (anchor i) (anchor j) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (anchorQ_sep i j hij)
  push_cast at h
  rw [anchor_eq, anchor_eq]
  unfold sqd
  exact h

theorem anchor_mem (k : Fin 9) : anchor k ∈ Q := by
  obtain ⟨h1, h2, h3, h4⟩ := anchorQ_in k
  rw [anchor_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only
  · exact_mod_cast h1
  · exact_mod_cast h2
  · exact_mod_cast h3
  · exact_mod_cast h4

theorem same_disk (x y z : Pt) (B : ℝ) (hx : sqd x z ≤ B) (hy : sqd y z ≤ B) : sqd x y ≤ 4 * B := by
  unfold sqd at *
  nlinarith [sq_nonneg ((x.1 - z.1) + (y.1 - z.1)), sq_nonneg ((x.2 - z.2) + (y.2 - z.2))]

/-! ## Labeled coverings -/

/-- A labeled covering at radius `r`: centers in `Q`, covering `Q`, center `k` covering anchor `k`. -/
structure LCover (r : ℝ) (G : Fin 9 → Pt) : Prop where
  nonneg : 0 ≤ r
  cov : ∀ x ∈ Q, ∃ i, sqd x (G i) ≤ r ^ 2
  anc : ∀ k, sqd (anchor k) (G k) ≤ r ^ 2
  memQ : ∀ i, G i ∈ Q

/-- **Labeling.**  A covering at radius `r` with `4 r² < 1/4` (unrestricted centers) yields a labeled
covering by the projected centers. -/
theorem label (F : Fin 9 → Pt) (r : ℝ) (hr : 4 * r ^ 2 < 1 / 4) (hc : Cover Q F r) :
    ∃ G : Fin 9 → Pt, LCover r G := by
  classical
  have hc' : ∀ x ∈ Q, ∃ i, sqd x (proj (F i)) ≤ r ^ 2 := fun x hx => by
    obtain ⟨i, hi⟩ := hc.2 x hx
    exact ⟨i, le_trans (sqd_proj_le x (F i) hx) hi⟩
  have hsel : ∀ k : Fin 9, ∃ i, sqd (anchor k) (proj (F i)) ≤ r ^ 2 := fun k => hc' _ (anchor_mem k)
  choose σ hσ using hsel
  have hinj : Function.Injective σ := by
    intro i j hij
    by_contra hne
    have h1 := hσ i
    have h2 := hσ j
    rw [← hij] at h2
    have h3 := same_disk _ _ _ _ h1 h2
    have h4 := anchor_sep i j hne
    linarith
  have hsurj : Function.Surjective σ := Finite.surjective_of_injective hinj
  refine ⟨fun k => proj (F (σ k)), hc.1, ?_, fun k => hσ k, fun i => proj_mem _⟩
  intro x hx
  obtain ⟨i, hi⟩ := hc' x hx
  obtain ⟨k, rfl⟩ := hsurj i
  exact ⟨k, hi⟩

/-! ## Symmetries of the square acting on labeled coverings -/

/-- Generic transfer of a labeled covering along an involutive isometry of the square
(pattern of `pcover_map`, `Research/ExactOptimalityP10/parts/C_reduce.lean:125`). -/
theorem lcover_map (r : ℝ) (G : Fin 9 → Pt) (hG : LCover r G) (T : Pt → Pt) (π : Fin 9 → Fin 9)
    (hT : ∀ p q, sqd (T p) (T q) = sqd p q) (hTT : ∀ p, T (T p) = p) (hTQ : ∀ p ∈ Q, T p ∈ Q)
    (hππ : ∀ i, π (π i) = i) (hA : ∀ k, T (anchor (π k)) = anchor k) :
    LCover r (fun i => T (G (π i))) where
  nonneg := hG.nonneg
  cov := by
    intro x hx
    obtain ⟨i, hi⟩ := hG.cov (T x) (hTQ x hx)
    refine ⟨π i, ?_⟩
    show sqd x (T (G (π (π i)))) ≤ r ^ 2
    rw [hππ i]
    have h := hT x (T (G i))
    rw [hTT] at h
    rw [← h]
    exact hi
  anc := by
    intro k
    show sqd (anchor k) (T (G (π k))) ≤ r ^ 2
    rw [← hA k, hT]
    exact hG.anc _
  memQ := fun i => hTQ _ (hG.memQ _)

/-- Reflection `x ↦ 1 - x`. -/
def reflX (p : Pt) : Pt := (1 - p.1, p.2)
/-- Reflection `y ↦ 1 - y`. -/
def reflY (p : Pt) : Pt := (p.1, 1 - p.2)
/-- Diagonal reflection `(x, y) ↦ (y, x)`. -/
def swapP (p : Pt) : Pt := (p.2, p.1)

/-- Anchor relabelings: `(i, j) ↦ (2 - i, j)`, `(i, j) ↦ (i, 2 - j)`, `(i, j) ↦ (j, i)` on labels `3 i + j`. -/
def sX : Fin 9 → Fin 9 := ![6, 7, 8, 3, 4, 5, 0, 1, 2]
def sY : Fin 9 → Fin 9 := ![2, 1, 0, 5, 4, 3, 8, 7, 6]
def sT : Fin 9 → Fin 9 := ![0, 3, 6, 1, 4, 7, 2, 5, 8]

theorem sX_inv : ∀ i, sX (sX i) = i := by decide
theorem sY_inv : ∀ i, sY (sY i) = i := by decide
theorem sT_inv : ∀ i, sT (sT i) = i := by decide

theorem sX_anchorQ : ∀ k, anchorQ (sX k) = (1 - (anchorQ k).1, (anchorQ k).2) := by decide +kernel
theorem sY_anchorQ : ∀ k, anchorQ (sY k) = ((anchorQ k).1, 1 - (anchorQ k).2) := by decide +kernel
theorem sT_anchorQ : ∀ k, anchorQ (sT k) = ((anchorQ k).2, (anchorQ k).1) := by decide +kernel

theorem lcover_reflX (r : ℝ) (G : Fin 9 → Pt) (hG : LCover r G) :
    LCover r (fun i => reflX (G (sX i))) :=
  lcover_map r G hG reflX sX (fun p q => by unfold sqd reflX; ring) (fun p => by unfold reflX; simp)
    (fun p hp => by
      obtain ⟨h1, h2, h3, h4⟩ := hp
      exact ⟨by unfold reflX; dsimp only; linarith, by unfold reflX; dsimp only; linarith, h3, h4⟩)
    sX_inv
    (fun k => by
      rw [anchor_eq, anchor_eq, sX_anchorQ]
      unfold reflX
      push_cast
      ring_nf)

theorem lcover_reflY (r : ℝ) (G : Fin 9 → Pt) (hG : LCover r G) :
    LCover r (fun i => reflY (G (sY i))) :=
  lcover_map r G hG reflY sY (fun p q => by unfold sqd reflY; ring) (fun p => by unfold reflY; simp)
    (fun p hp => by
      obtain ⟨h1, h2, h3, h4⟩ := hp
      exact ⟨h1, h2, by unfold reflY; dsimp only; linarith, by unfold reflY; dsimp only; linarith⟩)
    sY_inv
    (fun k => by
      rw [anchor_eq, anchor_eq, sY_anchorQ]
      unfold reflY
      push_cast
      ring_nf)

theorem lcover_swap (r : ℝ) (G : Fin 9 → Pt) (hG : LCover r G) :
    LCover r (fun i => swapP (G (sT i))) :=
  lcover_map r G hG swapP sT (fun p q => by unfold sqd swapP; ring) (fun p => by unfold swapP; simp)
    (fun p hp => by
      obtain ⟨h1, h2, h3, h4⟩ := hp
      exact ⟨h3, h4, h1, h2⟩)
    sT_inv
    (fun k => by
      rw [anchor_eq, anchor_eq, sT_anchorQ]
      unfold swapP
      rfl)

/-- **D4 normalization.**  Every labeled covering has an image under a symmetry of the square (with
the induced relabeling) whose center 4 satisfies `1/2 ≤ x ≤ y`. -/
theorem normalize (r : ℝ) (G : Fin 9 → Pt) (hG : LCover r G) :
    ∃ G' : Fin 9 → Pt, LCover r G' ∧ 1 / 2 ≤ (G' 4).1 ∧ (G' 4).1 ≤ (G' 4).2 := by
  obtain ⟨G1, h1, hx1⟩ : ∃ G1 : Fin 9 → Pt, LCover r G1 ∧ 1 / 2 ≤ (G1 4).1 := by
    by_cases h : 1 / 2 ≤ (G 4).1
    · exact ⟨G, hG, h⟩
    · refine ⟨_, lcover_reflX r G hG, ?_⟩
      show 1 / 2 ≤ (reflX (G (sX 4))).1
      have e : sX 4 = 4 := by decide
      rw [e]
      unfold reflX
      dsimp only
      linarith
  obtain ⟨G2, h2, hx2, hy2⟩ : ∃ G2 : Fin 9 → Pt, LCover r G2 ∧ 1 / 2 ≤ (G2 4).1 ∧ 1 / 2 ≤ (G2 4).2 := by
    by_cases h : 1 / 2 ≤ (G1 4).2
    · exact ⟨G1, h1, hx1, h⟩
    · refine ⟨_, lcover_reflY r G1 h1, ?_, ?_⟩
      · show 1 / 2 ≤ (reflY (G1 (sY 4))).1
        have e : sY 4 = 4 := by decide
        rw [e]
        exact hx1
      · show 1 / 2 ≤ (reflY (G1 (sY 4))).2
        have e : sY 4 = 4 := by decide
        rw [e]
        unfold reflY
        dsimp only
        linarith
  by_cases h : (G2 4).1 ≤ (G2 4).2
  · exact ⟨G2, h2, hx2, h⟩
  · have e : sT 4 = 4 := by decide
    refine ⟨_, lcover_swap r G2 h2, ?_, ?_⟩
    · show 1 / 2 ≤ (swapP (G2 (sT 4))).1
      rw [e]
      exact hy2
    · show (swapP (G2 (sT 4))).1 ≤ (swapP (G2 (sT 4))).2
      rw [e]
      unfold swapP
      dsimp only
      linarith

/-! ## Threshold and root box -/

/-- Threshold of the certificates, `L = Ln / Ld = 0.230636927820`, with `L² ≥ t* + 10⁻²⁰`. -/
def Ln : ℕ := 230636927820
def Ld : ℕ := 1000000000000

/-- Half-width of the root squares, `RT = L`. -/
def RT : ℚ := 230636927820 / 1000000000000

theorem tStar_le : tStar ≤ (531933924740393514402257 / 10 ^ 25 : ℝ) := by
  have h := xs_spec.1 4
  have e : ((mQ 4 : ℚ) : ℝ) = 531933924740393514302257 / 10 ^ 25 := by
    simp only [mQ]
    push_cast
    norm_num
  rw [e] at h
  have h2 := (abs_le.mp h).2
  unfold tStar
  norm_num at h2 ⊢
  linarith

theorem tStar_nonneg : 0 ≤ tStar := by
  have h := xs_spec.1 4
  have e : ((mQ 4 : ℚ) : ℝ) = 531933924740393514302257 / 10 ^ 25 := by
    simp only [mQ]
    push_cast
    norm_num
  rw [e] at h
  have h2 := (abs_le.mp h).1
  unfold tStar
  norm_num at h2 ⊢
  linarith

/-- Box `b` contains the part of the square within `RT` (per coordinate) of anchor `k`. -/
def rootOne (k : Fin 9) (b : NRect) : Bool :=
  decide ((b.x0 : ℚ) ≤ (SC : ℚ) * max 0 ((anchorQ k).1 - RT)) &&
  decide ((SC : ℚ) * min 1 ((anchorQ k).1 + RT) ≤ b.x1) &&
  decide ((b.y0 : ℚ) ≤ (SC : ℚ) * max 0 ((anchorQ k).2 - RT)) &&
  decide ((SC : ℚ) * min 1 ((anchorQ k).2 + RT) ≤ b.y1)

/-- Box `b` contains `[1/2, 1/2 + RT]²`. -/
def rootFour (b : NRect) : Bool :=
  Nat.ble b.x0 536870912 && decide ((SC : ℚ) * (1 / 2 + RT) ≤ b.x1) &&
  Nat.ble b.y0 536870912 && decide ((SC : ℚ) * (1 / 2 + RT) ≤ b.y1)

def rootOK (B : Box9) : Bool :=
  (List.finRange 9).all (fun k => decide (k = 4) || rootOne k (B.get k)) && rootFour (B.get 4)

/-- Reused from `Research/AttainmentP8/parts/Assembly.lean.part:140` (`rootOK_anc`), for `k ≠ 4`. -/
theorem rootOK_anc (B : Box9) (h : rootOK B = true) (k : Fin 9) (hk : k ≠ 4) (f : Pt) (hf : f ∈ Q)
    (r : ℝ) (hr0 : 0 ≤ r) (hrL : r ≤ (RT : ℝ)) (hd : sqd (anchor k) f ≤ r ^ 2) :
    zIn (B.get k) f := by
  have h' : rootOne k (B.get k) = true := by
    simp only [rootOK, Bool.and_eq_true, List.all_eq_true] at h
    have := h.1 k (List.mem_finRange k)
    simpa [hk] using this
  simp only [rootOne, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
  rw [anchor_eq k] at hd
  set ax : ℝ := ((anchorQ k).1 : ℝ)
  set ay : ℝ := ((anchorQ k).2 : ℝ)
  set b := B.get k
  have hS := SC_pos
  obtain ⟨f1, f2, f3, f4⟩ := hf
  unfold sqd at hd
  simp only at hd
  have hxx := abs_le_of_sq_le_sq' (show (f.1 - ax) ^ 2 ≤ r ^ 2 by nlinarith [sq_nonneg (ay - f.2)]) hr0
  have hyy := abs_le_of_sq_le_sq' (show (f.2 - ay) ^ 2 ≤ r ^ 2 by nlinarith [sq_nonneg (ax - f.1)]) hr0
  have c1 : ((b.x0 : ℕ) : ℝ) ≤ (SC : ℝ) * max 0 (ax - (RT : ℝ)) := by
    have := (Rat.cast_le (K := ℝ)).mpr h1
    push_cast at this ⊢
    exact this
  have c2 : (SC : ℝ) * min 1 (ax + (RT : ℝ)) ≤ ((b.x1 : ℕ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h2
    push_cast at this ⊢
    exact this
  have c3 : ((b.y0 : ℕ) : ℝ) ≤ (SC : ℝ) * max 0 (ay - (RT : ℝ)) := by
    have := (Rat.cast_le (K := ℝ)).mpr h3
    push_cast at this ⊢
    exact this
  have c4 : (SC : ℝ) * min 1 (ay + (RT : ℝ)) ≤ ((b.y1 : ℕ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h4
    push_cast at this ⊢
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : max 0 (ax - (RT : ℝ)) ≤ f.1 := max_le f1 (by linarith [hxx.1])
    nlinarith
  · have : f.1 ≤ min 1 (ax + (RT : ℝ)) := le_min f2 (by linarith [hxx.2])
    nlinarith
  · have : max 0 (ay - (RT : ℝ)) ≤ f.2 := max_le f3 (by linarith [hyy.1])
    nlinarith
  · have : f.2 ≤ min 1 (ay + (RT : ℝ)) := le_min f4 (by linarith [hyy.2])
    nlinarith

theorem rootOK_four (B : Box9) (h : rootOK B = true) (f : Pt) (hx : 1 / 2 ≤ f.1) (hxy : f.1 ≤ f.2)
    (r : ℝ) (hr0 : 0 ≤ r) (hrL : r ≤ (RT : ℝ)) (hd : sqd (anchor 4) f ≤ r ^ 2) :
    zIn (B.get 4) f := by
  have h' : rootFour (B.get 4) = true := by
    simp only [rootOK, Bool.and_eq_true] at h
    exact h.2
  simp only [rootFour, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
  have ha : anchor 4 = ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
    rw [anchor_eq]
    have e : anchorQ 4 = (1 / 2, 1 / 2) := by decide +kernel
    rw [e]
    push_cast
    rfl
  rw [ha] at hd
  unfold sqd at hd
  simp only at hd
  have hS := SC_pos
  have eS : (SC : ℝ) = 1073741824 := by simp [SC]
  have hxx := abs_le_of_sq_le_sq' (show (1 / 2 - f.1) ^ 2 ≤ r ^ 2 by nlinarith [sq_nonneg (1 / 2 - f.2)]) hr0
  have hyy := abs_le_of_sq_le_sq' (show (1 / 2 - f.2) ^ 2 ≤ r ^ 2 by nlinarith [sq_nonneg (1 / 2 - f.1)]) hr0
  have c1 : ((B.get 4).x0 : ℝ) ≤ 536870912 := by exact_mod_cast h1
  have c3 : ((B.get 4).y0 : ℝ) ≤ 536870912 := by exact_mod_cast h3
  have c2 : (SC : ℝ) * (1 / 2 + (RT : ℝ)) ≤ ((B.get 4).x1 : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h2
    push_cast at this ⊢
    exact this
  have c4 : (SC : ℝ) * (1 / 2 + (RT : ℝ)) ≤ ((B.get 4).y1 : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h4
    push_cast at this ⊢
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eS] at ⊢; nlinarith
  · have : f.1 ≤ 1 / 2 + (RT : ℝ) := by linarith [hxx.1]
    nlinarith
  · rw [eS] at ⊢; nlinarith
  · have : f.2 ≤ 1 / 2 + (RT : ℝ) := by linarith [hyy.1]
    nlinarith

/-! ## The goal of the certificates and the acceptance tests -/

/-- Candidate index `i ↦` anchor label of candidate center `i`. -/
def lab : Fin 9 → Fin 9 := ![5, 7, 8, 4, 2, 6, 3, 1, 0]

theorem lab_surj : ∀ k, ∃ i, lab i = k := by decide

/-- The goal: the configuration, read in candidate labels, lies in the near-field box, or center 4
lies strictly below the diagonal (excluded by the normalization). -/
def Goal9 (F : Fin 9 → RealPoint) : Prop := (fun i => F (lab i)) ∈ NB ∨ (F 4).2 < (F 4).1

/-- The near-field box scaled by `SC` (all bounds are multiples of `2^-30`). -/
def nbN : List (ℕ × ℕ) := [(528482304, 545259520), (970748192, 987525408), (911348630, 928125846), (483551239, 500328455), (911348630, 928125846), (871419224, 888196440), (528482304, 545259520), (582880207, 599657423), (145615978, 162393194), (871419224, 888196440), (867550451, 884327667), (140614319, 157391535), (528482304, 545259520), (195012223, 211789439), (145615978, 162393194), (483551239, 500328455), (189414157, 206191373), (140614319, 157391535)]

theorem nbN_eq : ∀ n : Fin 18,
    (((nbN.getD n (0, 0)).1 : ℕ) : ℚ) = (BBN.getD n (0, 0)).1 * SC ∧
    (((nbN.getD n (0, 0)).2 : ℕ) : ℚ) = (BBN.getD n (0, 0)).2 * SC := by
  decide +kernel

/-- The facility box `b` lies in coordinates `n` (x) and `n + 1` (y) of the near-field box. -/
def inNB (n : ℕ) (b : NRect) : Bool :=
  Nat.ble (nbN.getD n (0, 0)).1 b.x0 && Nat.ble b.x1 (nbN.getD n (0, 0)).2 &&
  Nat.ble (nbN.getD (n + 1) (0, 0)).1 b.y0 && Nat.ble b.y1 (nbN.getD (n + 1) (0, 0)).2

def accNB (B : Box9) : Bool := (List.finRange 9).all fun i => inNB (2 * i) (B.get (lab i))

def accSym (B : Box9) : Bool := Nat.blt (B.get 4).y1 (B.get 4).x0

lemma envG_even (G : Fin 9 → Pt) (i : Fin 9) : envG G (2 * i) = (G i).1 := by
  fin_cases i <;> rfl

lemma envG_odd (G : Fin 9 → Pt) (i : Fin 9) : envG G (2 * i + 1) = (G i).2 := by
  fin_cases i <;> rfl

lemma BBN_length : BBN.length = 18 := by decide +kernel

lemma inB_of (G : Fin 9 → Pt)
    (h : ∀ i : Fin 9, ((BBN.getD (2 * i) (0, 0)).1 : ℝ) ≤ (G i).1 ∧ (G i).1 ≤ (BBN.getD (2 * i) (0, 0)).2 ∧
      ((BBN.getD (2 * i + 1) (0, 0)).1 : ℝ) ≤ (G i).2 ∧ (G i).2 ≤ (BBN.getD (2 * i + 1) (0, 0)).2) :
    G ∈ NB := by
  intro n
  rcases Nat.lt_or_ge n 18 with hn | hn
  · obtain ⟨i, hi⟩ : ∃ i : Fin 9, n = 2 * i ∨ n = 2 * i + 1 := ⟨⟨n / 2, by omega⟩, by simp only; omega⟩
    rcases hi with rfl | rfl
    · rw [envG_even]; exact ⟨(h i).1, (h i).2.1⟩
    · rw [envG_odd]; exact ⟨(h i).2.2.1, (h i).2.2.2⟩
  · have h1 : BBN.getD n (0, 0) = (0, 0) := List.getD_eq_default _ _ (by rw [BBN_length]; exact hn)
    have h2 : envG G n = 0 := by
      unfold envG
      exact List.getD_eq_default _ _ (by simp only [List.length_cons, List.length_nil]; omega)
    rw [h1, h2]
    simp

theorem inNB_sound (n : Fin 18) (hn1 : (n : ℕ) + 1 < 18) (b : NRect) (h : inNB n b = true) (p : Pt)
    (hp : zIn b p) :
    ((BBN.getD n (0, 0)).1 : ℝ) ≤ p.1 ∧ p.1 ≤ (BBN.getD n (0, 0)).2 ∧
      ((BBN.getD (n + 1) (0, 0)).1 : ℝ) ≤ p.2 ∧ p.2 ≤ (BBN.getD (n + 1) (0, 0)).2 := by
  simp only [inNB, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨p1, p2, p3, p4⟩ := hp
  have hS := SC_pos
  obtain ⟨ex0, ex1⟩ := nbN_eq n
  obtain ⟨ey0, ey1⟩ := nbN_eq ⟨n + 1, hn1⟩
  have rx0 : (((nbN.getD n (0, 0)).1 : ℕ) : ℝ) = ((BBN.getD n (0, 0)).1 : ℝ) * SC := by
    exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) ex0
  have rx1 : (((nbN.getD n (0, 0)).2 : ℕ) : ℝ) = ((BBN.getD n (0, 0)).2 : ℝ) * SC := by
    exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) ex1
  have ry0 : (((nbN.getD (n + 1) (0, 0)).1 : ℕ) : ℝ) = ((BBN.getD (n + 1) (0, 0)).1 : ℝ) * SC := by
    exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) ey0
  have ry1 : (((nbN.getD (n + 1) (0, 0)).2 : ℕ) : ℝ) = ((BBN.getD (n + 1) (0, 0)).2 : ℝ) * SC := by
    exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) ey1
  have c1 : (((nbN.getD n (0, 0)).1 : ℕ) : ℝ) ≤ (b.x0 : ℝ) := by exact_mod_cast h1
  have c2 : (b.x1 : ℝ) ≤ (((nbN.getD n (0, 0)).2 : ℕ) : ℝ) := by exact_mod_cast h2
  have c3 : (((nbN.getD (n + 1) (0, 0)).1 : ℕ) : ℝ) ≤ (b.y0 : ℝ) := by exact_mod_cast h3
  have c4 : (b.y1 : ℝ) ≤ (((nbN.getD (n + 1) (0, 0)).2 : ℕ) : ℝ) := by exact_mod_cast h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : ((BBN.getD n (0, 0)).1 : ℝ) * SC ≤ SC * p.1 := by linarith
    nlinarith
  · have : SC * p.1 ≤ ((BBN.getD n (0, 0)).2 : ℝ) * SC := by linarith
    nlinarith
  · have : ((BBN.getD (n + 1) (0, 0)).1 : ℝ) * SC ≤ SC * p.2 := by linarith
    nlinarith
  · have : SC * p.2 ≤ ((BBN.getD (n + 1) (0, 0)).2 : ℝ) * SC := by linarith
    nlinarith

theorem accNB_good (B : Box9) (h : accNB B = true) : Good Ln Ld Goal9 B := by
  intro F hF _ _ _ _
  left
  apply inB_of
  intro i
  have hi : inNB (2 * i) (B.get (lab i)) = true := by
    simp only [accNB, List.all_eq_true] at h
    exact h i (List.mem_finRange i)
  have := inNB_sound ⟨2 * i, by omega⟩ (by simp only; omega) _ hi _ (hF (lab i))
  exact this

theorem accSym_good (B : Box9) (h : accSym B = true) : Good Ln Ld Goal9 B := by
  intro F hF _ _ _ _
  right
  obtain ⟨_, h2, h3, _⟩ := hF 4
  have hlt : ((B.get 4).y1 : ℝ) < (B.get 4).x0 := by exact_mod_cast Nat.blt_eq.mp h
  have hS := SC_pos
  have : SC * (F 4).2 < SC * (F 4).1 := by linarith
  exact lt_of_mul_lt_mul_left this hS.le

/-- Acceptance with region list: 0 near-field box, 1 symmetry exclusion, `j + 2` region `j`. -/
def accR (regs : List Box9) : ℕ → Box9 → Bool
  | 0, B => accNB B
  | 1, B => accSym B
  | j + 2, B => match regs[j]? with
    | some R => boxSub B R
    | none => false

theorem accR_good (regs : List Box9) (hregs : ∀ R ∈ regs, Good Ln Ld Goal9 R) :
    ∀ j B, accR regs j B = true → Good Ln Ld Goal9 B := by
  intro j B h
  match j with
  | 0 => exact accNB_good B h
  | 1 => exact accSym_good B h
  | j + 2 =>
      simp only [accR] at h
      cases hj : regs[j]? with
      | none => simp [hj] at h
      | some R =>
          simp only [hj] at h
          exact good_mono Ln Ld Goal9 B R h (hregs R (List.mem_of_getElem? hj))

/-! ## The lower bound from a good root box -/

theorem LnLd_sq : (531933924740393514402257 / 10 ^ 25 : ℝ) ≤ ((Ln : ℝ) / Ld) ^ 2 := by
  simp only [Ln, Ld]
  norm_num

/-- **Assembly of (L).**  If a root box passing `rootOK` is good for `Goal9`, every covering of `Q`
by nine disks of radius `r` (unrestricted centers) has `R9 ≤ r`. -/
theorem L_of_root (Root : Box9) (hroot : rootOK Root = true) (hgood : Good Ln Ld Goal9 Root)
    (F : Fin 9 → Pt) (r : ℝ) (hc : Cover Q F r) : R9 ≤ r := by
  by_contra hlt
  push Not at hlt
  have hr0 : 0 ≤ r := hc.1
  have ht : r ^ 2 < tStar := (Real.lt_sqrt hr0).mp hlt
  have htl := tStar_le
  have hL := LnLd_sq
  have hLd : (0 : ℝ) < Ld := by simp [Ld]
  have hr2 : r ^ 2 < ((Ln : ℝ) / Ld) ^ 2 := by linarith
  have hrRT : r ≤ (RT : ℝ) := by
    have e : (RT : ℝ) = (Ln : ℝ) / Ld := by simp [RT, Ln, Ld]
    rw [e]
    have hpos : 0 ≤ (Ln : ℝ) / Ld := by positivity
    nlinarith [sq_nonneg (r - (Ln : ℝ) / Ld), sq_nonneg (r + (Ln : ℝ) / Ld)]
  have hrr : (Ld : ℝ) ^ 2 * r ^ 2 ≤ (Ln : ℝ) ^ 2 := by
    have e : ((Ln : ℝ) / Ld) ^ 2 = (Ln : ℝ) ^ 2 / (Ld : ℝ) ^ 2 := by ring
    rw [e, lt_div_iff₀ (by positivity)] at hr2
    linarith
  have h4 : 4 * r ^ 2 < 1 / 4 := by
    have : (531933924740393514402257 / 10 ^ 25 : ℝ) < 1 / 16 := by norm_num
    linarith
  obtain ⟨G0, hG0⟩ := label F r h4 hc
  obtain ⟨G, hG, hx, hxy⟩ := normalize r G0 hG0
  have hz : ∀ i, zIn (Root.get i) (G i) := by
    intro i
    by_cases hi : i = 4
    · subst hi
      exact rootOK_four Root hroot (G 4) hx hxy r hr0 hrRT (hG.anc 4)
    · exact rootOK_anc Root hroot i hi (G i) (hG.memQ i) r hr0 hrRT (hG.anc i)
  rcases hgood G hz r hrr hG.anc (fun x hx => hG.cov x hx) with hNB | hsym
  · have hcov : Cover Q (fun i => G (lab i)) r := by
      refine ⟨hr0, fun x hx => ?_⟩
      obtain ⟨k, hk⟩ := hG.cov x hx
      obtain ⟨i, rfl⟩ := lab_surj k
      exact ⟨i, hk⟩
    have := NF _ hNB r hcov
    have e : rt = tStar := rfl
    linarith
  · linarith

end P9
