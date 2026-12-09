/-!
# Claim C0: the system has exactly one solution in the frozen box

Proofs for the data of `C_rootdata.lean`.
-/

namespace P9

/-- Environment for one point of `ℝ⁵` (variables `0 … 4`). -/
noncomputable def env1 (x : Fin 5 → ℝ) : ℕ → ℝ := fun n => [x 0, x 1, x 2, x 3, x 4].getD n 0

/-- Environment for a pair of points (variables `0 … 4` and `5 … 9`). -/
noncomputable def env2 (x y : Fin 5 → ℝ) : ℕ → ℝ :=
  fun n => [x 0, x 1, x 2, x 3, x 4, y 0, y 1, y 2, y 3, y 4].getD n 0

/-- The box as a rational interval list (one copy per point). -/
def BB1 : List (ℚ × ℚ) := (List.finRange 5).map fun i => (mQ i - 1 / 10 ^ 20, mQ i + 1 / 10 ^ 20)
def BB2 : List (ℚ × ℚ) := BB1 ++ BB1
/-- The degenerate box at the center. -/
def BM : List (ℚ × ℚ) := (List.finRange 5).map fun i => (mQ i, mQ i)

lemma mem_Bx_iff (x : Fin 5 → ℝ) :
    x ∈ Bx ↔ ∀ i, (mQ i : ℝ) - 1 / 10 ^ 20 ≤ x i ∧ x i ≤ (mQ i : ℝ) + 1 / 10 ^ 20 := by
  show (∀ i, |x i - (mQ i : ℝ)| ≤ 1 / 10 ^ 20) ↔ _
  simp only [abs_le]
  constructor
  · intro h i; constructor <;> linarith [(h i).1, (h i).2]
  · intro h i; constructor <;> linarith [(h i).1, (h i).2]

lemma inB1 (x : Fin 5 → ℝ) (hx : x ∈ Bx) : InB BB1 (env1 x) := by
  rw [mem_Bx_iff] at hx
  intro n
  match n with
  | 0 => simpa [BB1, env1, List.finRange_succ] using hx 0
  | 1 => simpa [BB1, env1, List.finRange_succ] using hx 1
  | 2 => simpa [BB1, env1, List.finRange_succ] using hx 2
  | 3 => simpa [BB1, env1, List.finRange_succ] using hx 3
  | 4 => simpa [BB1, env1, List.finRange_succ] using hx 4
  | n + 5 => simp [BB1, env1, List.finRange_succ]

lemma inB2 (x y : Fin 5 → ℝ) (hx : x ∈ Bx) (hy : y ∈ Bx) : InB BB2 (env2 x y) := by
  rw [mem_Bx_iff] at hx hy
  intro n
  match n with
  | 0 => simpa [BB2, BB1, env2, List.finRange_succ] using hx 0
  | 1 => simpa [BB2, BB1, env2, List.finRange_succ] using hx 1
  | 2 => simpa [BB2, BB1, env2, List.finRange_succ] using hx 2
  | 3 => simpa [BB2, BB1, env2, List.finRange_succ] using hx 3
  | 4 => simpa [BB2, BB1, env2, List.finRange_succ] using hx 4
  | 5 => simpa [BB2, BB1, env2, List.finRange_succ] using hy 0
  | 6 => simpa [BB2, BB1, env2, List.finRange_succ] using hy 1
  | 7 => simpa [BB2, BB1, env2, List.finRange_succ] using hy 2
  | 8 => simpa [BB2, BB1, env2, List.finRange_succ] using hy 3
  | 9 => simpa [BB2, BB1, env2, List.finRange_succ] using hy 4
  | n + 10 => simp [BB2, BB1, env2, List.finRange_succ]

lemma inBM : InB BM (env1 (fun i => (mQ i : ℝ))) := by
  intro n
  match n with
  | 0 => simp [BM, env1, List.finRange_succ]
  | 1 => simp [BM, env1, List.finRange_succ]
  | 2 => simp [BM, env1, List.finRange_succ]
  | 3 => simp [BM, env1, List.finRange_succ]
  | 4 => simp [BM, env1, List.finRange_succ]
  | n + 5 => simp [BM, env1, List.finRange_succ]

/-- The exact slope identity `sys x - sys y = Spe(x,y) (x - y)`. -/
lemma slope (x y : Fin 5 → ℝ) (j : Fin 5) :
    sys x j - sys y j = ∑ l, (Spe j l).ev (env2 x y) * (x l - y l) := by
  fin_cases j <;>
    simp [sys, f1, f2, f3, f4, g0, Spe, PE.ev, env2, Fin.sum_univ_five] <;> ring

/-- The Newton-type map. -/
noncomputable def Phi (x : Fin 5 → ℝ) : Fin 5 → ℝ := fun i => x i - ∑ j, (Bq i j : ℝ) * sys x j

/-- Entries of `I - Bq Spe`. -/
def Mpe (i l : Fin 5) : PE :=
  .sub (.cst (if i = l then 1 else 0))
    (.add (.add (.add (.add (.mul (.cst (Bq i 0)) (Spe 0 l)) (.mul (.cst (Bq i 1)) (Spe 1 l)))
      (.mul (.cst (Bq i 2)) (Spe 2 l))) (.mul (.cst (Bq i 3)) (Spe 3 l))) (.mul (.cst (Bq i 4)) (Spe 4 l)))

lemma Mpe_ev (i l : Fin 5) (e : ℕ → ℝ) :
    (Mpe i l).ev e = (if i = l then 1 else 0) - ∑ j, (Bq i j : ℝ) * (Spe j l).ev e := by
  simp only [Mpe, PE.ev, Fin.sum_univ_five]
  split_ifs <;> simp

lemma Phi_diff (x y : Fin 5 → ℝ) (i : Fin 5) :
    Phi x i - Phi y i = ∑ l, (Mpe i l).ev (env2 x y) * (x l - y l) := by
  have h1 : Phi x i - Phi y i = (x i - y i) - ∑ j, (Bq i j : ℝ) * (sys x j - sys y j) := by
    simp only [Phi, mul_sub, Finset.sum_sub_distrib]; ring
  rw [h1]
  simp only [slope, Mpe_ev, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl; intro l _; rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _; ring

/-- Row bound data. -/
def cB (i l : Fin 5) : ℚ := max |((Mpe i l).iv BB2).1| |((Mpe i l).iv BB2).2|

lemma cB_rows : ∀ i : Fin 5, cB i 0 + cB i 1 + cB i 2 + cB i 3 + cB i 4 ≤ qQ := by
  decide +kernel

lemma Mpe_ok : ∀ i l : Fin 5, (Mpe i l).ok BB2 = true := by decide +kernel

lemma abs_Mpe_le (x y : Fin 5 → ℝ) (hx : x ∈ Bx) (hy : y ∈ Bx) (i l : Fin 5) :
    |(Mpe i l).ev (env2 x y)| ≤ (cB i l : ℝ) := by
  have h := PE.iv_sound BB2 (env2 x y) (inB2 x y hx hy) (Mpe i l) (Mpe_ok i l)
  have e1 : |(((Mpe i l).iv BB2).1 : ℝ)| ≤ (cB i l : ℝ) := by
    have : |((Mpe i l).iv BB2).1| ≤ cB i l := le_max_left _ _
    exact_mod_cast this
  have e2 : |(((Mpe i l).iv BB2).2 : ℝ)| ≤ (cB i l : ℝ) := by
    have : |((Mpe i l).iv BB2).2| ≤ cB i l := le_max_right _ _
    exact_mod_cast this
  rw [abs_le] at e1 e2 ⊢
  constructor <;> linarith [h.1, h.2, e1.1, e1.2, e2.1, e2.2]

lemma abs_sub_le_dist (x y : Fin 5 → ℝ) (l : Fin 5) : |x l - y l| ≤ dist x y := by
  have := dist_le_pi_dist x y l
  rwa [Real.dist_eq] at this

lemma Phi_lip (x y : Fin 5 → ℝ) (hx : x ∈ Bx) (hy : y ∈ Bx) (i : Fin 5) :
    |Phi x i - Phi y i| ≤ (qQ : ℝ) * dist x y := by
  rw [Phi_diff]
  have hd : 0 ≤ dist x y := dist_nonneg
  have key : ∀ l, |(Mpe i l).ev (env2 x y) * (x l - y l)| ≤ (cB i l : ℝ) * dist x y := by
    intro l
    rw [abs_mul]
    exact mul_le_mul (abs_Mpe_le x y hx hy i l) (abs_sub_le_dist x y l) (abs_nonneg _)
      ((abs_nonneg _).trans (abs_Mpe_le x y hx hy i l))
  have hrow : ((cB i 0 + cB i 1 + cB i 2 + cB i 3 + cB i 4 : ℚ) : ℝ) ≤ (qQ : ℝ) := by
    exact_mod_cast cB_rows i
  push_cast at hrow
  calc |∑ l, (Mpe i l).ev (env2 x y) * (x l - y l)|
      ≤ ∑ l, |(Mpe i l).ev (env2 x y) * (x l - y l)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, (cB i l : ℝ) * dist x y := Finset.sum_le_sum fun l _ => key l
    _ = ((cB i 0 : ℝ) + cB i 1 + cB i 2 + cB i 3 + cB i 4) * dist x y := by
        rw [Fin.sum_univ_five]; ring
    _ ≤ (qQ : ℝ) * dist x y := mul_le_mul_of_nonneg_right hrow hd

/-- `Bq sys(m)` as polynomial expressions. -/
def Epe (i : Fin 5) : PE :=
  .add (.add (.add (.add (.mul (.cst (Bq i 0)) (sysPE 0)) (.mul (.cst (Bq i 1)) (sysPE 1)))
    (.mul (.cst (Bq i 2)) (sysPE 2))) (.mul (.cst (Bq i 3)) (sysPE 3))) (.mul (.cst (Bq i 4)) (sysPE 4))

lemma sysPE_ev (x : Fin 5 → ℝ) (j : Fin 5) : (sysPE j).ev (env1 x) = sys x j := by
  fin_cases j <;> simp [sys, f1, f2, f3, f4, g0, sysPE, PE.ev, env1] <;> ring

lemma Epe_ev (x : Fin 5 → ℝ) (i : Fin 5) : (Epe i).ev (env1 x) = ∑ j, (Bq i j : ℝ) * sys x j := by
  simp only [Epe, PE.ev, sysPE_ev, Fin.sum_univ_five]

lemma Epe_small : ∀ i : Fin 5, max |((Epe i).iv BM).1| |((Epe i).iv BM).2| ≤ eQ := by
  decide +kernel

lemma Epe_ok : ∀ i : Fin 5, (Epe i).ok BM = true := by decide +kernel

lemma center_res (i : Fin 5) : |Phi (fun j => (mQ j : ℝ)) i - (mQ i : ℝ)| ≤ (eQ : ℝ) := by
  have h := PE.iv_sound BM _ inBM (Epe i) (Epe_ok i)
  rw [Epe_ev] at h
  have hb : max |((Epe i).iv BM).1| |((Epe i).iv BM).2| ≤ eQ := Epe_small i
  have e1 : |((Epe i).iv BM).1| ≤ eQ := (le_max_left _ _).trans hb
  have e2 : |((Epe i).iv BM).2| ≤ eQ := (le_max_right _ _).trans hb
  have e1' : |(((Epe i).iv BM).1 : ℝ)| ≤ (eQ : ℝ) := by exact_mod_cast e1
  have e2' : |(((Epe i).iv BM).2 : ℝ)| ≤ (eQ : ℝ) := by exact_mod_cast e2
  simp only [Phi]
  rw [show (mQ i : ℝ) - ∑ j, (Bq i j : ℝ) * sys (fun j => (mQ j : ℝ)) j - (mQ i : ℝ)
      = -(∑ j, (Bq i j : ℝ) * sys (fun j => (mQ j : ℝ)) j) by ring, abs_neg]
  rw [abs_le] at e1' e2' ⊢
  constructor <;> linarith [h.1, h.2, e1'.1, e1'.2, e2'.1, e2'.2]

lemma center_mem : (fun j => (mQ j : ℝ)) ∈ Bx := by
  intro i; simp

lemma dist_center_le (x : Fin 5 → ℝ) (hx : x ∈ Bx) : dist x (fun j => (mQ j : ℝ)) ≤ 1 / 10 ^ 20 := by
  rw [dist_pi_le_iff (by positivity)]
  intro i; rw [Real.dist_eq]; exact hx i

lemma Phi_mem (x : Fin 5 → ℝ) (hx : x ∈ Bx) : Phi x ∈ Bx := by
  intro i
  have h1 := Phi_lip x _ hx center_mem i
  have h2 := center_res i
  have h3 := dist_center_le x hx
  have hq : (0 : ℝ) ≤ (qQ : ℝ) := by simp [qQ]
  have h4 : (qQ : ℝ) * dist x (fun j => (mQ j : ℝ)) ≤ (qQ : ℝ) * (1 / 10 ^ 20) :=
    mul_le_mul_of_nonneg_left h3 hq
  have h5 : (qQ : ℝ) * (1 / 10 ^ 20) + (eQ : ℝ) ≤ 1 / 10 ^ 20 := by
    simp only [qQ, eQ]; norm_num
  calc |Phi x i - (mQ i : ℝ)|
      = |(Phi x i - Phi (fun j => (mQ j : ℝ)) i) + (Phi (fun j => (mQ j : ℝ)) i - (mQ i : ℝ))| := by
        ring_nf
    _ ≤ |Phi x i - Phi (fun j => (mQ j : ℝ)) i| + |Phi (fun j => (mQ j : ℝ)) i - (mQ i : ℝ)| :=
        abs_add_le _ _
    _ ≤ 1 / 10 ^ 20 := by linarith

lemma Bx_closed : IsClosed Bx := by
  have : Bx = ⋂ i : Fin 5, {x : Fin 5 → ℝ | |x i - (mQ i : ℝ)| ≤ 1 / 10 ^ 20} := by
    ext x; simp [Bx]
  rw [this]
  exact isClosed_iInter fun i =>
    isClosed_le ((continuous_apply i).sub continuous_const).abs continuous_const

instance : IsClosed Bx := Bx_closed

instance : Nonempty Bx := ⟨⟨_, center_mem⟩⟩

/-- `Phi` restricted to the box. -/
noncomputable def PhiB (x : Bx) : Bx := ⟨Phi x.1, Phi_mem x.1 x.2⟩

lemma qQ_lt : (qQ : ℝ) < 1 := by simp only [qQ]; norm_num

noncomputable def Kq : NNReal := ⟨(qQ : ℝ), by simp [qQ]⟩

lemma PhiB_contr : ContractingWith Kq PhiB := by
  have hK : ((Kq : NNReal) : ℝ) < 1 := by simp only [Kq]; exact qQ_lt
  refine ⟨by exact_mod_cast hK, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq]
  show dist (Phi x.1) (Phi y.1) ≤ (qQ : ℝ) * dist x.1 y.1
  rw [dist_pi_le_iff (by have := dist_nonneg (x := x.1) (y := y.1); simp only [qQ]; positivity)]
  intro i; rw [Real.dist_eq]; exact Phi_lip x.1 y.1 x.2 y.2 i

-- `Bq_inj` is generated in `C_rootdata.lean`.

/-- **Claim C0.** The system `f1 = f2 = f3 = f4 = g = 0` has exactly one solution in the box. -/
theorem C0 : ∃! x : Fin 5 → ℝ, x ∈ Bx ∧ sys x = 0 := by
  set x0 := ContractingWith.fixedPoint PhiB PhiB_contr
  have hfix : PhiB x0 = x0 := ContractingWith.fixedPoint_isFixedPt PhiB_contr
  have hPhi : Phi x0.1 = x0.1 := congrArg Subtype.val hfix
  refine ⟨x0.1, ⟨x0.2, ?_⟩, ?_⟩
  · apply Bq_inj
    intro i
    have := congrFun hPhi i
    simp only [Phi] at this
    linarith
  · rintro y ⟨hy, hsy⟩
    have hPy : Phi y = y := by
      funext i; simp [Phi, hsy]
    have hd : dist y x0.1 ≤ (qQ : ℝ) * dist y x0.1 := by
      rw [dist_pi_le_iff (by have := dist_nonneg (x := y) (y := x0.1); simp only [qQ]; positivity)]
      intro i
      rw [Real.dist_eq]
      have := Phi_lip y x0.1 hy x0.2 i
      rwa [hPy, hPhi] at this
    have hq := qQ_lt
    have h0 : dist y x0.1 = 0 := by
      have := dist_nonneg (x := y) (y := x0.1)
      nlinarith
    exact dist_eq_zero.mp h0

/-- The candidate root, its squared radius `t*` and the radius `R9 = √t*`. -/
noncomputable def xs : Fin 5 → ℝ := Classical.choose C0.exists
noncomputable def tStar : ℝ := xs 4
noncomputable def R9 : ℝ := Real.sqrt tStar

lemma xs_spec : xs ∈ Bx ∧ sys xs = 0 := Classical.choose_spec C0.exists

end P9
