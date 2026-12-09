/-!
# The main theorem from the lower bound (L)

Conditional assembly (hand-written, 2026-12-05): from part (U) (`U`), the finite improvement (N1) (`N1`) and the
lower bound (L) as a hypothesis, the exact value `rho 9 Q = R9`, the least-radius statement and finite
non-attainment (N2).  The unconditional versions are obtained in the certificate library by supplying (L).
The `csInf` pattern follows `Research/QinghuaExactOptimality/parts/Core.lean.part:816` (`QH.Cert.ub`).

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P9

/-- The statement (L): every nine-disk covering of `Q` (centers unrestricted) has radius at least `R9`. -/
def LowerBound : Prop := ∀ (F : Fin 9 → Pt) (r : ℝ), Cover Q F r → R9 ≤ r

lemma feas_bdd (S : Set Pt) : BddBelow (Feas 9 S) := by
  refine ⟨0, fun r hr => ?_⟩
  obtain ⟨_, _, hr0, _⟩ := hr
  exact hr0

/-- Upper bound `rho 9 Q ≤ R9` from (U). -/
theorem rho_le : rho 9 Q ≤ R9 := by
  obtain ⟨F, hF, hc⟩ := U
  exact csInf_le (feas_bdd Q) ⟨F, hF, hc⟩

/-- (U) and (L) give `rho 9 Q = R9`. -/
theorem rho_eq_of_L (hL : LowerBound) : rho 9 Q = R9 := by
  refine le_antisymm rho_le ?_
  obtain ⟨F, hF, hc⟩ := U
  exact le_csInf ⟨R9, F, hF, hc⟩ (fun r ⟨G, _, hG⟩ => hL G r hG)

/-- (U) and (L) give: `R9` is the least radius of a nine-disk covering of `Q` (centers unrestricted). -/
theorem isLeast_of_L (hL : LowerBound) : IsLeast {r : ℝ | ∃ F : Fin 9 → Pt, Cover Q F r} R9 := by
  obtain ⟨F, -, hc⟩ := U
  exact ⟨⟨F, hc⟩, fun r ⟨G, hG⟩ => hL G r hG⟩

/-- (N2): with (L), no finite subset of `Q` attains the 9-center radius of `Q`. -/
theorem N2_of_L (hL : LowerBound) (V : Finset Pt) (hV : ∀ v ∈ V, v ∈ Q) :
    rho 9 (V : Set Pt) < rho 9 Q := by
  rw [rho_eq_of_L hL]
  exact N1 V hV

end P9
