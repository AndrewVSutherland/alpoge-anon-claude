import P.ArithmeticMiyaokaYau.FinitePlaceHeights.FinitePlaceInf

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module NumberField DynamicalSetting
open scoped Classical

theorem heightLeFinrank_14 (hR : HeightLogHeightCondition_6) (E : Type) [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier]
    (ι : Type) [Finite ι] (a : ι → E) (i : ι) :
    Height.logHeight₁ (a i) ≤ finrank ℚ E * ht fun i => up (a i) := by
  have h1 : ht (fun i => up (a i)) = heightImpl (fun o : Option ι => up (o.elim 1 a)) := by
    unfold ht
    congr 1
    funext o
    cases o <;> simp
  have h2 := hR E (Option ι) (fun o : Option ι => o.elim 1 a)
  rw [h1, ← h2, Height.logHeight₁_eq_logHeight]
  have h3 : (![a i, 1] : Fin 2 → E) = (fun o : Option ι => o.elim 1 a) ∘ ![some i, none] := by
    funext k
    fin_cases k <;> rfl
  rw [h3]
  exact Height.logHeight_comp_le _ _

theorem valueNonneg_328 {κ : Type} [Finite κ] (a' : κ → AlgebraicClosureCarrier) : 0 ≤ ht a' := by
  unfold ht heightImpl
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

theorem intermediateFieldElimLe (hR : HeightLogHeightCondition_6) (ι κ : Type) [Finite ι] [Finite κ] (a : ι → AlgebraicClosureCarrier)
    (a' : κ → AlgebraicClosureCarrier) (h : ∀ j, a' j = 0 ∨ a' j = 1 ∨ ∃ i, a' j = a i) : ht a' ≤ ht a := by
  let E := intermediateFieldInProof_48 fun o : Option ι => o.elim 1 a
  have mem : ∀ o : Option ι, o.elim 1 a ∈ E :=
    fun o => IntermediateField.subset_adjoin ℚ _ ⟨o, rfl⟩
  have mem' : ∀ o : Option κ, o.elim 1 a' ∈ E := by
    intro o
    cases o with
    | none => exact E.one_mem
    | some j =>
      show a' j ∈ E
      rcases h j with h0 | h1 | ⟨i, hi⟩
      · rw [h0]; exact E.zero_mem
      · rw [h1]; exact E.one_mem
      · rw [hi]; exact mem (some i)
  let b : Option ι → E := fun o => ⟨o.elim 1 a, mem o⟩
  let b' : Option κ → E := fun o => ⟨o.elim 1 a', mem' o⟩
  have hb : (finrank ℚ E : ℝ) * ht a = Height.logHeight b := by
    rw [hR E (Option ι) b]; rfl
  have hb' : (finrank ℚ E : ℝ) * ht a' = Height.logHeight b' := by
    rw [hR E (Option κ) b']; rfl
  have hex : ∀ o, b' o ≠ 0 → ∃ o', b o' = b' o := by
    intro o ho
    cases o with
    | none => exact ⟨none, rfl⟩
    | some j =>
      rcases h j with h0 | h1 | ⟨i, hi⟩
      · exact (ho (Subtype.ext h0)).elim
      · exact ⟨none, Subtype.ext h1.symm⟩
      · exact ⟨some i, Subtype.ext hi.symm⟩
  have hle : Height.logHeight b' ≤ Height.logHeight b := by
    rw [Height.logHeight_eq_logHeight_restrict_support b']
    have e : (fun o : Function.support b' => b' o.val) =
        b ∘ fun o => (hex o.val o.prop).choose := by
      funext o
      exact (hex o.val o.prop).choose_spec.symm
    rw [e]
    exact Height.logHeight_comp_le _ _
  have hpos : (0 : ℝ) < finrank ℚ E := by exact_mod_cast Module.finrank_pos
  exact le_of_mul_le_mul_left (by rw [hb, hb']; exact hle) hpos

theorem valueNonneg_176 : ArithmeticCondition_300 := by
  intro _ hR
  exact ⟨fun ι κ _ _ a a' h => ⟨valueNonneg_328 a', intermediateFieldElimLe hR ι κ a a' h⟩,
    fun E _ _ _ ι _ a i => heightLeFinrank_14 hR E ι a i⟩

end Arithmetic.Parshin.PluricanonicalDegree
