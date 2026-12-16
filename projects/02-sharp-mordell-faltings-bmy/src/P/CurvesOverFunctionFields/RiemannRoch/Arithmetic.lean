import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

section

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k E]

private theorem existsPlace_7 (hS : FiniteDimensionalPlaceCondition_2) (P : PlaceImpl k F) :
    ∃ Q : PlaceImpl k E, Q.finitePlaceEqFinrank F = P ∧ 0 < Q.hasDerivAtEqEta F := by
  obtain ⟨S, hmem, hsum⟩ := hS k F E P
  have hNeInProof : ∑ Q ∈ S, Q.hasDerivAtEqEta F ≠ 0 := by
    rw [hsum]
    exact Module.finrank_pos.ne'
  obtain ⟨Q, hQ, hAevalGtElim⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNeInProof
  exact ⟨Q, (hmem Q).mpr hQ, Nat.pos_of_ne_zero hAevalGtElim⟩

private theorem algebraMapIff_29 (hR : FiniteDimensionalPlaceCondition) (hS : FiniteDimensionalPlaceCondition_2) (hI : PlaceCondition_2) (D : EqnLocallyOpensToBaseData k F)
    (D' : EqnLocallyOpensToBaseData k E) (hD : ∀ Q : PlaceImpl k E, D' Q = (Q.hasDerivAtEqEta F : ℤ) * D (Q.finitePlaceEqFinrank F)) (f : F) :
    algebraMap F E f ∈ pImpl k D' ↔ f ∈ pImpl k D := by
  rw [hI k E, hI k F]
  by_cases hf : f = 0
  · subst hf
    simp [PlaceImpl.oneLeFinrank]
  have hf' : algebraMap F E f ≠ 0 := (map_ne_zero _).mpr hf
  simp only [PlaceImpl.oneLeFinrank, hf, hf', false_or, hD]
  constructor
  · intro h P
    obtain ⟨Q, rfl, hpos⟩ := existsPlace_7 (E := E) hS P
    have h1 := h Q
    rw [hR k F E Q f hf] at h1
    have injectivePos_2 : (0 : ℤ) < Q.hasDerivAtEqEta F := by exact_mod_cast hpos
    nlinarith
  · intro h Q
    rw [hR k F E Q f hf]
    have h1 := h (Q.finitePlaceEqFinrank F)
    have hnn : (0 : ℤ) ≤ Q.hasDerivAtEqEta F := by positivity
    nlinarith

end

theorem arithmeticInProof_198 : PlaceConditionCondition_14 := by
  intro hR hS hI _ _ _ _ _ k F E _ _ _ _ _ _ _ _ _ _ D D' hD f
  exact algebraMapIff_29 hR hS hI D D' hD f

end Arithmetic.FunctionFieldCurves
