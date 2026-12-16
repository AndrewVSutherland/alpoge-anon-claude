import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

namespace RestrictScalarsApplyHuniqTheory

private def intermediateFieldInProof_31 {k F : Type} [Field k] [Field F] [Algebra k F] (E : Derivation k F F) :
    IntermediateField k F where
  carrier := {y | E y = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Derivation.leibniz, ha, hb]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [ha, hb]
  algebraMap_mem' c := by
    simp only [Set.mem_ofPred_eq]
    exact E.map_algebraMap c
  inv_mem' y hy := by
    simp only [Set.mem_ofPred_eq] at hy ⊢
    simp [Derivation.leibniz_inv, hy]

end RestrictScalarsApplyHuniqTheory

open RestrictScalarsApplyHuniqTheory in
theorem algebraMapDerivation_3 : DerivationConditionCondition_8 := by
  intro hNCImpl sumElimInProof_5 k F _ _ _ hC D D' x hx
  have := hC.charZeroInProof
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    intro c h
    rw [h, Derivation.map_algebraMap] at hx
    exact zero_ne_one hx
  obtain ⟨-, hfin⟩ := hNCImpl k F x hnc
  set E : Derivation k F F := D' - D' x • D
  have hEx : E x = 0 := by simp [E, hx]
  have hK : IntermediateField.adjoin k {x} ≤ intermediateFieldInProof_31 E :=
    IntermediateField.adjoin_simple_le_iff.mpr hEx
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : CharZero (IntermediateField.adjoin k {x}) :=
    charZero_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {x})).injective
  have : Algebra.IsAlgebraic (IntermediateField.adjoin k {x}) F :=
    Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨A, -, huniq⟩ := sumElimInProof_5 (IntermediateField.adjoin k {x}) F 0
  have h1 : E.restrictScalars ℤ = A := huniq _ fun c => by
    have hc : E (c : F) = 0 := hK c.2
    simpa using hc
  have h0 : (0 : Derivation ℤ F F) = A := huniq _ fun c => by simp
  ext y
  have := congrArg (fun B : Derivation ℤ F F => B y) (h1.trans h0.symm)
  simp only [Derivation.restrictScalars_apply, Derivation.zero_apply] at this
  have h2 : E y = D' y - D' x * D y := by simp [E]
  rw [h2, sub_eq_zero] at this
  simpa using this

end Arithmetic.FunctionFieldCurves
