import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

open IntermediateField

private theorem adjoinEqIntermediateField_2 {k F : Type} [Field k] [Field F] [Algebra k F] (x : F) :
    adjoin k {AdjoinSimple.gen k x} = (⊤ : IntermediateField k (adjoin k {x})) :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

private noncomputable def derivationInProof_126 {k F : Type} [Field k] [Field F] [Algebra k F]
    (A : Derivation ℤ F F) (hA : ∀ c : k, A (algebraMap k F c) = 0) : Derivation k F F where
  toFun := A
  map_add' := A.map_add
  map_smul' c f := by
    rw [Algebra.smul_def, A.leibniz, hA, smul_zero, add_zero, smul_eq_mul, RingHom.id_apply,
      Algebra.smul_def]
  map_one_eq_zero' := A.map_one_eq_zero
  leibniz' := A.leibniz

theorem charZeroCharZeroOfInjectiveAlgebra_31 : FrameConditionCondition_8 := by
  intro hNCImpl hAlg hTr k F _ _ _ hC x hx
  obtain ⟨htrImpl, hfin⟩ := hNCImpl k F x hx
  have := hC.charZeroInProof
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : Algebra.IsAlgebraic (adjoin k {x}) F := Algebra.IsAlgebraic.of_finite _ _
  have ringKrullDimInProof : Transcendental k (AdjoinSimple.gen k x) :=
    (transcendental_algebraMap_iff (A := F) (adjoin k {x}).val.injective).mp htrImpl
  obtain ⟨A₀, hAdjoinAdjoinSimple_2, hAdjoinAdjoinSimple⟩ := hTr k (adjoin k {x}) (AdjoinSimple.gen k x) ringKrullDimInProof
    (adjoinEqIntermediateField_2 x) 0 1
  obtain ⟨A, hA, -⟩ := hAlg (adjoin k {x}) F A₀
  have hCoefEqSumNonneg : ∀ c : k, A (algebraMap k F c) = 0 := by
    intro c
    have h := hA (algebraMap k (adjoin k {x}) c)
    rw [hAdjoinAdjoinSimple_2, Derivation.zero_apply, map_zero, map_zero] at h
    rw [← h, ← IsScalarTower.algebraMap_apply]
  refine ⟨derivationInProof_126 A hCoefEqSumNonneg, ?_⟩
  change A x = 1
  have h := hA (AdjoinSimple.gen k x)
  rw [hAdjoinAdjoinSimple, map_one] at h
  exact h

end Arithmetic.FunctionFieldCurves
