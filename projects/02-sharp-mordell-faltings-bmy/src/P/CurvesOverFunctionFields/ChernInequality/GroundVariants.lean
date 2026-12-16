import P.CurvesOverFunctionFields.ChernInequality.GenusConditionCondition
import P.CurvesOverFunctionFields.PluriformReduction.Done

noncomputable section

namespace Arithmetic.FunctionFieldCurves.VariantsImpl

open Module
open scoped NNReal Classical

open VertexZpowNeZeroTheory in
theorem groundVariants : GroundImpl → ValuationSubringOverCondition_2 → GenusConditionEtaleCoordinates_2 → VariantsImpl.GenusConditionCondition_8 := by
  intro G K N L Ω F _ _ _ _ _ _ t ht hg C
  have W := (VertexZpowNeZeroTheory.done G K).1
  have isHomogeneousIdentity := fun γ : Ω ≃ₐ[C.N.1] Ω => (W.redInProof_7 Ω F C.X ⟨C.ρ γ, γ.toRingEquiv, C.heightConjectureIffRoot γ⟩ (C.fix γ)).2
  obtain ⟨r, e, he, li, inv, -⟩ := dualContractionCoordinateCompare G.spanRange_3 L Ω F t ht hg C (C.X.R 1 0) (G.aevalEqAlgebraMap.ratFunc_5 _ _ _)
    fun γ => (isHomogeneousIdentity γ).1 1
  refine ⟨fun b => (submoduleCompletionVertex G K N W.sSupInProof L Ω F t ht hg C b 1 zero_le_one).1, C.N, r, e, he,
    fun γ b b' h a => ((isHomogeneousIdentity γ).2 1 b.1 b'.1 h _).trans (congrArg _ ?_),
    submoduleCompletionMean G K N W.sSupInProof (valCondition_2 G.aevalEqAlgebraMap) (groundCondition_4 G K.gaussSum) L Ω F t ht hg C 1 zero_le_one r e li
      fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩⟩
  simp only [map_sum, Algebra.smul_def, map_mul, C.heightConjectureIffRoot, inv]

end Arithmetic.FunctionFieldCurves.VariantsImpl
