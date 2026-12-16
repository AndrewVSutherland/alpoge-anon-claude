import P.MilnorWoodMethod.LaurentPlaneModels.CoeffHahnSeries
import P.MilnorWoodMethod.LaurentPlaneModels.SubalgebraToSubmodule
import P.MilnorWoodMethod.LaurentPlaneModels.IntermediateFieldIdentity
import P.MilnorWoodMethod.LaurentPlaneModels.OrderExistsEncardEqCoe

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

theorem hyInProof : ArithmeticCondition_529 := by
  refine fun hL => ⟨fun g C hC => coeffHahnSeries hL hC, fun A γ h => ⟨fun j hj => h.monicEqZero_3 hj, ?_, ?_, ?_⟩⟩
  · rintro rfl
    exact h.intermediateFieldIdentity_11
  · intro A' hle δ hδ
    refine ⟨h.subalgebraToSubmodule hle hδ, fun y _ => ?_⟩
    obtain ⟨y', hy', hp⟩ := (h.subalgebraToSubmodule hle hδ).existsHz y
    exact ⟨y', hy', fun n hn => hp n (by push_cast at hn ⊢; omega)⟩
  · obtain ⟨B, hB⟩ := existsOverSpec A
    obtain ⟨γ', hγ⟩ := hB.existsOrderFiniteOfEncardEqCoe h
    exact ⟨B, γ', hB, hB.le, hγ, hB.isIntegrallyClosedInProof, hB.isIntegrallyClosedIff_2⟩

end Arithmetic.MilnorWood.PointedCurveAlgebra
