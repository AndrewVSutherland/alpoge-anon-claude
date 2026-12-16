import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlConditionCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlCondition.filterInProof.HCompMeanTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition

theorem lamMean : SubmoduleConditionCondition_26 := by
  intro _ _ hT
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := hT S Z _ y e p m h
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  have h1 := hq P hP logHeightInProof_8 E hE
  have hm : (S.ζ P E a).firstMoment = 0 := (S.lamInProof_3 P hP).mean E a hE.1
  have hc : (S.ζ P E a).shiftByNegFirstMoment = S.ζ P E a := by
    simp only [L2Filtration.shiftByNegFirstMoment, hm, neg_zero, L2Filtration.natAbsEqX]
  dsimp only at h1 ⊢
  rwa [hc] at h1

theorem hCompHE : HeightTransferCondition_41 := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hComp, -, -,
      -⟩ := hV
  intro A d n S σ _ _ τ _ _ i Z a y e p m h ha
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  have hEImpl := hComp _ Z E p hE i
  have h1 := hq P hP logHeightInProof_8 (E ∘ i) hEImpl
  dsimp only at h1 ⊢
  rwa [(S.lamInProof_3 P hP).sub E i a hE.1 ha]

theorem dsimpResIdentity : HeightTransferCondition_34 := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m ξ h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  have h1 := hq P hP logHeightInProof_8 E hE
  dsimp only at h1 ⊢
  rw [ArithmeticGaussianGeometry.resIdentity, (S.lamInProof_3 P hP).smul E ξ a hE.1, RadialMetricAction.distIdentity]
  exact mul_le_mul_of_nonneg_left h1 ξ.coe_nonneg

theorem dsimpDist : SubmoduleConditionSubmoduleCondition := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  have h1 := hq P hP logHeightInProof_8 E hE
  have h2 := S.isOpenMemTarget P hP E a hE.1
  dsimp only at h1 ⊢
  calc dist (A.reduceFiltration P y) (S.ζ' P E a)
      ≤ dist (A.reduceFiltration P y) (S.ζ P E a) + dist (S.ζ P E a) (S.ζ' P E a) := dist_triangle _ _ _
    _ ≤ e + S.eXImpl * ∑ x, (a x : ℝ) := by rw [dist_comm (S.ζ P E a)]; linarith

end Arithmetic.E.InlCondition.filterInProof.HCompMeanTheory
