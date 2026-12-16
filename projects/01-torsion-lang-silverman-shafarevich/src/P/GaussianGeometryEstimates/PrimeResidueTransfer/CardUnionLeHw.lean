import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlConditionCondition
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlCondition.filterInProof.SubmoduleCondition_34
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition

theorem hyHB_2 (hT : HeightTransferImpl) : SubmoduleCondition_34 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP logHeightInProof_8 E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at logHeightInProof_8
    obtain ⟨⟨hP1, hP2⟩, hdimLe⟩ := logHeightInProof_8
    have t := (hc P hP hdimLe).2.1
    have d1 := hw P hP hP1 E hE
    have d2 := hw' P hP hP2 E hE
    have powBoundCastInjective := ArithmeticProofFramework.RadialMetricAction.distBound (A.reduceFiltration P y) (A.reduceFiltration P y') (w P E) (w' P E)
    have triImpl := dist_triangle (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') (w P E ⊞₂ w' P E)
    linarith

theorem mHy (hT : HeightTransferImpl) : SubmoduleMCondition_2 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' hF hlt
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨F, hFc, hf⟩ := hF
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  have hcard : ((B ∪ B' ∪ F ∪ C).card : ℝ) < S.W.card := by
    have h1 := Finset.card_union_le (B ∪ B' ∪ F) C
    have h2 := Finset.card_union_le (B ∪ B') F
    have h3 := Finset.card_union_le B B'
    have h4 : ((B ∪ B' ∪ F ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + F.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  obtain ⟨P, hP, logHeightInProof_8⟩ : ∃ P ∈ S.W, P ∉ B ∪ B' ∪ F ∪ C := by
    by_contra hNeInProof
    push_neg at hNeInProof
    have hsub : S.W ⊆ B ∪ B' ∪ F ∪ C := fun P hP => hNeInProof P hP
    have h5 : (S.W.card : ℝ) ≤ (B ∪ B' ∪ F ∪ C).card := by exact_mod_cast Finset.card_le_card hsub
    linarith
  simp only [Finset.mem_union, not_or] at logHeightInProof_8
  obtain ⟨⟨⟨hP1, hP2⟩, hdimLe⟩, modularGroup⟩ := logHeightInProof_8
  obtain ⟨E, hE⟩ := hf P hP hdimLe
  refine ⟨P, hP, E, hE.1, ?_⟩
  have d1 := hw P hP hP1 E hE
  have d2 := hw' P hP hP2 E hE
  have t := (hc P hP modularGroup).2.2.1
  have evalBoundInProof : dist (A.reduceFiltration P y) (A.reduceFiltration P y') ≤ dist y y' := by
    simpa using (ArithmeticProofFramework.ArithmeticGaussianGeometry.distBound_3 (A := A) P).dist_le_mul y y'
  have dDvdT : 0 ≤ S.algebraicIndependentEqZero := Real.sqrt_nonneg _
  have submoduleMemSupRightMem := dist_triangle4 (w P E) (A.reduceFiltration P y) (A.reduceFiltration P y') (w' P E)
  have mulEqZero_8 := dist_triangle4 (A.reduceFiltration P y) (w P E) (w' P E) (A.reduceFiltration P y')
  rw [dist_comm (w P E) (A.reduceFiltration P y)] at submoduleMemSupRightMem
  rw [dist_comm (w' P E) (A.reduceFiltration P y')] at mulEqZero_8
  rw [abs_le]
  constructor <;> linarith

theorem arithmeticInlCondition_9 : HeightTransferCondition_47 := fun _ _ hT => hyHB_2 hT

theorem mHy_4 : HeightTransferCondition_48 := fun _ _ hT => mHy hT

end Arithmetic.E.InlCondition.filterInProof.SubmoduleCondition_34
