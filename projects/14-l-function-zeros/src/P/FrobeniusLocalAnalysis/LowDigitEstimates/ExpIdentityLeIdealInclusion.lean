module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExpIdentityLeMatrix
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.MatrixBound
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.IdealInclusionLeMatrix

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.NEqAdmTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.ResidueInvariance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem expIdentityLeIdealInclusion (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r : ℕ) (F : ℕ → LocalResolutionData.MvPolynomialSubringCondition L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.SubmoduleLenCondition m r F → ∀ hAlgebraicClosureIdentity : ℕ, cF ≤ hAlgebraicClosureIdentity → ∀ (K : LocalResolutionDataLabAlgebraMapData E m r F hAlgebraicClosureIdentity) (j : Fin 2)
      (A : MixedSampleSpace → expIdentity E.w.D E.top), IsUniformLocal A →
      eventProbability (fun ω => E.w.submoduleInProof_5 1 A ω ≠
        E.w.submoduleInProof_5 1 (moveVar (K.g j) fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M 0) (K.G.factorialBound 0 ω)) ω) ≤ E.sc.τ / 4 →
      rangeIoi_5 m (E.idealInclusion (F r)) (E.idealInclusion (F r)) - (E.Z ^ k)⁻¹ ≤
        conePairing (E.S.polynomialIdentity (spanRange_14 E.ℛ K.G K.C.coneAckMembershipNe)) (E.rangeInclusion (E.idealInclusion (F r)) E.top A) := by
  intro k
  obtain ⟨c₁, f₁, h₁⟩ := AevalIffSymPosSingleDotProductData.expIdentityLeMatrix hH k
  obtain ⟨c₂, f₂, h₂⟩ := AevalIffSymPosSingleDotProductData.matrixBound_178 hH k
  obtain ⟨c₃, f₃, h₃⟩ := AevalIffSymPosSingleDotProductData.idealInclusionLeMatrix hH k
  refine ⟨max c₁ (max c₂ c₃), max f₁ (max f₂ f₃), ?_⟩
  intro E hE m r F hm realInProof_34 hmn hr realInProof_42 hF hAlgebraicClosureIdentity hcF K j A hA hpr
  have e₁ := h₁ E (hE.mono (le_max_left _ _)) m r F hm realInProof_34 hmn hr realInProof_42 hF hAlgebraicClosureIdentity
    (le_trans (le_max_left _ _) hcF) K j A hA hpr
  have e₂ := h₂ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r F hm realInProof_34 hmn hr realInProof_42 hF hAlgebraicClosureIdentity
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hcF) K j
  have e₃ := h₃ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m r F hm realInProof_34 hmn hr realInProof_42 hF hAlgebraicClosureIdentity
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hcF) K j
  linarith

end ArtinLSeries.NEqAdmTheory

end
