module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisReductionEstimates.LocalResidueTowers.AddIdentity
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LocalResolutionDataBound3
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LocalResolutionDataBound2
public import P.GaloisReductionEstimates.LocalResidueTowers.LocalResolutionDataLeUnivErase2
public import P.GaloisReductionEstimates.LocalResidueTowers.LocalResolutionDataLeIco

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem stepBoundInProof_2 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m m' r q : ℕ) [NeZero q] (σ α : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (v : PrimesResLargeErrData L) (X : MixedSampleSpace → expIdentity E.w.D q),
      1 ≤ m → m ≤ m' → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n → i < E.intermediateFieldAlgebraicClosure →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j, r ≤ j → α j = 0) → (∀ j, α j ≤ σ j) →
      (∀ j, α j - α (j + 1) = 0 ∨ (E.g.β / E.sc.T ≤ α j - α (j + 1) ∧ α j - α (j + 1) ≤ E.expInProof_12 i)) →
      E.MatrixPosCardBitsData m (E.coneAckMembershipNe v) q → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe v) → E.NumberFieldCloseLogHeightSetupData m r q →
      (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → IsUniformLocal X →
      E.localResolutionData_2 * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe v) q X) (E.S.isUnitIffEval (E.icoInProof σ r X)) := by
  intro k
  obtain ⟨c0, h0⟩ := addIdentity_461 hH k
  obtain ⟨k2Impl, c2, h2⟩ := localResolutionDataBound_3 hH (k + 3)
  obtain ⟨k3, c3Impl, h3⟩ := localResolutionDataBound hH (k + 3)
  obtain ⟨k4, ofNatCond, h4⟩ := localResolutionDataLeUnivErase_3 hH (k + 3)
  obtain ⟨k5, ofNatCond_2, h5⟩ := localResolutionDataLeIco hH (k + 3)
  refine ⟨max (max k2Impl k3) (max k4 k5), max (max c0 (max c2 c3Impl)) (max ofNatCond ofNatCond_2), ?_⟩
  intro E hE m m' r q _ σ α τ i v X hm hmm hrm realInProof_34 hmn hi hσ hRootDistinct algebraMapInProof_146 hα0 hByIdentity_139 hAddIdentity_19 elimSym_2 flagInProof hCardBound_12 hq hX
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : 0 < E.Z := by linarith
  have hByIdentity_50 : ∀ {m r : ℕ} {a : MeasurableBddAboveCarrier L} {δ δ' : ℝ}, δ ≤ δ' → E.NeZeroSubmoduleCondition m r δ a → E.NeZeroSubmoduleCondition m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' h1 h2 h3 h4 h5
    exact (h q q' X X' h1 h2 h3 h4 h5).trans hδ
  have adjoinEqZero : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  have hk : 4 * (E.g.β * (E.Z ^ (k + 3))⁻¹) ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    have hβ := E.g.hValuePos
    have e : (E.Z ^ (k + 3))⁻¹ = (E.Z ^ (k + 1))⁻¹ * (E.Z ^ 2)⁻¹ := by
      rw [← mul_inv, ← pow_add]
    have h2' : (E.Z ^ 2)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      norm_num
      nlinarith
    have h1Impl : 0 < E.g.β * (E.Z ^ (k + 1))⁻¹ := by positivity
    rw [e]
    calc 4 * (E.g.β * ((E.Z ^ (k + 1))⁻¹ * (E.Z ^ 2)⁻¹))
        = 4 * (E.Z ^ 2)⁻¹ * (E.g.β * (E.Z ^ (k + 1))⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ (k + 1))⁻¹) := by gcongr; linarith
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := one_mul _
  refine h0 E (hE.mono (le_max_of_le_left (le_max_left _ _))) _ ?_ m m' r q σ α τ i v X hm hmm hrm realInProof_34 hmn
    hi hσ hRootDistinct algebraMapInProof_146 hα0 hByIdentity_139 hAddIdentity_19 elimSym_2 flagInProof hCardBound_12 hq hX
  intro F hF
  have e2 := h2 E (hE.mono (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))) F
    (hByIdentity_50 (adjoinEqZero (le_max_of_le_left (le_max_left _ _))) hF)
  have e3Impl := h3 E (hE.mono (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))) F
    (hByIdentity_50 (adjoinEqZero (le_max_of_le_left (le_max_right _ _))) hF)
  have e4 := h4 E (hE.mono (le_max_of_le_right (le_max_left _ _))) F
    (hByIdentity_50 (adjoinEqZero (le_max_of_le_right (le_max_left _ _))) hF)
  have e5 := h5 E (hE.mono (le_max_of_le_right (le_max_right _ _))) F
    (hByIdentity_50 (adjoinEqZero (le_max_of_le_right (le_max_right _ _))) hF)
  linarith

end ArtinLSeries.LocalResolutionData

end
