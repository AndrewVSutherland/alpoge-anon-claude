module
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ArtinLSeriesLocalResolutionData
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.IdealInclusionLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MLeNEvalAddMonoidHomTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (a₀ a₁ : MeasurableBddAboveCarrier L), MeasurableBddAboveCarrier.subringInProof_3 E.g F.m a₀ → MeasurableBddAboveCarrier.subringInProof_3 E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) →
      radius (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap a₀ F.q F.X ⊞₂ boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap a₁ F.q₁ (F.elimInProof_4 k))) ≤
        E.Z ^ (κ + 3) := by
  intro κ
  obtain ⟨c₁, h₁⟩ := NeZeroMeasureTheoryTheory.rangeInclusionLeAdd (L := L)
  obtain ⟨c₂, h₂⟩ := NeZeroMeasureTheoryTheory.powBoundInProof_192 (L := L)
  obtain ⟨c₃, h₃⟩ := residueIdentityLeTop (L := L)
  refine ⟨c₁ + c₂ + c₃, fun E hE F hM a₀ a₁ ha₀ ha₁ _ _ => ?_⟩
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hT : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [E.sc.tEqLeSelfPowLe])
  have hi : ∀ (a : MeasurableBddAboveCarrier L) (q : ℕ) [NeZero q] (X : MixedSampleSpace → expIdentity E.w.D q), E.MatrixPosCardBitsData F.m a q → IsUniformLocal X →
      radius (E.ℛ.fractionRingAlgebraMap a q X) ≤ 2 * E.Z ^ 2 := by
    intro a q _ X ha hX
    rw [← ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S]
    have hsq := h₁ E (hE.mono (by omega)) F.m q a X ha hX
    have hg := h₂ E (hE.mono (by omega)) F.m a ha.2.2.2.1 ha.2.2.1
    have h0 := valueNonneg (E.rangeInclusion a q X)
    have hPowEqLeSelfPow : E.Z ^ 3 + 1 ≤ (2 * E.Z ^ 2) ^ 2 := by nlinarith
    nlinarith
  have elimSym_2 := (h₃ E (hE.mono (by omega)) F).1 F.y (by simp) F.q₁ (by simp)
  have hU := elimCoeffIdentity F
  have hx := hi a₀ F.q F.X ⟨F.hOneLeM, F.m_le_n, F.realInProof_10, ha₀, F.adm⟩ hU.1
  have hk : ∀ k, radius (E.ℛ.fractionRingAlgebraMap a₁ F.q₁ (F.elimInProof_4 k)) ≤ 2 * E.Z ^ 2 := fun k =>
    hi a₁ F.q₁ (F.elimInProof_4 k) ⟨F.hOneLeM, F.m_le_n, F.realInProof_10, ha₁, elimSym_2.2.2.2.2⟩
      (RestrictRestrictContinuousOnInvTheory.expIdentityEvalAddMonoidHom E hU.2.1 k)
  rw [ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S]
  have h1 := ZeroFreeHalfPlane.SqrtLeLeftSqrtNonnegTheory.addBound_19 (E.ℛ.fractionRingAlgebraMap a₀ F.q F.X) (boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap a₁ F.q₁ (F.elimInProof_4 k))
  have h2 := (DivMulCancelRightSumProductTheory.spanLeSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap a₁ F.q₁ (F.elimInProof_4 k)).trans
    (Finset.sum_le_card_nsmul _ _ _ fun k _ => hk k)
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h2
  have hPowEqPowAdd : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have hQ : (0 : ℝ) ≤ E.Z ^ 2 := by positivity
  have e1 : (F.M : ℝ) * (2 * E.Z ^ 2) ≤ E.Z ^ κ * (2 * E.Z ^ 2) :=
    mul_le_mul_of_nonneg_right hM (by positivity)
  have e2 : 2 * E.Z ^ 2 ≤ E.Z ^ κ * (2 * E.Z ^ 2) := le_mul_of_one_le_left (by positivity) hPowEqPowAdd
  have e3Impl : E.Z ^ κ * (4 * E.Z ^ 2) ≤ E.Z ^ κ * E.Z ^ 2 * E.Z := by
    have : 0 ≤ E.Z ^ κ * E.Z ^ 2 := by positivity
    nlinarith
  have e4 : E.Z ^ (κ + 3) = E.Z ^ κ * E.Z ^ 2 * E.Z := by ring
  rw [e4]
  linarith

end ArtinLSeries.LocalResolutionData.MLeNEvalAddMonoidHomTheory

end
