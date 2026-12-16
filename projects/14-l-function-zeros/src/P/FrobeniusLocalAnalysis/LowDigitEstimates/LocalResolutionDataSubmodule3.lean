module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExistsSubmodule2
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataSubmodule
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataSubmodule2
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataSubmodule4
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataSubmodule5

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.InvAntiMulInvTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataSubmodule : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : MeasurableBddAboveCarrier L) (b : ι → MeasurableBddAboveCarrier L)
      (X : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
      (H : MixedSampleSpace → expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → MixedSampleSpace → expIdentity E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.MatrixPosCardBitsData m s₀ (E.P ^ e) → E.MatrixPosCardBitsData m s₀ (E.P ^ e * E.Υ ^ 2) → E.MatrixPosCardBitsData m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.MatrixPosCardBitsData m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.MatrixPosCardBitsData m (b z) (E.P ^ e)) →
      E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s₀ → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (b z)) →
      E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 4) →
      IsUniformLocal (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      dist (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity X Y) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ Y ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T))
          (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ X ⊞₂
        E.spanUniv b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k1Impl, c1, h1⟩ := OfPredFalseMeasureRealEmptyTheory.localResolutionDataSubmodule_8 (L := L) κ (k + 1)
  obtain ⟨k2Impl, c2, h2⟩ := OfPredFalseMeasureRealEmptyTheory.localResolutionDataSubmodule_2 (L := L) κ (k + 1)
  obtain ⟨k3, c3Impl, h3⟩ := OfPredFalseMeasureRealEmptyTheory.localResolutionDataSubmodule_6 (L := L) κ (k + 1)
  obtain ⟨k4, ofNatCond, h4⟩ := OfPredFalseMeasureRealEmptyTheory.localResolutionDataSubmodule_4 (L := L) κ (k + 1)
  refine ⟨max (max k1Impl k2Impl) (max k3 k4), max (max c1 c2) (max c3Impl ofNatCond), ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H T hι hr hreImpl hs rEqZero hValueEqZero_26 hf1 hHf1Identity hfb hR0Impl hR1 hRb hS hS' hU
  have hZ0 : 0 < E.Z := by linarith [E.hZBound]
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith [E.hZBound]
  have hInsertNotMem : ∀ {j : ℕ}, j ≤ max (max k1Impl k2Impl) (max k3 k4) → ∀ {a : MeasurableBddAboveCarrier L},
      E.NeZeroSubmoduleCondition m r (E.Z ^ (max (max k1Impl k2Impl) (max k3 k4)))⁻¹ a → E.NeZeroSubmoduleCondition m r (E.Z ^ j)⁻¹ a :=
    fun hj _ ha => LocalResolutionData.NeZeroSubmoduleCondition.mono le_rfl le_rfl
      (inv_anti₀ (pow_pos hZ0 _) (pow_le_pow_right₀ hZ1 hj)) ha
  obtain ⟨H', hU'⟩ := OfPredFalseMeasureRealEmptyTheory.existsSubmodule (Θ := expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  have e1 := h1 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr hreImpl hs rEqZero hValueEqZero_26 hf1 hHf1Identity hfb (hInsertNotMem (by simp) hR0Impl) (hInsertNotMem (by simp) hR1)
    (fun z => hInsertNotMem (by simp) (hRb z)) hS hS' hU'
  have e2 := h2 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr hreImpl hs rEqZero hValueEqZero_26 hf1 hHf1Identity hfb (hInsertNotMem (by simp) hR0Impl) (hInsertNotMem (by simp) hR1)
    (fun z => hInsertNotMem (by simp) (hRb z)) hS hS' hU'
  have e3Impl := h3 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr hreImpl hs rEqZero hValueEqZero_26 hf1 hHf1Identity hfb (hInsertNotMem (by simp) hR0Impl) (hInsertNotMem (by simp) hR1)
    (fun z => hInsertNotMem (by simp) (hRb z)) hS hS' hU'
  have e4 := h4 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr hreImpl hs rEqZero hValueEqZero_26 hf1 hHf1Identity hfb (hInsertNotMem (by simp) hR0Impl) (hInsertNotMem (by simp) hR1)
    (fun z => hInsertNotMem (by simp) (hRb z)) hS hS' hU'
  have hPowEqPowAdd : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h4 : 4 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hZ0]
      linarith [E.hZBound]
    have hk : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg hZ0.le _)
    nlinarith
  have t1 := (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add e1 e2) e3Impl)
  have t2 := (dist_triangle _ _ _).trans (add_le_add t1 e4)
  refine t2.trans ?_
  linarith

end ArtinLSeries.LocalResolutionData.InvAntiMulInvTheory

end
