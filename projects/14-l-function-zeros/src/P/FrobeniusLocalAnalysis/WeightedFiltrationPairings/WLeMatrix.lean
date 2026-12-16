module
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.NoneSome
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.IsOpenMemTarget
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SupportIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.Norm

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem MLeNEvalAddMonoidHomTheory.logLeMax (E : LocalResolutionData L) (k κ' : ℕ) :
    (E.Z ^ (k + 1))⁻¹ + E.Z ^ κ' * (E.Z ^ (k + κ' + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have h1 : E.Z ^ κ' * (E.Z ^ (k + κ' + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ' + 1 = κ' + (k + 1) by omega, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_pos hZ0 κ').ne', one_mul]
  have h2 : (E.Z ^ (k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by rw [pow_succ, mul_inv]
  have h3 : E.Z⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hZImpl
  have he : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos hZ0 k)
  rw [h1, h2]
  nlinarith

theorem wLeMatrix_3 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (a₀ a₁ : MeasurableBddAboveCarrier L) (w : Fin F.M → ℝ≥0), MeasurableBddAboveCarrier.subringInProof_3 E.g F.m a₀ → MeasurableBddAboveCarrier.subringInProof_3 E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) → w ≤ 1 →
      conePairing (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap a₀ F.q F.X ⊞₂ boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap a₁ F.q₁ (F.elimInProof_4 k)))
        (E.S.polynomialIdentity (F.CastCharZeroIntegerData w)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨gam_2, hT⟩ := MLeNEvalAddMonoidHomTheory.top (L := L)
  obtain ⟨cN, hN⟩ := MLeNEvalAddMonoidHomTheory.norm (L := L) κ
  obtain ⟨isAdicCompleteSpan, hO⟩ := MLeNEvalAddMonoidHomTheory.supportIdentity hH κ (k + 1)
  obtain ⟨continuousGtFderiv, hD⟩ := MLeNEvalAddMonoidHomTheory.isOpenMemTarget hH κ (k + (κ + 3) + 1)
  refine ⟨gam_2 + cN + isAdicCompleteSpan + continuousGtFderiv, fun E hE F hM a₀ a₁ w ha₀ ha₁ hs₀ hs₁ hw => ?_⟩
  have epInProof_3 : ∀ c', c' ≤ gam_2 + cN + isAdicCompleteSpan + continuousGtFderiv → E.SubringLamCondition c' := fun _ h => hE.mono h
  obtain ⟨W, hIsUnitEqBy, hInc, hGam_7⟩ := hT E (epInProof_3 gam_2 (by omega)) F
  have h1 := hO E (epInProof_3 isAdicCompleteSpan (by omega)) F hM W hIsUnitEqBy hInc a₀ a₁ w ha₀ ha₁ hs₀ hs₁ hw
  have h2 := hD E (epInProof_3 continuousGtFderiv (by omega)) F hM W hIsUnitEqBy hGam_7 w hw
  have h3 := hN E (epInProof_3 cN (by omega)) F hM a₀ a₁ ha₀ ha₁ hs₀ hs₁
  have h4 := (abs_le.1 (RadialMetricAction.matrixLeDist_2
    (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap a₀ F.q F.X ⊞₂ boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap a₁ F.q₁ (F.elimInProof_4 k)))
    (E.S.polynomialIdentity (F.CastCharZeroIntegerData w))
    (E.S.polynomialIdentity (E.spanUniv (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)))).2
  have h5 := mul_le_mul h3 h2 dist_nonneg (pow_nonneg (le_trans (by norm_num) E.hZBound) _)
  have h6Impl := MLeNEvalAddMonoidHomTheory.logLeMax E k (κ + 3)
  linarith

end ArtinLSeries.LocalResolutionData

end
