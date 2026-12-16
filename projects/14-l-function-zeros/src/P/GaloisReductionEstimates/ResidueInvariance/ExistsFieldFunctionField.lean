module
public import P.GaloisReductionEstimates.ResidueInvariance.NeZeroAlgebraicNumbersToExtData
public import P.GaloisReductionEstimates.ResidueInvariance.NeZeroLeMatrix
public import P.GaloisReductionEstimates.ResidueInvariance.NeZeroLeExp2
public import P.GaloisReductionEstimates.ResidueInvariance.NeZeroLeExp
public import P.GaloisReductionEstimates.ResidueInvariance.ELeMatrix
public import P.GaloisReductionEstimates.ResidueInvariance.HyyHy
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.ValuationBoundEqOnePoint
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.Swap
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.MvPolynomial

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existsFieldFunctionField : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (carrierInProof_13 carrierInProof_14 : Type) [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] (N : ℕ) [NeZero N]
    (AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : ExtSpecSubgroupEquivToExtData w.toExt)
    (p : valuationSubringInProof L) (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p) (Q : NeZeroAlgebraicNumbersToExtData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S),
    conePairing (S.polynomialIdentity (Q.xs Q.D.c₀)) (S.polynomialIdentity (Q.us Q.D.c₀)) ≤
      conePairing (S.polynomialIdentity (Q.xs Q.D.c₀)) (S.polynomialIdentity Q.u') + K * Q.subringInProof_16 ^ K * (Q.realInProof_3 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  obtain ⟨K₁, hK₁, h₁⟩ := neZeroLeMatrix (L := L)
  obtain ⟨K₂, hK₂, h₂⟩ := neZeroLeExp_2 (L := L)
  obtain ⟨K₃, hK₃, h₃⟩ := neZeroLeExp (L := L)
  refine ⟨K₁ + K₂ + K₃, by linarith, ?_⟩
  intro w sc g c σ₀ i1Impl i2Impl carrierInProof_13 carrierInProof_14 i3Impl i4Impl powBoundInProof_12 powDivisibility N mulLePow_6 AlgebraicNumbersImpl addBound_23 C oneBound_24 powBoundInProof_48 cp p S Q
  have hj := h₁ w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C cp p S Q
  set e : ℝ := (Q.realInProof_3 + sc.T⁻¹) ^ ((1 : ℝ) / 8) with he
  have hT : 0 ≤ sc.T⁻¹ := inv_nonneg.2 (by linarith [sc.tEqLeSelfPowLe])
  have he0 : 0 ≤ e := Real.rpow_nonneg (by linarith [Q.hRealNonneg]) _
  have hZImpl : ∀ k : ℝ, k ≤ K₁ + K₂ + K₃ → Q.subringInProof_16 ^ k ≤ Q.subringInProof_16 ^ (K₁ + K₂ + K₃) := fun k hk =>
    Real.rpow_le_rpow_of_exponent_le Q.hOneLeSubring hk
  have hZ0 : 0 ≤ Q.subringInProof_16 ^ (K₁ + K₂ + K₃) := Real.rpow_nonneg (by linarith [Q.hOneLeSubring]) _
  have hb₁ : K₁ * Q.subringInProof_16 ^ K₁ * e ≤ K₁ * Q.subringInProof_16 ^ (K₁ + K₂ + K₃) * e :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hZImpl _ (by linarith)) (by linarith)) he0
  have hs : conePairing Q.submonoidEndRes_2 Q.submonoidEndHaveIPrime_2 ≤ conePairing (S.polynomialIdentity (Q.xs Q.D.c₀)) (S.polynomialIdentity Q.u') + (K₂ + K₃) * Q.subringInProof_16 ^ (K₁ + K₂ + K₃) * e := by
    rcases Q.matrixInProof_15 with ha | ha
    · have h := h₂ w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C cp p S Q ha
      have hb : K₂ * Q.subringInProof_16 ^ K₂ * e ≤ K₂ * Q.subringInProof_16 ^ (K₁ + K₂ + K₃) * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hZImpl _ (by linarith)) (by linarith)) he0
      have h3 : 0 ≤ K₃ * Q.subringInProof_16 ^ (K₁ + K₂ + K₃) * e := mul_nonneg (mul_nonneg (by linarith) hZ0) he0
      nlinarith
    · have h := h₃ w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C cp p S Q ha
      have hb : K₃ * Q.subringInProof_16 ^ K₃ * e ≤ K₃ * Q.subringInProof_16 ^ (K₁ + K₂ + K₃) * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hZImpl _ (by linarith)) (by linarith)) he0
      have h2 : 0 ≤ K₂ * Q.subringInProof_16 ^ (K₁ + K₂ + K₃) * e := mul_nonneg (mul_nonneg (by linarith) hZ0) he0
      nlinarith
  nlinarith

end ArtinLSeries.ResidueInvariance
