module
public import P.GaloisReductionEstimates.FiltrationReduction.ErrToF
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLabSubmoduleSomeData
public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoiNonneg
public import P.ResidueConePoints.ProjectiveLinePoints.LabLePow
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.RationalPointApproximation.FamilyResidueBounds.PowBound
public import P.ResidueConePoints.ProjectiveLinePoints.AlgebraicNumbersLePow

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.CeilLtAddOneHcTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
  {N : ℕ} [NeZero N] {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]

open Classical in
theorem distLeCard_9 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hAddLeFoldl : w.RpowNonnegCondition c sc g)
    (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : BinaryForms.Data w.W.M k} {R B : ℝ}
    (hI : MatrixLabSubmoduleSomeData w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B divisorsImage.j divisorsImage.τ divisorsImage.b k divisorsImage.V cN D) :
    (∀ v, (k : ℝ) ^ 2 * radius (D.z v) ^ 2 ≤ (k : ℝ) ^ 2 * divisorsImage.rangeIoiDivisorsImage_2 + g.β ^ 2 * sc.T ^ 30) ∧
    (k : ℝ) ^ 2 * divisorsImage.rangeIoiDivisorsImage_2 - 2 * k * divisorsImage.D₁ - g.β ^ 2 * sc.T ^ 30 ≤ radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 ∧
    D.saturatedFiltration.ringHomEqSupport ≤ k * divisorsImage.D₁ + g.β ^ 2 * sc.T ^ 30 ∧
    3 * radius (D.saturatedFiltration.fiber (0, 1)) ≤ g.β ^ 2 * sc.T ^ 30 ∧
    Real.sqrt divisorsImage.rangeIoiDivisorsImage_2 ≤ g.β * sc.T ^ 3 ∧
    matrixCard_2 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤ g.β ^ 2 * sc.T ^ 30 := by
  classical
  obtain ⟨⟨-, hW⟩, -⟩ := hAddLeFoldl
  have hPowBound_72 : sc.T ^ c ≤ g.β := hW.2.2.1
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith only [hT]
  have hPowEqLeTrans_34 : sc.T ^ 1000 ≤ g.β := le_trans (pow_le_pow_right₀ coefficientNormInProof (by omega)) hPowBound_72
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hPowEqLeTrans_34
  have filterInProof_54 : 0 < g.β := by linarith only [hAddBound_15]
  have hPowEqTEq : 1 ≤ sc.T ^ 60 := one_le_pow₀ coefficientNormInProof
  have realInProof_126 : (k : ℝ) < sc.T ^ 60 + 1 := hk ▸ Nat.ceil_lt_add_one (by positivity)
  have hAlgebraMapEqUnfold : sc.T ^ 60 ≤ (k : ℝ) := hk ▸ Nat.le_ceil _
  have realInProof_83 : (k : ℝ) ≤ sc.T ^ 61 := by
    have hPowEqOneLePow : sc.T ^ 61 = sc.T * sc.T ^ 60 := by ring
    nlinarith only [realInProof_126, hPowEqOneLePow, hT, hPowEqTEq]
  have hk0Impl : (1 : ℝ) ≤ k := hPowEqTEq.trans hAlgebraMapEqUnfold
  have hMem_20 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank (F := ℚ) (E := L), PairMemDomUpperData.cardEqFinrank]
  have hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    rw [Fintype.card_prod, hMem_20, Nat.cast_mul, mul_comm]
    exact divisorsImage.card
  obtain ⟨hMulBoundIdentity, -⟩ := LeOfPowLePowLeftInvAntiTheory.matrixCardLeCard (card := Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) (k := k)
    hT hPowEqLeTrans_34 realInProof_83 hcard (by positivity) le_rfl
  obtain ⟨hNormIdentity_7, hHcardHsupp, hznImpl⟩ := rangeIoiNonneg hI
  have hInjBound := labLePow hI
  have isIntegralInProof_183 : divisorsImage.rangeIoiDivisorsImage_2 = rangeIoi_9 sc.n divisorsImage.b := rfl
  have hPowBound_73 : divisorsImage.D₁ = rangeIoi_7 sc.n (divisorsImage.b (none, divisorsImage.τ)) (divisorsImage.b (some (.inr divisorsImage.j), divisorsImage.τ)) := rfl
  rw [isIntegralInProof_183, hPowBound_73]
  have hMatrixEqBy_4 : 0 ≤ matrixCard_3 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold matrixCard_3 binEntropyBound
    positivity
  have hErrBound : 100 * (k : ℝ) ^ 2 * (g.β * (sc.T ^ 190)⁻¹ + 3) * (g.β * sc.T ^ 2) * sc.T +
      10 * (g.β * sc.T ^ 2) ^ 2 * sc.T + 1 ≤
      matrixCard_2 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
        (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold matrixCard_2
    linarith only [hMatrixEqBy_4]
  set E := matrixCard_2 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
    (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k with hE
  set rangeIoiDivisorsImage_2 := rangeIoi_9 sc.n divisorsImage.b with rangeIoiDivisorsImage_3
  set D₁ := rangeIoi_7 sc.n (divisorsImage.b (none, divisorsImage.τ)) (divisorsImage.b (some (.inr divisorsImage.j), divisorsImage.τ)) with rangeIoiDivisorsImage_4
  set e₁ := g.β * (sc.T ^ 190)⁻¹ with mulSelfLtMulSelf
  set matrixInProof_20 := g.β * sc.T ^ 2 with matrixInProof_990
  set s := √rangeIoiDivisorsImage_2 with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = rangeIoiDivisorsImage_2 := Real.sq_sqrt hNormIdentity_7
  have hLeTransIdentity_2 : 0 ≤ e₁ := by positivity
  have hPowEqOneLePow_63 : 1 ≤ sc.T ^ 190 := one_le_pow₀ coefficientNormInProof
  have hByIdentity_229 : e₁ ≤ g.β := by
    rw [mulSelfLtMulSelf]
    calc g.β * (sc.T ^ 190)⁻¹ ≤ g.β * 1 := by gcongr; exact inv_le_one_of_one_le₀ hPowEqOneLePow_63
      _ = g.β := mul_one _
  have hT2Impl : 1 ≤ sc.T ^ 2 := one_le_pow₀ coefficientNormInProof
  have hMatrixNonneg_2 : 0 ≤ matrixInProof_20 := by positivity
  have hMatrixEqBy_19 : e₁ ≤ matrixInProof_20 := by
    rw [matrixInProof_990]; nlinarith only [hByIdentity_229, hT2Impl, filterInProof_54]
  have hMulEqLeTrans_5 : 1 ≤ matrixInProof_20 * sc.T := by
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hAddBound_15 hT2Impl) coefficientNormInProof
  have hk2Impl : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have hkkImpl : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk0Impl]
  have hMatrixIdentity_39 : 0 ≤ (k : ℝ) ^ 2 * matrixInProof_20 * sc.T := by positivity
  have hMatrixEqBy_2 : (s + e₁) ^ 2 ≤ rangeIoiDivisorsImage_2 + 3 * matrixInProof_20 * sc.T * e₁ := by
    have h3 : s * e₁ ≤ matrixInProof_20 * sc.T * e₁ := mul_le_mul_of_nonneg_right hHcardHsupp hLeTransIdentity_2
    have h4 : e₁ * e₁ ≤ matrixInProof_20 * e₁ := mul_le_mul_of_nonneg_right hMatrixEqBy_19 hLeTransIdentity_2
    have h5 : matrixInProof_20 * e₁ * 1 ≤ matrixInProof_20 * e₁ * sc.T := mul_le_mul_of_nonneg_left coefficientNormInProof (mul_nonneg hMatrixNonneg_2 hLeTransIdentity_2)
    nlinarith only [hsq, h3, h4, h5]
  have hk3 : (k : ℝ) ^ 2 * (3 * matrixInProof_20 * sc.T * e₁) ≤ E := by
    have h1 : (k : ℝ) ^ 2 * (3 * matrixInProof_20 * sc.T * e₁) ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * matrixInProof_20 * sc.T := by
      nlinarith only [hMatrixIdentity_39, hLeTransIdentity_2]
    have h2 : 0 ≤ 10 * matrixInProof_20 ^ 2 * sc.T + 1 := by positivity
    linarith only [h1, h2, hErrBound]
  have hE0 : 0 ≤ E := by
    have h1 : 0 ≤ (k : ℝ) ^ 2 * (3 * matrixInProof_20 * sc.T * e₁) := by positivity
    linarith only [h1, hk3]
  have hEle : E ≤ g.β ^ 2 * sc.T ^ 30 := hMulBoundIdentity
  have hz2 : ∀ v, radius (D.z v) ^ 2 ≤ (s + e₁) ^ 2 := fun v =>
    pow_le_pow_left₀ (valueNonneg _) (hznImpl v) 2
  have torsionPoints := powBoundInProof_101 D (ζ := s + e₁) hznImpl (p := (0, 1)) (by simp)
  have hMulEqDivNonneg : 0 ≤ D.saturatedFiltration.ringHomEqSupport := D.saturatedFiltration.valueNonneg_33
  have hPowEqBy_155 : (k : ℝ) ^ 2 * (s + e₁) ^ 2 ≤ (k : ℝ) ^ 2 * rangeIoiDivisorsImage_2 + E := by
    have := mul_le_mul_of_nonneg_left hMatrixEqBy_2 hk2Impl
    linarith only [this, hk3]
  have listHeightLog := valueNonneg (D.saturatedFiltration.fiber (0, 1))
  have hAddIdentity_151 : 0 ≤ (k : ℝ) * (s + e₁) := by positivity
  have hValuation : radius (D.saturatedFiltration.fiber (0, 1)) ≤ (k : ℝ) * (s + e₁) := by
    by_contra hc
    push_neg at hc
    have h1 := mul_self_lt_mul_self hAddIdentity_151 hc
    nlinarith only [h1, torsionPoints, hMulEqDivNonneg]
  have hMulEqBy_90 : 3 * radius (D.saturatedFiltration.fiber (0, 1)) ≤ E := by
    have hkse : (k : ℝ) * (s + e₁) ≤ (k : ℝ) * (matrixInProof_20 * sc.T + e₁) := by
      have : s + e₁ ≤ matrixInProof_20 * sc.T + e₁ := by linarith only [hHcardHsupp]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h1 : 3 * ((k : ℝ) * (matrixInProof_20 * sc.T)) ≤ 300 * ((k : ℝ) ^ 2 * matrixInProof_20 * sc.T) := by
      nlinarith only [mul_le_mul_of_nonneg_right hkkImpl (by positivity : (0 : ℝ) ≤ matrixInProof_20 * sc.T), hMatrixIdentity_39]
    have h2 : 3 * ((k : ℝ) * e₁) ≤ 100 * ((k : ℝ) ^ 2 * matrixInProof_20 * sc.T) * e₁ := by
      have h3 : (k : ℝ) * e₁ ≤ (k : ℝ) ^ 2 * e₁ := mul_le_mul_of_nonneg_right hkkImpl hLeTransIdentity_2
      have h4 : (k : ℝ) ^ 2 * e₁ ≤ (k : ℝ) ^ 2 * (matrixInProof_20 * sc.T) * e₁ := by
        have h5 : 0 ≤ (k : ℝ) ^ 2 * e₁ := by positivity
        nlinarith only [h5, hMulEqLeTrans_5]
      nlinarith only [h3, h4, hLeTransIdentity_2, hMatrixIdentity_39]
    have h6Impl : 100 * ((k : ℝ) ^ 2 * matrixInProof_20 * sc.T) * e₁ + 300 * ((k : ℝ) ^ 2 * matrixInProof_20 * sc.T) =
        100 * (k : ℝ) ^ 2 * (e₁ + 3) * matrixInProof_20 * sc.T := by ring
    have h7 : 0 ≤ 10 * matrixInProof_20 ^ 2 * sc.T + 1 := by positivity
    nlinarith only [hValuation, hkse, h1, h2, h6Impl, h7, hErrBound]
  refine ⟨fun v => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (hz2 v) hk2Impl
    linarith only [this, hPowEqBy_155, hEle]
  · linarith only [hInjBound, hEle]
  · linarith only [torsionPoints, hPowEqBy_155, hInjBound, hEle, hE0]
  · linarith only [hMulEqBy_90, hEle]
  · have : matrixInProof_20 * sc.T = g.β * sc.T ^ 3 := by rw [matrixInProof_990]; ring
    linarith only [hHcardHsupp, this]
  · exact hEle

end ZeroFreeHalfPlane.Field.QuantitativeImpl.CeilLtAddOneHcTheory
