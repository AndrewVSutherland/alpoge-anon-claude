module

public import P.GaloisPrimeEstimates.ResidueCoordinates.Quantitative
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.HundredHouseMulLeTheory
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {lab : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → DepTauCardDepData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AtTopMeasureCondition sc lab (q α) (S α).of_applyInProof}
  {p : valuationSubringInProof L} {s : σ → ℝ} {cS : ℕ}

theorem expIdentityLePow_3 (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS) {π : 𝓞 L}
    (numberFieldHouse_2 : NumberField.house (π : L) ≤ sc.T) (hW : w.algebraMapInProof ^ 10 ≤ sc.T) (α : σ) :
    ∃ B : ℕ, (∀ x : expIdentity w.D (ST.D α * ST.h ^ 2), univSup_2 (w.linearIndependentMemSubmodule lab) (π * lieLeNorm (w.linearIndependentMemSubmodule lab) x) ≤ B) ∧
      (Fintype.card w.D : ℝ) * (2 * (B : ℝ) / ST.hLogBound_2 α + (ST.hLogBound_2 α : ℝ) / q α) ≤ 4 * (sc.T ^ 40)⁻¹ := by
  set Q : ℝ := ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) with hQ
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  set T : ℝ := sc.T with hT
  set U : ℝ := (ST.hLogBound_2 α : ℝ) with hUdef
  set qq : ℝ := (q α : ℝ) with hqqImpl
  set c : ℝ := w.algebraMapInProof with hc
  set X : ℝ := c * T * c * d * Q with hX
  have hLeTransIdentity_13 : 100 ≤ c := w.algebraMapInProof_5.hundred
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hdc : d ≤ c := w.algebraMapInProof_5.finrankPos
  have hd0Impl : 0 ≤ d := Nat.cast_nonneg _
  have hC1Nonneg : c ≤ c ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have hc4Impl : c ^ 4 ≤ c ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
  have hcTImpl : c ≤ T := hC1Nonneg.trans hW
  have coefficientNormInProof : 1 ≤ T := hc1.trans hcTImpl
  have hT0Impl : 0 < T := by linarith
  have hQ1Impl : 1 ≤ Q := by
    rw [hQ]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hU0Impl : 0 ≤ U := Nat.cast_nonneg _
  have hNeZeroIdentity_2 : 0 < qq := by rw [hqqImpl]; exact_mod_cast NeZero.pos (q α)
  have hPowEqInvPow : 0 < T ^ 40 := pow_pos hT0Impl 40
  have hPowEqBy_293 : 4 * T ^ 43 * Q ≤ U := by
    have h1 : 4 * T ^ 3 * Q ≤ (T ^ 40)⁻¹ * U :=
      (ST.hPowLeSc α).trans (mul_le_mul_of_nonneg_right ST.τ''.2.2.2 hU0Impl)
    have h2 := mul_le_mul_of_nonneg_right h1 hPowEqInvPow.le
    have h3 : (T ^ 40)⁻¹ * U * T ^ 40 = U := by field_simp
    calc 4 * T ^ 43 * Q = 4 * T ^ 3 * Q * T ^ 40 := by ring
      _ ≤ U := by rw [← h3]; exact h2
  have hPowIdentity_352 : U * T ^ 41 ≤ qq := ST.hPowBound_20 α
  have hClosedBallMembership : 0 ≤ X := by positivity
  refine ⟨⌈X⌉₊, fun x => ?_, ?_⟩
  ·
    have hLabIdentity_3 := w.numberFieldLeAlgebraMap lab x
    have logMax_18 : NumberField.house (((π * lieLeNorm (w.linearIndependentMemSubmodule lab) x : 𝓞 L)) : L) ≤ T * (c * d * Q) := by
      have hm : (((π * lieLeNorm (w.linearIndependentMemSubmodule lab) x : 𝓞 L)) : L) = (π : L) * ((lieLeNorm (w.linearIndependentMemSubmodule lab) x : 𝓞 L) : L) := rfl
      rw [hm]
      refine (NumberField.house_mul_le _ _).trans ?_
      exact mul_le_mul numberFieldHouse_2 hLabIdentity_3 (NumberField.house_nonneg _) hT0Impl.le
    unfold univSup_2
    refine Finset.sup_le fun j _ => ?_
    have hj := (w.algebraMapInProof_5.house lab (π * lieLeNorm (w.linearIndependentMemSubmodule lab) x)).1 j
    have hle : ((((w.linearIndependentMemSubmodule lab).repr (π * lieLeNorm (w.linearIndependentMemSubmodule lab) x) j).natAbs : ℕ) : ℝ) ≤ X := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      calc (|(((w.linearIndependentMemSubmodule lab).repr (π * lieLeNorm (w.linearIndependentMemSubmodule lab) x) j : ℤ) : ℝ)|)
          ≤ c * NumberField.house (((π * lieLeNorm (w.linearIndependentMemSubmodule lab) x : 𝓞 L)) : L) := by exact_mod_cast hj
        _ ≤ c * (T * (c * d * Q)) := mul_le_mul_of_nonneg_left logMax_18 hc0
        _ = X := by rw [hX]; ring
    exact_mod_cast (hle.trans (Nat.le_ceil X))
  · have hB : ((⌈X⌉₊ : ℕ) : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one hClosedBallMembership).le
    have hInfinitePlaceIdentity_2 : 0 < U := by nlinarith [pow_pos hT0Impl 43]
    have hA : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ)) * T ^ 40 ≤ U := by
      have hXLeMax : X ≤ c ^ 3 * T * Q := by
        rw [hX]
        have : c * T * c * d * Q = (c * c * d) * (T * Q) := by ring
        rw [this]
        have : c ^ 3 * T * Q = (c * c * c) * (T * Q) := by ring
        rw [this]
        have hLogLePow_16 : 0 ≤ T * Q := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdc (by positivity)) hLogLePow_16
      have hPowIdentity_365 : c ^ 4 ≤ T := hc4Impl.trans hW
      have e1 : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ)) * T ^ 40 ≤ c * (2 * (X + 1)) * T ^ 40 := by
        have := mul_le_mul hdc (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 2)) (by positivity) hc0
        exact mul_le_mul_of_nonneg_right this hPowEqInvPow.le
      have e2 : c * (2 * (X + 1)) * T ^ 40 ≤ 2 * c ^ 4 * T ^ 41 * Q + 2 * c * T ^ 40 := by
        have : c * (2 * (X + 1)) * T ^ 40 = 2 * c * X * T ^ 40 + 2 * c * T ^ 40 := by ring
        rw [this]
        have h' : 2 * c * X * T ^ 40 ≤ 2 * c * (c ^ 3 * T * Q) * T ^ 40 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXLeMax (by positivity)) hPowEqInvPow.le
        have : 2 * c * (c ^ 3 * T * Q) * T ^ 40 = 2 * c ^ 4 * T ^ 41 * Q := by ring
        linarith
      have e3Impl : 2 * c ^ 4 * T ^ 41 * Q ≤ 2 * T ^ 43 * Q := by
        have hPowEqPowLePowRight_73 : T ^ 42 ≤ T ^ 43 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
        have h1 : 2 * c ^ 4 * T ^ 41 * Q ≤ 2 * T * T ^ 41 * Q := by
          have := mul_le_mul_of_nonneg_right hPowIdentity_365 (by positivity : (0:ℝ) ≤ T ^ 41 * Q)
          nlinarith
        have h2 : 2 * T * T ^ 41 * Q = 2 * T ^ 42 * Q := by ring
        nlinarith [mul_le_mul_of_nonneg_right hPowEqPowLePowRight_73 (by positivity : (0:ℝ) ≤ Q)]
      have e4 : 2 * c * T ^ 40 ≤ 2 * T ^ 43 * Q := by
        have hPowEqPowLePowRight_109 : T ^ 41 ≤ T ^ 43 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
        have h1 : 2 * c * T ^ 40 ≤ 2 * T * T ^ 40 := by nlinarith
        have h2 : 2 * T * T ^ 40 = 2 * T ^ 41 := by ring
        have h3 : T ^ 43 ≤ T ^ 43 * Q := le_mul_of_one_le_right (by positivity) hQ1Impl
        linarith
      linarith
    have hC : d * U * T ^ 40 ≤ qq := by
      have h1 : d * U * T ^ 40 ≤ T * U * T ^ 40 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hdc.trans hcTImpl) hU0Impl) hPowEqInvPow.le
      have h2 : T * U * T ^ 40 = U * T ^ 41 := by ring
      linarith
    have hA' : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ) / U) ≤ (T ^ 40)⁻¹ := by
      rw [mul_div_assoc', div_le_iff₀ hInfinitePlaceIdentity_2, ← div_eq_inv_mul, le_div_iff₀ hPowEqInvPow]
      exact hA
    have hC' : d * (U / qq) ≤ (T ^ 40)⁻¹ := by
      rw [mul_div_assoc', div_le_iff₀ hNeZeroIdentity_2, ← div_eq_inv_mul, le_div_iff₀ hPowEqInvPow]
      exact hC
    have hinv : 0 ≤ (T ^ 40)⁻¹ := inv_nonneg.mpr hPowEqInvPow.le
    rw [mul_add]
    linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.HundredHouseMulLeTheory
