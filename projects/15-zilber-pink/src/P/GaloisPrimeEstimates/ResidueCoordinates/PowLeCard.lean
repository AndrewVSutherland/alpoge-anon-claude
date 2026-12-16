module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RedData
public import P.GaloisPrimeEstimates.ResidueCoordinates.AlgebraMap

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {lab : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → DepTauCardDepData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AtTopMeasureCondition sc lab (q α) (S α).of_applyInProof}
  {p : valuationSubringInProof L} {s : σ → ℝ} {cS : ℕ}

theorem powLeCard_3 (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS)
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) {π : 𝓞 L} (numberFieldHouse_2 : NumberField.house (π : L) ≤ sc.T) (hW : w.algebraMapInProof ^ 10 ≤ sc.T) :
    4 * (sc.T ^ 40)⁻¹ ≤ 1 / 4 ∧ (Fintype.card w.D : ℝ) / ST.h ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      2 * (Fintype.card w.D : ℝ) / ST.h ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      (∀ α, Real.log (Fintype.card (expIdentity w.D (ST.h * ST.D α))) ≤ ST.scInProof.T) ∧
      ∀ α (x : expIdentity w.D (ST.h * ST.D α)),
        (Fintype.card w.D : ℝ) * univSup_2 (w.linearIndependentMemSubmodule lab) (-(π * lieLeNorm (w.linearIndependentMemSubmodule lab) x)) ≤ 4 * (sc.T ^ 40)⁻¹ * q α := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hPowEqInvPow : 0 < sc.T ^ 40 := pow_pos hT0Impl 40
  have hDivPosIdentity : 0 ≤ (sc.T ^ 40)⁻¹ := inv_nonneg.mpr hPowEqInvPow.le
  have hPowEqLeTrans_15 : (sc.T ^ 40)⁻¹ * sc.T ^ 41 = sc.T := by
    rw [show sc.T ^ 41 = sc.T ^ 40 * sc.T by ring, ← mul_assoc, inv_mul_cancel₀ hPowEqInvPow.ne', one_mul]
  have hh : sc.T ^ 41 ≤ (ST.h : ℝ) := ST.hPowLeH
  have listHeightLog : (0 : ℝ) < ST.h := lt_of_lt_of_le (pow_pos hT0Impl 41) hh
  have hb : BasisOneLeCardLeHouseData (w.linearIndependentMemSubmodule lab) w.algebraMapInProof := w.algebraMapInProof_5.algebraMapInProof_12 lab
  have hc1 : 1 ≤ w.algebraMapInProof := hb.one_le
  have hc0 : 0 ≤ w.algebraMapInProof := by linarith
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := hb.card_le
  have hc4Impl : w.algebraMapInProof ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ hc1 (by norm_num)) hW
  have hcTImpl : w.algebraMapInProof ≤ sc.T := le_trans (le_self_pow₀ hc1 (by norm_num)) hc4Impl
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans hdc hcTImpl
  have hDenLeH : (Fintype.card w.D : ℝ) / ST.h ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ listHeightLog]
    calc (Fintype.card w.D : ℝ) ≤ sc.T := hd
      _ = (sc.T ^ 40)⁻¹ * sc.T ^ 41 := hPowEqLeTrans_15.symm
      _ ≤ (sc.T ^ 40)⁻¹ * ST.h := mul_le_mul_of_nonneg_left hh hDivPosIdentity
  have h3 : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ coefficientNormInProof
  have idealInProof_67 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ coefficientNormInProof
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have expInProof_148 : (16 : ℝ) ≤ sc.T ^ 40 :=
      calc (16 : ℝ) ≤ sc.T := by linarith
        _ ≤ sc.T ^ 40 := le_self_pow₀ coefficientNormInProof (by norm_num)
    have : (sc.T ^ 40)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) expInProof_148
    linarith
  · linarith
  · rw [mul_div_assoc]; linarith
  · intro α
    have hcard : Fintype.card (expIdentity w.D (ST.h * ST.D α)) = (ST.h * ST.D α) ^ Fintype.card w.D := by
      simp [expIdentity, ZMod.card]
    rw [hcard, Nat.cast_pow, Real.log_pow, ST.hMulIdentity.2.2.2.2]
    have hpos : (0 : ℝ) < ((ST.h * ST.D α : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.h * ST.D α))
    have hle : ((ST.h * ST.D α : ℕ) : ℝ) ≤ (q α : ℝ) := by
      have hX : (0 : ℝ) ≤ (ST.h : ℝ) * ST.D α := by positivity
      calc ((ST.h * ST.D α : ℕ) : ℝ) = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by push_cast; ring
        _ ≤ sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h3 hX) idealInProof_67 zero_le_one (by positivity)
        _ = sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.hPowBound_13 α
    have differentiableOnEqExp : Real.log ((ST.h * ST.D α : ℕ) : ℝ) ≤ Real.log (q α) := Real.log_le_log hpos hle
    have hmul : (Fintype.card w.D : ℝ) * Real.log ((ST.h * ST.D α : ℕ) : ℝ) ≤
        (Fintype.card w.D : ℝ) * Real.log (q α) := mul_le_mul_of_nonneg_left differentiableOnEqExp (Nat.cast_nonneg _)
    linarith [hq α]
  · intro α x
    have hneg : univSup_2 (w.linearIndependentMemSubmodule lab) (-(π * lieLeNorm (w.linearIndependentMemSubmodule lab) x)) = univSup_2 (w.linearIndependentMemSubmodule lab) (π * lieLeNorm (w.linearIndependentMemSubmodule lab) x) := by
      simp only [univSup_2, map_neg, Finsupp.neg_apply, Int.natAbs_neg]
    rw [hneg]
    have hm := hb.univSupLeNumberField π (lieLeNorm (w.linearIndependentMemSubmodule lab) x)
    have hiv : (univSup_2 (w.linearIndependentMemSubmodule lab) (lieLeNorm (w.linearIndependentMemSubmodule lab) x) : ℝ) ≤ (ST.h : ℝ) * ST.D α := by
      have := (univSupLtQ (w.linearIndependentMemSubmodule lab) x).le
      exact_mod_cast this
    have hX : (0 : ℝ) ≤ (ST.h : ℝ) * ST.D α := by positivity
    have hc3 : 0 ≤ w.algebraMapInProof ^ 3 := pow_nonneg hc0 3
    have hAlgebraMapEqMulNonneg_2 : 0 ≤ w.algebraMapInProof ^ 3 * sc.T := mul_nonneg hc3 hT0Impl.le
    have hA : w.algebraMapInProof ^ 3 * NumberField.house (π : L) * (univSup_2 (w.linearIndependentMemSubmodule lab) (lieLeNorm (w.linearIndependentMemSubmodule lab) x) : ℝ) ≤
        w.algebraMapInProof ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α) :=
      mul_le_mul (mul_le_mul_of_nonneg_left numberFieldHouse_2 hc3) hiv (Nat.cast_nonneg _) hAlgebraMapEqMulNonneg_2
    have coefficientNormMvPolynomial : sc.T ≤ sc.T ^ 3 := le_self_pow₀ coefficientNormInProof (by norm_num)
    have h2 : sc.T * sc.T ≤ 4 * sc.T ^ 3 * sc.T := by nlinarith
    calc (Fintype.card w.D : ℝ) * (univSup_2 (w.linearIndependentMemSubmodule lab) (π * lieLeNorm (w.linearIndependentMemSubmodule lab) x) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * (w.algebraMapInProof ^ 3 * NumberField.house (π : L) *
            (univSup_2 (w.linearIndependentMemSubmodule lab) (lieLeNorm (w.linearIndependentMemSubmodule lab) x) : ℝ)) :=
          mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      _ ≤ (Fintype.card w.D : ℝ) * (w.algebraMapInProof ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α)) :=
          mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
      _ ≤ w.algebraMapInProof * (w.algebraMapInProof ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α)) :=
          mul_le_mul_of_nonneg_right hdc (mul_nonneg hAlgebraMapEqMulNonneg_2 hX)
      _ = w.algebraMapInProof ^ 4 * sc.T * ((ST.h : ℝ) * ST.D α) := by ring
      _ ≤ sc.T * sc.T * ((ST.h : ℝ) * ST.D α) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc4Impl hT0Impl.le) hX
      _ ≤ 4 * sc.T ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α) := mul_le_mul_of_nonneg_right h2 hX
      _ = 4 * (sc.T ^ 40)⁻¹ * (sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41) := by
          rw [show 4 * (sc.T ^ 40)⁻¹ * (sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41) =
            4 * sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * ((sc.T ^ 40)⁻¹ * sc.T ^ 41) by ring, hPowEqLeTrans_15]
          ring
      _ ≤ 4 * (sc.T ^ 40)⁻¹ * q α := mul_le_mul_of_nonneg_left (ST.hPowBound_13 α) (by positivity)

end ZeroFreeHalfPlane.Field.QuantitativeImpl
