module
public import P.GaloisPrimeEstimates.WitnessContexts.NeZeroLeRflOfApplyCtxData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisPrimeEstimates.WitnessPrimePowers.FinrankLePow
public import P.GaloisPrimeEstimates.WitnessPrimePowers.SubmoduleMatrixGtPart
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.HundredInnerTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem neZeroLeRfl_7 (hH : NeZeroMeasurableConditionCondition L) : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s →
    ∀ U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps, letI := U.lv.letIInProof_74;
      (Fintype.card (QuantitativeCarrier κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 ∧ radius (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hyp U
  letI := U.lv.letIInProof_74
  have hAlgebraMapLeT : (100 : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.hundred
  have hAlgebraMapEqLogBound : w.algebraMapInProof ^ 10 ≤ sc.T := hyp.logBound.2.2.2
  have hAlgebraMapNonneg : (0 : ℝ) ≤ w.algebraMapInProof := by linarith
  have hCardEqFinrankPos : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := PairMemDomUpperData.cardLeAlgebraMap (w := w)
  have hdegImpl : (Module.finrank ℚ L : ℝ) = Fintype.card w.D := by
    exact_mod_cast (PairMemDomUpperData.cardEqFinrank (w := w)).symm
  have hPowEqLeTrans_4 : (10 : ℝ) ^ 20 ≤ sc.T := by
    have h1 : (100 : ℝ) ^ 10 ≤ w.algebraMapInProof ^ 10 := pow_le_pow_left₀ (by norm_num) hAlgebraMapLeT 10
    have h2 : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hPowEqLeTrans_4
  have hcLT : w.algebraMapInProof ≤ sc.T ^ ((1 : ℝ) / 10) := by
    have h := Real.rpow_le_rpow (pow_nonneg hAlgebraMapNonneg 10) hAlgebraMapEqLogBound (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hAlgebraMapNonneg,
      show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at h
  have hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    rw [hdegImpl]; exact hCardEqFinrankPos.trans hcLT
  have hcard : (Fintype.card (QuantitativeCarrier κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 :=
    hyp.cardLePow_9 hPowEqLeTrans_4 hd sc.logLe_3
  refine ⟨hcard.trans (by nlinarith [pow_nonneg (zero_le_one.trans coefficientNormInProof) 4]), ?_⟩
  have hX : IsUniformLocal (fun t γ => U.lv.hExpIdentityIdentity γ t) :=
    IsUniformLocal.computableGt (E := fun o γ => U.lv.hExpIdentityIdentity γ o) (E' := fun o α => V α o) U.lv.hGt_3
  have hCardEqMulLeMulRight_2 : ∀ γ, IsUniformLocal (U.lv.hExpIdentityIdentity γ) := ((iffCardSubmoduleIndep (E := fun γ o => U.lv.hExpIdentityIdentity γ o)).1 hX).1
  have hn₂ : U.sc₂.n = sc.n := U.inner.1.2.1
  have hPowBound_84 : U.sc₂.Y = sc.Y := U.inner.1.2.2.2.1
  have hLogBound_41 : (0 : ℝ) ≤ sc.n * Real.log sc.Y :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans sc.oneLeLog_8)
  have hd2Impl : 2 * (Fintype.card w.D : ℝ) ^ 2 ≤ sc.T := by
    have h8Impl : (2 : ℝ) ≤ w.algebraMapInProof ^ 8 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hAlgebraMapLeT 8)
    have hsq : (Fintype.card w.D : ℝ) ^ 2 ≤ w.algebraMapInProof ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hCardEqFinrankPos 2
    have h10Impl : w.algebraMapInProof ^ 10 = w.algebraMapInProof ^ 2 * w.algebraMapInProof ^ 8 := by ring
    nlinarith [pow_nonneg hAlgebraMapNonneg 2]
  have nonnegativeLeMax : ∀ γ, radius (U.lv.Λ.part γ (U.lv.hExpIdentityIdentity γ)) ^ 2 ≤ 2 * sc.T ^ 2 := by
    intro γ
    have h := U.lv.Λ.powEqFinrank γ (U.lv.hExpIdentityIdentity γ) (hCardEqMulLeMulRight_2 γ)
    rw [hn₂, hPowBound_84] at h
    have h2 : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y ≤ sc.T * sc.T := by
      have := mul_le_mul hd2Impl sc.hLogLeT hLogBound_41 (zero_le_one.trans coefficientNormInProof)
      linarith
    nlinarith
  have hsplit := (CoeffCondition.FamImpl.spanIdentity_43 U.lv.Λ U.lv.hExpIdentityIdentity hX).2.2.2
  rw [hsplit]
  calc ∑ γ, radius (U.lv.Λ.part γ (U.lv.hExpIdentityIdentity γ)) ^ 2 ≤ ∑ antidiagonalTupleInProof_6 : QuantitativeCarrier κ Ps sc.n, 2 * sc.T ^ 2 :=
        Finset.sum_le_sum fun γ _ => nonnegativeLeMax γ
    _ = (Fintype.card (QuantitativeCarrier κ Ps sc.n) : ℝ) * (2 * sc.T ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 4 / 2 * (2 * sc.T ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = sc.T ^ 6 := by ring

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.HundredInnerTheory
