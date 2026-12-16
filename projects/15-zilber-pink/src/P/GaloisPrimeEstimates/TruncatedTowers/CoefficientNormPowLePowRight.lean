module
public import P.GaloisPrimeEstimates.PrimeDigitElements.SignIdentityWittVectorCondition
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono
public import P.GaloisPrimeEstimates.TruncatedTowers.LeTransNotNonemptyIffEqEmpty
public import P.GaloisPrimeEstimates.TruncatedTowers.MulBound2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section

namespace ZeroFreeHalfPlane.Field.NegMulLogDefBinEntropyEqNegMulLogTheory

theorem binEntropyLeMul_3 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.binEntropy x ≤ 3 * √x := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  have ha := ZeroFreeHalfPlane.logLeMul_5 h0
  have hb := ZeroFreeHalfPlane.logLeX (x := x) (by linarith)
  rw [Real.log_inv] at ha hb
  have hsq : √x ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.mul_self_sqrt h0, Real.sqrt_nonneg x]

theorem mulBoundInProof_51 {x T u : ℝ} (h0 : 0 ≤ x) (hu : 0 ≤ u) (h12 : x ≤ 1 / 2) (hx : x ≤ u ^ 4)
    (hxTImpl : x * T ≤ u ^ 2) : ZeroFreeHalfPlane.binEntropyBound x T ≤ 2 * u := by
  unfold ZeroFreeHalfPlane.binEntropyBound
  have hb := binEntropyLeMul_3 h0 h12
  have hsx : √x ≤ u ^ 2 := by
    rw [show u ^ 2 = √((u ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u ^ 2)])
  rw [show 2 * u = √((2 * u) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith)

end ZeroFreeHalfPlane.Field.NegMulLogDefBinEntropyEqNegMulLogTheory

namespace ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem SignIdentityWittVectorCondition.coefficientNormPowLePowRight {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof} {c c' : ℕ} (hcc : c ≤ c') {sc : UltrafilterTendstoAtTopRepData}
    {g : TendstoFinsetSumCondition} {p₀ : valuationSubringInProof L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (h : G.SignIdentityWittVectorCondition w c' sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) :
    G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hpowImpl : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ coefficientNormInProof hcc
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) h.logBound.1.2.2.2.1
  have logInProof_149 : 1 ≤ g.β * sc.T := by nlinarith
  have hPrimeFactorsIdentity : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ logInProof_149 hcc
  exact { h with
    logBound := ⟨ZeroFreeHalfPlane.ParWidthFactorialBoundTestData.mono hcc h.logBound.1, ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.AlgebraMapCondition_4.oneLePowOneLeMulOfOneLeOfOneLe w h.logBound.2 coefficientNormInProof hcc⟩
    hCardBound_2 := le_trans hpowImpl h.hCardBound_2
    hPowBound_12 := le_trans (mul_le_mul_of_nonneg_left hPrimeFactorsIdentity (pow_nonneg sc.valueNonneg_42 _)) h.hPowBound_12 }

end ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
