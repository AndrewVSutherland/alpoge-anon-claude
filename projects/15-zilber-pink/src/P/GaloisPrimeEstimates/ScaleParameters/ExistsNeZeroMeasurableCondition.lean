module
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.ScaleParameters.NameSpanChartKindDataMono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

theorem SubringOrderExponentTestData.oneLePowOneLeMulOfOneLeOfOneLe {c c' : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {T' : ℝ} (hW : SubringOrderExponentTestData c sc g T') (hT : 1 ≤ T')
    (hc : c' ≤ c) : SubringOrderExponentTestData c' sc g T' := by
  obtain ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl⟩ := hW
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans h3
  have logInProof_149 : 1 ≤ g.β * T' := one_le_mul_of_one_le_of_one_le hβ hT
  have p1 : T' ^ c' ≤ T' ^ c := pow_le_pow_right₀ hT hc
  have p2 : (g.β * T') ^ c' ≤ (g.β * T') ^ c := pow_le_pow_right₀ logInProof_149 hc
  refine ⟨h1, h2, p1.trans h3, p2.trans h4, p2.trans h5, h6Impl, fun P hP => ?_, h8Impl⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (T' ^ c)⁻¹ ≤ (T' ^ c')⁻¹ := inv_anti₀ (by positivity) p1
  gcongr

theorem existsNeZeroMeasurableCondition_2 (h : NeZeroMeasurableConditionCondition) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → SubringOrderExponentTestData c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], MeasurableCondition sc.n a → g.LamCondition a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T → Nonempty (w.AtTopMeasureCondition sc q a) := by
  obtain ⟨cH, hH⟩ := h 1
  refine ⟨cH + 40, ?_⟩
  intro w sc g T' hT hEBound hW hG hτ hArithmeticActionMemSubmodule a q _ ha hdiscInProof_2 hle prodMulDistribHprod hq
  have hTBound_2 : 100 ≤ T' := sc.tEqLeSelfPowLe.trans hT
  have coefficientNormInProof : 1 ≤ T' := by linarith
  have hT0Impl : 0 < T' := by linarith
  obtain ⟨hK, expInProof_150, hCStrictBound, hlo, hΛ, -, -, -⟩ := id hW
  have hAddBound_15 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < T') (by omega)).trans_le hCStrictBound
  have logInProof_149 : 1 < g.β * T' := by nlinarith
  have hPowEqPowPos_3 : 0 < g.β * T' := by linarith
  have powerSeriesCoeff_14 : (g.β * T') ^ cH ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ logInProof_149.le (by omega)
  have idealMvPolynomial_4 : T' ^ cH ≤ T' ^ (cH + 40) := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hMulEqLeMulOfOneLeLeft_2 : T' ^ (cH + 40) ≤ (g.β * T') ^ (cH + 40) :=
    pow_le_pow_left₀ hT0Impl.le (le_mul_of_one_le_left hT0Impl.le hAddBound_15.le) _
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.expLeAdd]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.existsComputableEffectiveCase P hP).2
  have hValueNonneg_27 : (T' / T'⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul, ← pow_two, ← pow_mul]
    calc T' ^ (2 * 20) ≤ (g.β * T') ^ (2 * 20) :=
          pow_le_pow_left₀ hT0Impl.le (le_mul_of_one_le_left hT0Impl.le hAddBound_15.le) _
      _ ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ logInProof_149.le (by omega)
      _ ≤ sc.ω.Λ := hΛ
  let sc' : UltrafilterTendstoAtTopRepData :=
    { ω := sc.ω, n := sc.n, T := T', e := T'⁻¹, τ := (T'⁻¹ / T') ^ 4, G := T', lo := sc.lo, Y := sc.Y,
      existsComputableEffectiveCase := sc.existsComputableEffectiveCase, nBound := sc.nBound, hLogLeT := sc.hLogLeT.trans hT, tEqLeSelfPowLe := hTBound_2,
      maxBound := le_rfl, valuePos := inv_pos.2 hT0Impl, addLeLog := (one_div T').ge, valuePos_2 := by positivity,
      hPowBound_2 := le_rfl, hPowBound := hValueNonneg_27 }
  have hW' : SubringOrderExponentTestData cH sc' g sc'.T := (SubringOrderExponentTestData.oneLePowOneLeMulOfOneLeOfOneLe hW coefficientNormInProof (by omega) : SubringOrderExponentTestData cH sc g T')
  have hCardEqHY : sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left powerSeriesCoeff_14 (pow_nonneg hY _)).trans prodMulDistribHprod
  have hq' : (q : ℝ) ≤ Real.exp sc'.T := hq.trans (Real.exp_le_exp.2 hT)
  obtain ⟨J⟩ := hH w sc' g hW' a q ha hdiscInProof_2 hle hCardEqHY hq'
  have hR : T' ^ cH ≤ sc.G := idealMvPolynomial_4.trans (hMulEqLeMulOfOneLeLeft_2.trans hG)
  have hB : g.β * T' ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ hAddBound_15.le (by omega)) (idealMvPolynomial_4) (by positivity) (by positivity)
  have he : (T' ^ 1)⁻¹ ≤ sc.e := by rwa [pow_one]
  have hτ' : sc.τ ≤ (T' ^ (4 * 1 + 4))⁻¹ :=
    hτ.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
  obtain ⟨J', -⟩ := PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.mono w J hR hB he hτ' he
  refine ⟨{ toNeZeroSubmoduleZModDigitsData := J', of_applyInProof := ha, le_one := hle, supp := ?_, hat := ?_, hCardBound := ?_ }⟩
  · intro m μ hμ
    obtain ⟨i, hi, hValuePos_29⟩ : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i := by
      by_contra hNeInProof
      push Not at hNeInProof
      exact hμ (hdiscInProof_2.2 m μ hNeInProof)
    obtain ⟨hEraseLeadNatDegreeLe, hMulLeD⟩ := hValuePos_29
    have hη := g.hValuePos_2
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := hMulLeD
      _ ≤ g.β * T' := by gcongr; exact e2.trans expInProof_150
      _ < (g.β * T') ^ (cH + 40) := lt_self_pow₀ logInProof_149 (by omega)
      _ ≤ sc.lo := hlo
  · have h2 : (g.β * T') ^ 2 ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ logInProof_149.le (by omega)
    have filterInProof_54 : 0 < g.β := by linarith
    have h10Impl : 10 * g.β ≤ (g.β * T') ^ (cH + 40) := by
      refine le_trans ?_ h2
      have hTT : (10 : ℝ) ≤ T' * T' := by nlinarith
      calc 10 * g.β = g.β * 10 := by ring
        _ ≤ g.β * (T' * T') := mul_le_mul_of_nonneg_left hTT filterInProof_54.le
        _ ≤ (g.β * g.β) * (T' * T') :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left filterInProof_54.le hAddBound_15.le) (by positivity)
        _ = (g.β * T') ^ 2 := by ring
    calc 10 * sc.Y ^ sc.n = g.β⁻¹ * (10 * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * T') ^ (cH + 40) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * T') ^ (cH + 40)) := by ring
      _ ≤ sc.τ * q := mul_le_mul hArithmeticActionMemSubmodule prodMulDistribHprod (by positivity) sc.valuePos_2.le
  · have hq0Impl : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    exact (Real.log_le_iff_le_exp hq0Impl).2 hq

end ZeroFreeHalfPlane
