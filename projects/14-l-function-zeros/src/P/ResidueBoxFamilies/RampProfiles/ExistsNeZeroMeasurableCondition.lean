module

public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.ScaleParameters.ExistsNeZeroMeasurableCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

theorem existsNeZeroMeasurableCondition (hH : NeZeroMeasurableConditionCondition) (a : ℕ) :
    ∃ cF : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), SubringOrderExponentTestData cF sc g sc.T →
      (g.β * sc.T) ^ cF ≤ sc.G → sc.e = (sc.T ^ a)⁻¹ → g.β⁻¹ ≤ sc.τ →
      ∀ (b : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], MeasurableCondition sc.n b → g.LamCondition b → (∀ m μ, b m μ ≤ 1) →
        sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q → Real.log q ≤ sc.T → Nonempty (w.AtTopMeasureCondition sc q b) := by
  obtain ⟨cH, hS⟩ := hH a
  refine ⟨cH + 40, ?_⟩
  intro w sc g hW hG he hArithmeticActionMemSubmodule b q _ hb hdiscInProof_2 hle prodMulDistribHprod logInProof_150
  have hTBound_2 : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hT0Impl : 0 < sc.T := by linarith
  obtain ⟨-, expInProof_150, hCStrictBound, hlo, -, -, -, -⟩ := id hW
  have hAddBound_15 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < sc.T) (by omega)).trans_le hCStrictBound
  have logInProof_149 : 1 < g.β * sc.T := by nlinarith
  have hPowEqPowPos_3 : 0 < g.β * sc.T := by linarith
  have powerSeriesCoeff_14 : (g.β * sc.T) ^ cH ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ logInProof_149.le (by omega)
  have idealMvPolynomial_4 : sc.T ^ cH ≤ sc.T ^ (cH + 40) := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hMulEqLeMulOfOneLeLeft_2 : sc.T ^ (cH + 40) ≤ (g.β * sc.T) ^ (cH + 40) :=
    pow_le_pow_left₀ hT0Impl.le (le_mul_of_one_le_left hT0Impl.le hAddBound_15.le) _
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.expLeAdd]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.existsComputableEffectiveCase P hP).2
  have hW' : SubringOrderExponentTestData cH sc g sc.T := SubringOrderExponentTestData.oneLePowOneLeMulOfOneLeOfOneLe hW coefficientNormInProof (by omega)
  have hCardEqHY : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left powerSeriesCoeff_14 (pow_nonneg hY _)).trans prodMulDistribHprod
  have hq0Impl : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq' : (q : ℝ) ≤ Real.exp sc.T := (Real.log_le_iff_le_exp hq0Impl).1 logInProof_150
  obtain ⟨J⟩ := hS w sc g hW' b q hb hdiscInProof_2 hle hCardEqHY hq'
  have hR : sc.T ^ cH ≤ sc.G := idealMvPolynomial_4.trans (hMulEqLeMulOfOneLeLeft_2.trans hG)
  have hB : g.β * sc.T ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ hAddBound_15.le (by omega)) idealMvPolynomial_4 (by positivity) (by positivity)
  have heImpl : (sc.T ^ a)⁻¹ ≤ sc.e := he.ge
  have hτ : sc.τ ≤ (sc.T ^ (4 * a + 4))⁻¹ := by
    have h1 := sc.hPowBound_2
    rw [he] at h1
    have h2 : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * a + 4))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
      congr 2
      ring
    rwa [h2] at h1
  obtain ⟨J', -⟩ := PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.mono w J hR hB heImpl hτ heImpl
  refine ⟨{ toNeZeroSubmoduleZModDigitsData := J', of_applyInProof := hb, le_one := hle, supp := ?_, hat := ?_, hCardBound := logInProof_150 }⟩
  · intro m μ hμ
    obtain ⟨i, hi, hValuePos_29⟩ : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i := by
      by_contra hNeInProof
      push_neg at hNeInProof
      exact hμ (hdiscInProof_2.2 m μ hNeInProof)
    obtain ⟨hEraseLeadNatDegreeLe, hMulLeD⟩ := hValuePos_29
    have hη := g.hValuePos_2
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := hMulLeD
      _ ≤ g.β * sc.T := by gcongr; exact e2.trans expInProof_150
      _ < (g.β * sc.T) ^ (cH + 40) := lt_self_pow₀ logInProof_149 (by omega)
      _ ≤ sc.lo := hlo
  · have h2 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ logInProof_149.le (by omega)
    have filterInProof_54 : 0 < g.β := by linarith
    have h10Impl : 10 * g.β ≤ (g.β * sc.T) ^ (cH + 40) := by
      refine le_trans ?_ h2
      have hTT : (10 : ℝ) ≤ sc.T * sc.T := by nlinarith
      calc 10 * g.β = g.β * 10 := by ring
        _ ≤ g.β * (sc.T * sc.T) := mul_le_mul_of_nonneg_left hTT filterInProof_54.le
        _ ≤ (g.β * g.β) * (sc.T * sc.T) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left filterInProof_54.le hAddBound_15.le) (by positivity)
        _ = (g.β * sc.T) ^ 2 := by ring
    calc 10 * sc.Y ^ sc.n = g.β⁻¹ * (10 * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * sc.T) ^ (cH + 40) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ (cH + 40)) := by ring
      _ ≤ sc.τ * q := mul_le_mul hArithmeticActionMemSubmodule prodMulDistribHprod (by positivity) sc.valuePos_2.le

end ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory
