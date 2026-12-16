module
public import P.DiophantineApplications.CrossRatioHeights.PrimrecRangeCondition
public import P.DiophantineApplications.CrossRatioHeights.LogHTcard

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl

open Arithmetic.PreperiodicPoints Arithmetic.PreperiodicPoints.ArithmeticCondition_83 NumberField Height Real Module

namespace ArithmeticExplicitInequalities_18

theorem logLePow_55 (d J : ℝ) (hd : 1 ≤ d) (hJImpl : 0 ≤ J) :
    2 * (d - 1) * (d + 1) * (d ^ 2 + d ^ 4 + d) * J + d ^ 2 * log 2 * J ≤
      (2 * d ^ 2 * (d ^ 4 + d ^ 2 + d) + d ^ 2) * J := by
  have hX : 0 ≤ (d ^ 2 + d ^ 4 + d) * J := mul_nonneg (by positivity) hJImpl
  have hLogIdentity_3 : log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h1 : 2 * (d - 1) * (d + 1) * ((d ^ 2 + d ^ 4 + d) * J) ≤ 2 * d ^ 2 * ((d ^ 2 + d ^ 4 + d) * J) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hX
  have h2 : d ^ 2 * J * log 2 ≤ d ^ 2 * J * 1 :=
    mul_le_mul_of_nonneg_left hLogIdentity_3 (mul_nonneg (by positivity) hJImpl)
  nlinarith

end ArithmeticExplicitInequalities_18

open ArithmeticExplicitInequalities_18 in
theorem hTcardExistsNatLeMulHeight : ArithmeticExplicitInequalities_18 := by
  intro hFG hPCImpl hDL polynomialInProof_117 d F _ _ hd S J hJImpl hS hgen
  obtain ⟨T, hTS, hTcard, hCoefficientNormSpan⟩ := hFG F S hgen
  obtain ⟨c, hc, hSubfieldEqTop⟩ := hPCImpl F T hCoefficientNormSpan
  obtain ⟨n, hn, hnle, hIsIntegralEqBy_2⟩ := exists_nat_le_mulHeight₁ (∑ t ∈ T, (c t : F) * t)
  have hθ := logHeightLeFinrank_27 F T c J hJImpl (fun t ht => hS t (hTS ht)) hc hTcard
  have hα := logHeightLeFinrank_26 F _ n hn hnle
  have h1 := hDL F _ hIsIntegralEqBy_2 (intermediateFieldEqTop_16 F _ n hn hSubfieldEqTop)
  have h2 := polynomialInProof_117 F ((n : F) * ∑ t ∈ T, (c t : F) * t)
  have hdisc : 0 < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have differentiableOnEqExp := (log_le_log hdisc h1).trans h2
  subst hd
  have hd1Impl : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hJ0Impl : (0 : ℝ) ≤ J := zero_le_one.trans hJImpl
  have hA : 2 * ((finrank ℚ F : ℝ) - 1) * logHeight₁ ((n : F) * ∑ t ∈ T, (c t : F) * t) ≤
      2 * ((finrank ℚ F : ℝ) - 1) * ((finrank ℚ F : ℝ) + 1) *
        ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J := by
    have h3 : 0 ≤ 2 * ((finrank ℚ F : ℝ) - 1) := by linarith
    calc _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          logHeight₁ (∑ t ∈ T, (c t : F) * t)) := mul_le_mul_of_nonneg_left hα h3
      _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          (((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J)) := by gcongr
      _ = _ := by ring
  have hB : (finrank ℚ F : ℝ) ^ 2 * log 2 ≤ (finrank ℚ F : ℝ) ^ 2 * log 2 * J :=
    le_mul_of_one_le_right (by positivity) hJImpl
  have hC := logLePow_55 (finrank ℚ F : ℝ) J hd1Impl hJ0Impl
  have hD : ((arithmeticExplicitInequalities_9 (finrank ℚ F) : ℕ) : ℝ) =
      2 * (finrank ℚ F : ℝ) ^ 2 * ((finrank ℚ F : ℝ) ^ 4 + (finrank ℚ F : ℝ) ^ 2 + finrank ℚ F) +
        (finrank ℚ F : ℝ) ^ 2 := by
    unfold arithmeticExplicitInequalities_9; push_cast; ring
  rw [hD]
  linarith

end Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl
