module
public import P.SzpiroConjecture.DiophantineCorollaries.CorollariesCondition

@[expose] public section

namespace Corollaries

open Real WeierstrassCurve

private theorem logBound_105 (A B : ℤ) : Real.log 2 ≤ logCurveHeight A B :=
  Real.log_le_log (by norm_num) (le_max_right _ _)

private theorem logNonneg_14 (S : Finset ℕ) : 0 ≤ ∑ p ∈ S, Real.log p :=
  Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p

private theorem naiveHeightLeLog_2 {c : ℝ}
    (hc : DenPrimeFactorsCondition c) {A B : ℤ} (hd : negCubicDiscr A B ≠ 0) (S : Finset ℕ)
    (Q : ShortWeierstrassPoint A B) (hQ : IsSIntegralPoint S Q) :
    Q.naiveHeight ≤ c * (1 + logCurveHeight A B + ∑ p ∈ S, Real.log p) := by
  cases Q with
  | zero => exact hQ.elim
  | some x y h =>
    have hEqImpl : y ^ 2 = x ^ 3 + A * x + B := by
      have h1 := (Affine.equation_iff x y).mp h.1
      simpa [shortWeierstrass] using h1
    rw [Affine.Point.naiveHeight_eq_logHeight₁]
    simpa [Affine.Point.xRep] using hc A B hd S x y hEqImpl hQ

theorem oneDivPosLog_2 : CorollariesCondition_110 := by
  intro c D hH argumentInProof_21 hSup argumentInProof_11 A B hd hR P hP S n hn
  obtain ⟨hD0, hL⟩ := argumentInProof_11
  have hD : (0 : ℝ) < D := one_div_pos.mp hD0
  set J := logCurveHeight A B
  set s := ∑ p ∈ S, Real.log p
  have fieldRangeInProof_3 : Real.log 2 ≤ J := logBound_105 A B
  have differentiableOnEqExp : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hLtOfLtOfLeIdentity_38 : (2 : ℝ) / 3 < J := lt_of_lt_of_le differentiableOnEqExp fieldRangeInProof_3
  have hJImpl : 0 < J := by linarith
  have hs : 0 ≤ s := logNonneg_14 S
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hX : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have h8Impl : ((corollariesInProof_13 : ℕ) : ℝ) = 8 := by norm_num [corollariesInProof_13]
  have logbInProof_3 : filterLimUnder (n • P) = (n : ℝ) ^ 2 * filterLimUnder P := hH.2.1 A B hd P n
  have hlowImpl : 1 / (D : ℝ) * J ≤ filterLimUnder P := hL A B hd hR P hP
  have aevalInProof_80 : filterLimUnder (n • P) ≤ (n • P).naiveHeight + 8 * J := by
    have := (abs_le.mp (argumentInProof_21 A B hd (n • P))).2
    rw [h8Impl] at this
    linarith
  have hAffineIdentity := naiveHeightLeLog_2 hSup hd S (n • P) hn
  have h3 : (n : ℝ) ^ 2 * (1 / (D : ℝ) * J) ≤ (n : ℝ) ^ 2 * filterLimUnder P :=
    mul_le_mul_of_nonneg_left hlowImpl hX
  have hmainImpl : (n : ℝ) ^ 2 * J ≤ D * (2 * c * (1 + J + s) + 8 * J) := by
    have he : (n : ℝ) ^ 2 * (1 / (D : ℝ) * J) = (n : ℝ) ^ 2 * J / D := by
      field_simp
    rw [he, div_le_iff₀ hD] at h3
    nlinarith
  have hkeyImpl : 2 * c * (1 + J + s) + 8 * J ≤ (7 * c + 8) * (J + s) := by
    nlinarith [mul_nonneg hc hs, mul_le_mul_of_nonneg_left hLtOfLtOfLeIdentity_38.le hc]
  have hgoal : ((7 * c + 8 : ℝ)) * D * (1 + s / J) = (7 * c + 8) * D * (J + s) / J := by
    field_simp
  push_cast
  rw [h8Impl, hgoal, le_div_iff₀ hJImpl]
  nlinarith [mul_le_mul_of_nonneg_left hkeyImpl hD.le]

end Corollaries
