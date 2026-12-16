module
public import P.SzpiroConjecture.DiophantineCorollaries.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real WeierstrassCurve

private theorem valuePos_59 (A B : ℤ) : 0 < logCurveHeight A B :=
  Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))

private theorem logBound_216 (A B : ℤ) :
    Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) ≤ logCurveHeight A B := by
  unfold logCurveHeight
  apply Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hA : |(A : ℝ)| ≤ |(A : ℝ)| ^ 3 := by
    rcases eq_or_ne A 0 with rfl | hA
    · simp
    · have h1 : (1 : ℝ) ≤ |(A : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hA
      have h2 : (1 : ℝ) ≤ |(A : ℝ)| ^ 2 := one_le_pow₀ h1
      nlinarith [abs_nonneg (A : ℝ)]
  have hB : |(B : ℝ)| ≤ (B : ℝ) ^ 2 := by
    rcases eq_or_ne B 0 with rfl | hB
    · simp
    · have h1 : (1 : ℝ) ≤ |(B : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hB
      rw [← sq_abs]
      nlinarith
  exact max_le_max (max_le_max hA hB) le_rfl

private theorem qEqK_2 {q : ℚ} {m : ℤ} (h : q ^ 2 = m) :
    ∃ k : ℤ, q = k := by
  have hden : q.den ^ 2 = 1 := by
    rw [← Rat.den_pow, h]
    simp
  have h1 : q.den = 1 := by
    simpa using hden
  exact ⟨q.num, ((Rat.den_eq_one_iff q).1 h1).symm⟩

private theorem powIdentity_40 {A B : ℤ} {x y : ℚ}
    (h : (shortWeierstrass A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h' := (Affine.equation_iff x y).1 h.1
  simpa [shortWeierstrass] using h'

private theorem affineEqLog {A B X : ℤ} {y : ℚ}
    (h : (shortWeierstrass A B).toAffine.Nonsingular (X : ℚ) y) :
    (Affine.Point.some (X : ℚ) y h : ShortWeierstrassPoint A B).naiveHeight =
      Real.log (max |(X : ℝ)| 1) := by
  rw [Affine.Point.naiveHeight_eq_logHeight₁]
  simp [Affine.Point.xRep, Rat.logHeight₁_eq_log_max]

private theorem logMaxBound_3 {c : ℕ} {C : ℝ} (hc : MaxCondition_3 c)
    (hC : NaiveHeightCondition C) {A B : ℤ} (hD : negCubicDiscr A B ≠ 0) (Q : ShortWeierstrassPoint A B)
    (hQ : IsIntegralPoint Q) :
    filterLimUnder Q ≤ ((c : ℝ) + C) * logCurveHeight A B := by
  have aevalInProof_80 := (abs_le.1 (hC A B hD Q)).2
  have hAffineIdentity : Q.naiveHeight ≤ (c : ℝ) * logCurveHeight A B := by
    cases Q with
    | zero => exact hQ.elim
    | some x y h =>
      obtain ⟨X, rfl⟩ := hQ
      obtain ⟨Y, rfl⟩ := qEqK_2 (m := X ^ 3 + A * X + B)
        (by rw [powIdentity_40 h]; push_cast; ring)
      have hYX : Y ^ 2 = X ^ 3 + A * X + B := by exact_mod_cast powIdentity_40 h
      rw [affineEqLog]
      have hL := hc A B X Y hD hYX _ (le_max_left _ _) (le_max_right _ _)
      calc Real.log (max |(X : ℝ)| 1) ≤ c * Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) := hL
        _ ≤ (c : ℝ) * logCurveHeight A B :=
          mul_le_mul_of_nonneg_left (logBound_216 A B) (Nat.cast_nonneg _)
  linarith

theorem oneDivPosValuePos : CorollariesMaxConditionCondition := by
  intro c D hH argumentInProof_21 argumentInProof_11 hHL A B hD hR P hP n hn
  obtain ⟨hc, hcP⟩ := argumentInProof_11
  have hNNRealIdentity : (0 : ℝ) < D := one_div_pos.mp hc
  have hJImpl := valuePos_59 A B
  have h1 := hcP A B hD hR P hP
  have h2 := hH.2.1 A B hD P n
  have h3 := logMaxBound_3 hHL argumentInProof_21 hD (n • P) hn
  have h4 : ((n : ℝ) ^ 2 * (1 / (D : ℝ))) * logCurveHeight A B ≤
      ((c : ℝ) + corollariesInProof_13) * logCurveHeight A B :=
    calc ((n : ℝ) ^ 2 * (1 / (D : ℝ))) * logCurveHeight A B
        = (n : ℝ) ^ 2 * (1 / (D : ℝ) * logCurveHeight A B) := by ring
      _ ≤ (n : ℝ) ^ 2 * filterLimUnder P := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = filterLimUnder (n • P) := h2.symm
      _ ≤ ((c : ℝ) + corollariesInProof_13) * logCurveHeight A B := h3
  have h5 : (n : ℝ) ^ 2 ≤ ((c : ℝ) + corollariesInProof_13) * D := by
    have h6Impl := le_of_mul_le_mul_right h4 hJImpl
    rwa [← div_eq_mul_one_div, div_le_iff₀ hNNRealIdentity] at h6Impl
  have h7 : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs]
    exact_mod_cast Int.natAbs_le_self_sq n
  have h10Impl : (n.natAbs : ℝ) ≤ (((c + corollariesInProof_13) * D : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h10Impl

end Corollaries
