import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition2

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Module Arithmetic.modularFormCard Arithmetic.F

namespace ArithmeticCondition_200

theorem oneBound_5 (F : Type) [Field F] [NumberField F] : 1 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h
  unfold logDiscr
  linarith

theorem addBound_729 (d q r : ℕ) (hd : 1 ≤ d) :
    3 * q * (d + q + 1) + 3 * q + r * d + 1 ≤ arithmeticInProof_8 d q r := by
  have h1 : 3 * q * (d + q + 1) + 3 * q + 1 ≤ 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have hq : q + 1 ≤ (q + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have hn : d + q + 2 ≤ (d + q + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
    have : (q + 1) * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := Nat.mul_le_mul hq hn
    nlinarith
  have h2 : r * d ≤ 100 * d * (r + 1) ^ 4 := by
    have : r ≤ (r + 1) ^ 4 := le_trans (Nat.le_succ r) (Nat.le_self_pow (by norm_num) _)
    nlinarith
  unfold arithmeticInProof_8
  omega

theorem numberFieldNonneg (d q r : ℕ) (hd : 1 ≤ d) (L B : ℝ) (hL : 1 ≤ L) (hB : 0 ≤ B) :
    B + q * Real.log (2 * (d + q + 1)) + 2 * Real.log (q + 1) + q * (L + Real.log (d + q + 1)) + r * d * L ≤
      arithmeticInProof_8 d q r * (L + B) := by
  have hn : (0 : ℝ) < d + q + 1 := by positivity
  have l1 : Real.log (2 * (d + q + 1)) ≤ 2 * (d + q + 1) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (d + q + 1)); linarith
  have l2Impl : Real.log (d + q + 1) ≤ d + q + 1 := by
    have := Real.log_le_sub_one_of_pos hn; linarith
  have expLeNorm : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < q + 1); linarith
  have hN : ((3 * q * (d + q + 1) + 3 * q + r * d + 1 : ℕ) : ℝ) ≤ arithmeticInProof_8 d q r := by
    exact_mod_cast addBound_729 d q r hd
  push_cast at hN
  have hq : (0 : ℝ) ≤ q := by positivity
  have hr : (0 : ℝ) ≤ r := by positivity
  have hdd : (0 : ℝ) ≤ d := by positivity
  have e1 : q * Real.log (2 * (d + q + 1)) ≤ q * (2 * (d + q + 1)) := mul_le_mul_of_nonneg_left l1 hq
  have e2 : q * Real.log (d + q + 1) ≤ q * (d + q + 1) := mul_le_mul_of_nonneg_left l2Impl hq
  have e3Impl : (3 * q * (d + q + 1) + 3 * q : ℝ) ≤ (3 * q * (d + q + 1) + 3 * q) * L := by
    have : (0 : ℝ) ≤ 3 * q * (d + q + 1) + 3 * q := by positivity
    nlinarith
  have hP : (0 : ℝ) ≤ 3 * q * (d + q + 1) + 3 * q + r * d := by positivity
  have e4 : (1 : ℝ) * B ≤ arithmeticInProof_8 d q r * B := by
    apply mul_le_mul_of_nonneg_right _ hB; linarith
  have e5 : (3 * q * (d + q + 1) + 3 * q + r * d : ℝ) * L ≤ arithmeticInProof_8 d q r * L := by
    apply mul_le_mul_of_nonneg_right _ (by linarith); linarith
  nlinarith

end ArithmeticCondition_200

open ArithmeticCondition_200 in
theorem finrankFinrankPos_24 : ArithmeticCondition_200 := by
  intro finrankInProof_31 scaleInProof_6 F _ _ q r G B a b R hq hr hB hR _
  have hd1Impl : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast hd1Impl
  have hL := oneBound_5 F
  have hy := hR.iffBasicOpen
  obtain ⟨inlInr, hNle⟩ := (scaleInProof_6 F (R.valueImpl G) 0).2.2.2.2.2.1 hy
  have hLogIdentity_3 : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ finrank ℚ F := by positivity
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have logInProof_150 : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have hLogLeAdd_2 : 0 ≤ Real.log ((finrank ℚ F : ℝ) + q + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ finrank ℚ F := by positivity
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have hB' : 0 ≤ B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + Real.log (q + 1) := by positivity
  have hvalImpl := finrankInProof_31 F q (R.natDegreeIdentity G) _ R.num R.den hR.evalDistinct_2 hB' hR.coeff
  have hmax : max (varLocalHeight R.num) (varLocalHeight R.den) ≤
      AbcStatement.ht ((a : F) / b) + logDiscr F + Real.log ((finrank ℚ F : ℝ) + q + 1) :=
    max_le hR.hNumLeAbcStatement (by linarith [hR.hDenLeAbcStatement])
  have hqqImpl : (0 : ℝ) ≤ q := by positivity
  have elimDistinctLeAtTop : varLocalHeight (R.valueImpl G) ≤ q * AbcStatement.ht ((a : F) / b) +
      (B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + 2 * Real.log (q + 1) +
        q * (logDiscr F + Real.log ((finrank ℚ F : ℝ) + q + 1))) := by
    have := mul_le_mul_of_nonneg_left hmax hqqImpl
    have hvImpl : varLocalHeight (R.valueImpl G) ≤ _ := hvalImpl
    nlinarith
  have hErrBound := numberFieldNonneg (finrank ℚ F) q r hd1Impl (logDiscr F) B hL hB
  have hA : normFinrank (R.valueImpl G) / finrank ℚ F ≤ varLocalHeight (R.valueImpl G) := by
    rw [div_le_iff₀ hd]; linarith
  have hCompletionIdentityEqUnfold : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hFinrankBound_5 : (r : ℝ) * logDiscr F ≤ r * finrank ℚ F * logDiscr F := by
    have : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast hd1Impl
    have : (0 : ℝ) ≤ r * logDiscr F := by positivity
    nlinarith
  have hpos : 0 ≤ B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + 2 * Real.log (q + 1) +
      q * (logDiscr F + Real.log ((finrank ℚ F : ℝ) + q + 1)) := by
    have : 0 ≤ logDiscr F := by linarith
    positivity
  have hFinrankEqBy_34 : (0 : ℝ) ≤ r * finrank ℚ F * logDiscr F := by
    have : 0 ≤ logDiscr F := by linarith
    positivity
  refine ⟨div_nonneg inlInr hd.le, by linarith, ?_, ?_⟩
  · calc varLocalHeight R.beta
        ≤ (varLocalHeight (R.valueImpl G) - normFinrank (R.valueImpl G) / finrank ℚ F) / r + finrank ℚ F * logDiscr F := hR.hBetaLeValue
      _ = (varLocalHeight (R.valueImpl G) - normFinrank (R.valueImpl G) / finrank ℚ F + r * (finrank ℚ F * logDiscr F)) / r := by
        rw [add_div _ (r * _ : ℝ), mul_div_cancel_left₀ _ hCompletionIdentityEqUnfold.ne']
      _ ≤ _ := (div_le_div_iff_of_pos_right hCompletionIdentityEqUnfold).mpr (by linarith)
  · linarith [hR.hValueLeNormFinrank]

end Arithmetic.BinaryForms
