module
public import P.EffectiveVojtaInequality.IteratedDerivatives.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
open NumberField Height Module AbcStatement

section Height
variable {F : Type} [Field F] [NumberField F]

private lemma finrankStrictBound_3 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

private lemma totalWeightEqFinrank : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F

private lemma valueNonneg_2 (x : F) : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) finrankStrictBound_3.le

private lemma valueEqZero_19 : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]

private lemma singleIdentity_7 : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]

private lemma addLeLog_2 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrankStrictBound_3 (F := F)
  have h := logHeight₁_add_le x y
  rw [totalWeightEqFinrank] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

private lemma logLeOne : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma mulLeAdd_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y

private lemma unfoldLogHeightEq (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]

private lemma unfoldLogHeightEq_2 (x : F) : ht (-x) = ht x := by unfold ht; rw [logHeight₁_neg]

private lemma logBound_29 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, valueEqZero_19, le_refl]
  | succ n ih =>
    push_cast
    have h := addLeLog_2 (n : F) 1
    rw [singleIdentity_7] at h
    linarith

private lemma natAbsBound (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.natAbs_eq a with h | h
  · have e : (a : F) = (a.natAbs : F) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast _
    rw [e]
    exact logBound_29 _
  · have e : (a : F) = -(a.natAbs : F) := by
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, unfoldLogHeightEq_2]
    exact logBound_29 _

private lemma numBoundInProof_3 (r : ℚ) : ht (r : F) ≤ (r.num.natAbs + r.den) * Real.log 2 := by
  rw [Rat.cast_def, div_eq_mul_inv]
  have h1 := mulLeAdd_2 (r.num : F) (r.den : F)⁻¹
  rw [unfoldLogHeightEq] at h1
  have h2 := natAbsBound (F := F) r.num
  have h3 := logBound_29 (F := F) r.den
  linarith

end Height

theorem finrankFinrankPos_2 : NumberFieldAlgebraMapCondition := by
  refine ⟨fun F _ _ => ⟨valueEqZero_19, singleIdentity_7, fun x y => ⟨valueNonneg_2 x, ?_, mulLeAdd_2 x y, unfoldLogHeightEq_2 x, unfoldLogHeightEq x⟩⟩,
    fun q => ⟨(q.num.natAbs + q.den) * Real.log 2, fun F _ _ => numBoundInProof_3 q⟩⟩
  have h := addLeLog_2 x y
  have h2 := logLeOne
  linarith

end Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
