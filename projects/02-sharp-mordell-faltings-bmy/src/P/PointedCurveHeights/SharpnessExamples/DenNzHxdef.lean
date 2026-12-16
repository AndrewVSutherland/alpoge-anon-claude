import P.PointedCurveHeights.SharpnessExamples.HeightBelow

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace denNzHxdef

theorem logBound_232 : Real.log 4 ≤ 2 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  rw [h]; linarith

theorem numberFieldLeDiscr (F : Type) [Field F] [NumberField F] (x : F) (a : ℤ)
    (hx2 : x ^ 2 = (a : F)) (htop : ℚ⟮x⟯ = ⊤) (h2 : finrank ℚ F = 2) :
    |NumberField.discr F| ≤ 4 * |a| := by
  have hint : IsIntegral ℤ x := ⟨X ^ 2 - C a, monic_X_pow_sub_C _ two_ne_zero, by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hx2]; simp⟩
  have hdegImpl : (minpoly ℚ x).natDegree = 2 := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ x), htop,
      IntermediateField.finrank_top', h2]
  have hminImpl : minpoly ℚ x = X ^ 2 - C (a : ℚ) :=
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite ℚ x))
      (monic_X_pow_sub_C _ two_ne_zero) (minpoly.dvd ℚ x (by simp [hx2]))
      (by rw [natDegree_X_pow_sub_C, hdegImpl])).symm
  have ha : a ≠ 0 := by
    rintro rfl
    have hx0 : x = 0 := by simpa using hx2
    subst hx0
    rw [minpoly.zero] at hdegImpl
    simp at hdegImpl
  let sigInProof : 𝓞 F := ⟨x, hint⟩
  have hTrdegIdentity : Algebra.trace ℤ (𝓞 F) 1 = 2 := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_trace_int]
    rw [show ((1 : 𝓞 F) : F) = algebraMap ℚ F 1 by simp, Algebra.trace_algebraMap, h2]
    simp
  have hTraceIdentity_3 : Algebra.trace ℤ (𝓞 F) sigInProof = 0 := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_trace_int]
    show Algebra.trace ℚ F x = _
    rw [trace_eq_finrank_mul_minpoly_nextCoeff, hminImpl,
      nextCoeff_of_natDegree_pos (by rw [natDegree_X_pow_sub_C]; norm_num),
      natDegree_X_pow_sub_C, show 2 - 1 = 1 from rfl, coeff_sub, coeff_X_pow, coeff_C]
    simp
  have hTraceEqMul_2 : Algebra.trace ℤ (𝓞 F) (sigInProof * sigInProof) = 2 * a := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_trace_int]
    show Algebra.trace ℚ F (x * x) = _
    rw [← sq, hx2, show (a : F) = algebraMap ℚ F (a : ℚ) by simp, Algebra.trace_algebraMap, h2]
    simp
  let w : Fin 2 → 𝓞 F := ![1, sigInProof]
  have hw : Algebra.discr ℤ w = 4 * a := by
    rw [Algebra.discr_def, Matrix.det_fin_two]
    simp [w, Algebra.traceMatrix_apply, Algebra.traceForm_apply, hTrdegIdentity, hTraceIdentity_3, hTraceEqMul_2]
    ring
  let B : Basis (Fin 2) ℤ (𝓞 F) :=
    Module.finBasisOfFinrankEq ℤ (𝓞 F) (by rw [RingOfIntegers.rank, h2])
  have hB := NumberField.discr_eq_discr F B
  have key : 4 * a = (B.toMatrix w).det ^ 2 * NumberField.discr F := by
    rw [← hw, ← hB, ← Algebra.discr_of_matrix_vecMul, Basis.toMatrix_map_vecMul]
  have hd : (B.toMatrix w).det ≠ 0 := by
    intro h0
    rw [h0] at key
    simp at key
    exact ha key
  have h1 : 1 ≤ (B.toMatrix w).det ^ 2 := by
    have := pow_pos (abs_pos.2 hd) 2
    rw [sq_abs] at this
    exact this
  calc |NumberField.discr F| = 1 * |NumberField.discr F| := (one_mul _).symm
    _ ≤ (B.toMatrix w).det ^ 2 * |NumberField.discr F| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |4 * a| := by rw [key, abs_mul, abs_of_nonneg (sq_nonneg (B.toMatrix w).det)]
    _ = 4 * |a| := by rw [abs_mul]; norm_num

end denNzHxdef

theorem denNzHxdef : NumberFieldIsSquareCondition := by
  intro F _ _ θ u hθ hu hden h2
  obtain ⟨r, hr⟩ := hden
  have hr0 : (r : ℚ) ≠ 0 := by
    intro h
    have h' : r = 0 := by exact_mod_cast h
    have := u.den_nz
    rw [hr, h'] at this
    simp at this
  set x : F := (r : F) * θ with hxdef
  have hx2 : x ^ 2 = (u.num : F) := by
    have hq : ((r : ℚ) ^ 2 * u) = (u.num : ℚ) := by
      rw [sq, ← Nat.cast_mul, ← hr, mul_comm]
      exact Rat.mul_den_eq_num u
    have := congrArg (fun q : ℚ => (q : F)) hq
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast] at this
    rw [hxdef, mul_pow, hu, ← this]
  have htop : ℚ⟮x⟯ = ⊤ := by
    rw [eq_top_iff, ← hθ, IntermediateField.adjoin_simple_le_iff]
    have hAevalIdentity_30 : θ = ((r : ℚ)⁻¹ : ℚ) • x := by
      have hGt_12 : (r : F) ≠ 0 := by exact_mod_cast hr0
      rw [hxdef, Rat.smul_def, ← mul_assoc]
      simp [inv_mul_cancel₀ hGt_12]
    rw [hAevalIdentity_30]
    exact IntermediateField.smul_mem _ (IntermediateField.mem_adjoin_simple_self ℚ x)
  have hbound := denNzHxdef.numberFieldLeDiscr F x u.num hx2 htop h2
  have ha : u.num ≠ 0 := by
    intro h0
    have := NumberField.discr_ne_zero F
    rw [h0] at hbound
    simp at hbound
    exact this hbound
  have hD : (0 : ℝ) < |(NumberField.discr F : ℝ)| := by
    exact_mod_cast abs_pos.2 (NumberField.discr_ne_zero F)
  have finiteIndexInProof_16 : |(NumberField.discr F : ℝ)| ≤ 4 * |(u.num : ℝ)| := by exact_mod_cast hbound
  have haR : (0 : ℝ) < |(u.num : ℝ)| := by exact_mod_cast abs_pos.2 ha
  have hmax : |(u.num : ℝ)| ≤ ((max u.num.natAbs u.den : ℕ) : ℝ) := by
    rw [Nat.cast_max]
    refine le_trans ?_ (le_max_left _ _)
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [Rat.logHeight₁_eq_log_max]
  calc Real.log |(NumberField.discr F : ℝ)| ≤ Real.log (4 * |(u.num : ℝ)|) :=
        Real.log_le_log hD finiteIndexInProof_16
    _ = Real.log 4 + Real.log |(u.num : ℝ)| := Real.log_mul (by norm_num) haR.ne'
    _ ≤ 2 + Real.log ((max u.num.natAbs u.den : ℕ) : ℝ) := by
        gcongr
        exact denNzHxdef.logBound_232
    _ = _ := add_comm _ _

end Arithmetic.MilnorWood.SharpnessExamples
