import P.PointedCurveHeights.SharpnessExamples.HeightBelow

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace NumberFieldFinitePlaceCondition_31

variable {F : Type} [Field F] [NumberField F]

lemma finitePlaceEqInfinitePlace_2 {x : F} (hx : x ≠ 0) :
    ∑ᶠ v : FinitePlace F, Real.log (v x) =
      -∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w x) := by
  have h := NumberField.prod_abs_eq_one hx
  have h2 : ∀ v : FinitePlace F, 0 < v x := fun v => FinitePlace.pos_iff.mpr hx
  have hl := congrArg Real.log h
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h),
    Real.log_one, Real.log_prod (fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr hx) _).ne')] at hl
  simp only [Real.log_pow] at hl
  rw [← Real.log_finprod h2]
  linarith

lemma heightOneSpectrumDistinct_2 {x : F} (hx : x ≠ 0) : {v : FinitePlace F | v x ≠ 1}.Finite :=
  FinitePlace.hasFiniteMulSupport hx

lemma finitePlaceStrictBound (a : F) : {v : FinitePlace F | 1 < v a}.Finite := by
  by_cases ha : a = 0
  · refine Set.finite_empty.subset fun v (hvImpl : 1 < v a) => ?_
    rw [ha, map_zero] at hvImpl
    exact absurd hvImpl (by norm_num)
  · exact (heightOneSpectrumDistinct_2 ha).subset fun v hvImpl => ne_of_gt hvImpl

lemma heightEqInfinitePlace_3 {a b : F} {e R : ℕ} (hb : b ≠ 0) (hR : R ≠ 0) (v : FinitePlace F) :
    Real.log (v ((R : F) * (if v a < 1 then 1 else a ^ e) / b)) =
      Real.log (v (R : F)) + e * log⁺ (v a) - Real.log (v b) := by
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have aevalPderiv_4 : v (R : F) ≠ 0 := (FinitePlace.pos_iff.mpr hR').ne'
  have hvb : v b ≠ 0 := (FinitePlace.pos_iff.mpr hb).ne'
  split_ifs with h
  · rw [mul_one, map_div₀, Real.log_div aevalPderiv_4 hvb,
      (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_nonneg (apply_nonneg v a)]; exact h.le)]
    ring
  · rw [not_lt] at h
    have ha : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      norm_num at h
    have hva : v a ≠ 0 := (FinitePlace.pos_iff.mpr ha).ne'
    rw [map_div₀, map_mul, map_pow, Real.log_div (mul_ne_zero aevalPderiv_4 (pow_ne_zero _ hva)) hvb,
      Real.log_mul aevalPderiv_4 (pow_ne_zero _ hva), Real.log_pow,
      Real.posLog_eq_log (by rw [abs_of_nonneg (apply_nonneg v a)]; exact h)]

lemma adjoinIntegralClosure {a b : F} {e R : ℕ} (hb : b ≠ 0) (hR : R ≠ 0) :
    {v : FinitePlace F | v ((R : F) * (if v a < 1 then 1 else a ^ e) / b) ≠ 1}.Finite := by
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  refine (((heightOneSpectrumDistinct_2 hR').union (heightOneSpectrumDistinct_2 hb)).union (finitePlaceStrictBound a)).subset ?_
  intro v hvImpl
  simp only [Set.mem_ofPred_eq] at hvImpl
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hn
  obtain ⟨⟨h1, h2⟩, h3⟩ := hn
  apply hvImpl
  split_ifs with h
  · rw [mul_one, map_div₀, h1, h2, div_one]
  · have : v a = 1 := le_antisymm h3 (not_lt.mp h)
    rw [map_div₀, map_mul, map_pow, h1, h2, this]
    simp

end NumberFieldFinitePlaceCondition_31

theorem hRCastNeZero : NumberFieldFinitePlaceCondition_31 := by
  intro F _ _ a b e R c hb hR hc
  obtain rfl : c = fun v => (R : F) * (if v a < 1 then 1 else a ^ e) / b := funext hc
  refine ⟨NumberFieldFinitePlaceCondition_31.adjoinIntegralClosure hb hR, ?_⟩
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have matrixInProof_54 : (Function.support fun v : FinitePlace F => Real.log (v (R : F))).Finite :=
    (NumberFieldFinitePlaceCondition_31.heightOneSpectrumDistinct_2 hR').subset fun v hvImpl h1 => hvImpl (by simp [h1])
  have sBImpl : (Function.support fun v : FinitePlace F => Real.log (v b)).Finite :=
    (NumberFieldFinitePlaceCondition_31.heightOneSpectrumDistinct_2 hb).subset fun v hvImpl h1 => hvImpl (by simp [h1])
  have sAImpl : (Function.support fun v : FinitePlace F => (e : ℝ) * log⁺ (v a)).Finite := by
    refine (NumberFieldFinitePlaceCondition_31.finitePlaceStrictBound a).subset fun v hvImpl => ?_
    simp only [Function.mem_support] at hvImpl
    by_contra h
    apply hvImpl
    rw [(Real.posLog_eq_zero_iff _).2 (by
      rw [abs_of_nonneg (apply_nonneg v a)]; exact not_lt.mp h), mul_zero]
  simp_rw [NumberFieldFinitePlaceCondition_31.heightEqInfinitePlace_3 hb hR]
  rw [finsum_sub_distrib (matrixInProof_54.union sAImpl |>.subset (Function.support_add _ _)) sBImpl,
    finsum_add_distrib matrixInProof_54 sAImpl, ← mul_finsum, NumberFieldFinitePlaceCondition_31.finitePlaceEqInfinitePlace_2 hR', NumberFieldFinitePlaceCondition_31.finitePlaceEqInfinitePlace_2 hb,
    NumberField.logHeight₁_eq]
  have hRs : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (R : F)) =
      Module.finrank ℚ F * Real.log R := by
    simp only [InfinitePlace.map_natCast]
    rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hS : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w b) - e * log⁺ (w a)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w b) -
        e * ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w a) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hRs, hS]
  ring

end Arithmetic.MilnorWood.SharpnessExamples
