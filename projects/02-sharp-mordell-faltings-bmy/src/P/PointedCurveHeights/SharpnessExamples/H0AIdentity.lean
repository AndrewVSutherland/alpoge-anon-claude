import P.PointedCurveHeights.SharpnessExamples.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace h0AIdentity

theorem aIdentity_84 {F : Type} [Field F] (A : Subalgebra F F⸨X⸩) : extend A F = A := by
  have h : (fun y : F⸨X⸩ => y.map (algebraMap F F)) = id := by
    funext y
    ext n
    rfl
  simp only [extend, h, Set.image_id]
  exact Algebra.adjoin_eq A

theorem infinitePlaceEqZero_4 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v x) +
      ∑ᶠ v : FinitePlace F, Real.log (v x) = 0 := by
  have h := NumberField.prod_abs_eq_one hx
  have h1 := left_ne_zero_of_mul_eq_one h
  have h2 := right_ne_zero_of_mul_eq_one h
  have hl := congrArg Real.log h
  rw [Real.log_mul h1 h2, Real.log_one,
    Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne'),
    Real.log_finprod (fun w => FinitePlace.pos_iff.mpr hx)] at hl
  simpa only [Real.log_pow] using hl

theorem heightOneSpectrumDistinct_2 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    {v : FinitePlace F | v x ≠ 1}.Finite :=
  FinitePlace.hasFiniteMulSupport hx

theorem supportGtLog_19 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    (Function.support fun v : FinitePlace F => Real.log (v x)).Finite := by
  refine (heightOneSpectrumDistinct_2 hx).subset fun v hvImpl => ?_
  intro h1
  have h2 := Function.mem_support.mp hvImpl
  simp only [h1, Real.log_one] at h2
  exact h2 rfl

theorem supportGtLog_13 {F : Type} [Field F] [NumberField F] (c : F) :
    (Function.support fun v : FinitePlace F => log⁺ (v c)).Finite := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine (heightOneSpectrumDistinct_2 hc).subset fun v hvImpl => ?_
  intro h1
  have h2 := Function.mem_support.mp hvImpl
  simp only [h1, Real.posLog_one] at h2
  exact h2 rfl

end h0AIdentity

theorem h0AIdentity : ArithmeticCondition_129 := by
  intro _ F _ _ A η θ θ' b c R h hb hR hη hθ hIcoMembership h0 h0Impl hint hle
  classical
  rw [h0AIdentity.aIdentity_84] at hle
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have hRb : (R : F) / b ≠ 0 := div_ne_zero hR' hb
  let finitePlace_23 : FinitePlace F → F⸨X⸩ := fun v => if 1 ≤ v c then θ' else θ
  have hcoeff : ∀ v, (finitePlace_23 v).coeff 0 = if 1 ≤ v c then (R : F) * c / b else (R : F) / b := by
    intro v
    by_cases hvImpl : 1 ≤ v c
    · simp only [finitePlace_23, ite_eq_left hvImpl, h0Impl]
    · simp only [finitePlace_23, ite_eq_right hvImpl, h0]
  have equivFinSubgroupZMod : ∀ v : FinitePlace F, 1 ≤ v c → c ≠ 0 := by
    intro v hvImpl hc
    rw [hc, map_zero] at hvImpl
    linarith
  have hptImpl : ∀ v : FinitePlace F, Real.log (v ((finitePlace_23 v).coeff 0)) =
      Real.log (v ((R : F) / b)) + log⁺ (v c) := by
    intro v
    rw [hcoeff v]
    by_cases hvImpl : 1 ≤ v c
    · have hc := equivFinSubgroupZMod v hvImpl
      rw [ite_eq_left hvImpl, mul_div_right_comm, map_mul,
        Real.log_mul (FinitePlace.pos_iff.mpr hRb).ne' (FinitePlace.pos_iff.mpr hc).ne',
        Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hvImpl)]
    · rw [ite_eq_right hvImpl, (Real.posLog_eq_zero_iff _).mpr
        (by rw [abs_of_nonneg (by positivity)]; exact (not_le.mp hvImpl).le), add_zero]
  have key := hle η finitePlace_23 hη ?_ ?_
  rotate_left
  · intro v
    by_cases hvImpl : 1 ≤ v c
    · refine ⟨by simpa only [finitePlace_23, ite_eq_left hvImpl] using hIcoMembership, ?_,
        by simpa only [finitePlace_23, ite_eq_left hvImpl] using (hint v).2⟩
      rw [hcoeff v, ite_eq_left hvImpl]
      exact div_ne_zero (mul_ne_zero hR' (equivFinSubgroupZMod v hvImpl)) hb
    · refine ⟨by simpa only [finitePlace_23, ite_eq_right hvImpl] using hθ, ?_,
        by simpa only [finitePlace_23, ite_eq_right hvImpl] using (hint v).1 (not_le.mp hvImpl)⟩
      rw [hcoeff v, ite_eq_right hvImpl]
      exact hRb
  · rcases eq_or_ne c 0 with hc | hc
    · refine (h0AIdentity.heightOneSpectrumDistinct_2 hRb).subset fun v hvImpl => ?_
      have hv' : ¬ 1 ≤ v c := by rw [hc, map_zero]; norm_num
      intro h1
      apply hvImpl
      rw [hcoeff v, ite_eq_right hv']
      exact h1
    · refine ((h0AIdentity.heightOneSpectrumDistinct_2 hRb).union (h0AIdentity.heightOneSpectrumDistinct_2 hc)).subset
        fun v hvImpl => ?_
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
      apply hvImpl
      rw [hcoeff v, ite_eq_left hn.2.ge, mul_div_right_comm, map_mul, hn.1, hn.2, one_mul]
  have hfin : ∑ᶠ v : FinitePlace F, Real.log (v ((finitePlace_23 v).coeff 0)) =
      ∑ᶠ v : FinitePlace F, Real.log (v ((R : F) / b)) + ∑ᶠ v : FinitePlace F, log⁺ (v c) := by
    rw [finsum_congr hptImpl, finsum_add_distrib (h0AIdentity.supportGtLog_19 hRb)
      (h0AIdentity.supportGtLog_13 c)]
  have hinf : ∑ v : InfinitePlace F,
      (v.mult : ℝ) * (Real.log (v ((η v).coeff 0 * b)) - log⁺ (v c)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((η v).coeff 0)) +
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v b) -
          ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v c) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr (hη v).2.1).ne'
      (InfinitePlace.pos_iff.mpr hb).ne']
    ring
  have hInfinitePlaceIdentity_15 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((R : F) / b)) =
      finrank ℚ F * Real.log R - ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v b) := by
    have hvImpl : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((R : F) / b)) =
        (v.mult : ℝ) * Real.log R - (v.mult : ℝ) * Real.log (v b) := by
      intro v
      rw [map_div₀, InfinitePlace.map_natCast,
        Real.log_div (Nat.cast_ne_zero.mpr hR) (InfinitePlace.pos_iff.mpr hb).ne']
      ring
    rw [Finset.sum_congr rfl fun v _ => hvImpl v, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hH0AIdentityIdentity := h0AIdentity.infinitePlaceEqZero_4 hRb
  rw [NumberField.logHeight₁_eq c, hinf]
  linarith [key, hfin, hInfinitePlaceIdentity_15, hH0AIdentityIdentity]

end Arithmetic.MilnorWood.SharpnessExamples
