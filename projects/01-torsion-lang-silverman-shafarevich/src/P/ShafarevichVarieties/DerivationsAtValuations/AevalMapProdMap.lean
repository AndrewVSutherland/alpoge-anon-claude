import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.RelativeInequalityAt2
set_option autoImplicit false

noncomputable section
open MvPolynomial Height
namespace ProjectiveVarieties

open EpsilonMemAdjoinRangeIffTheory in
theorem aevalMapProdMap : CramerGeneratesSolutionsGlobalData → CharZeroIntermediateFieldCondition_15 := by
  intro _ K ι _ _ _ x T t
  classical
  choose p q n e using isHomogeneousEqEval t
  choose c hc using logHeightLeFinrank (ι := ι)
  have u0 : aeval x (∏ w ∈ T, q w) ≠ 0 := by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun w _ => n w
  refine ⟨∏ w ∈ T, q w, EpsilonMemAdjoinRangeIffTheory.detLog x (∏ w ∈ T, q w), ∑ w ∈ T, (c (p w) + c (q w)), u0, fun w hw => ⟨(∏ w ∈ T.erase w, q w) * p w, 1, ?_⟩,
    fun i => ⟨X i, 0, by simp⟩, ?_, fun F _ _ y h o => ⟨EpsilonMemAdjoinRangeIffTheory.hom h o, EpsilonMemAdjoinRangeIffTheory.ev x y, fun _ => rfl,
      funext fun i => optionEquivLeftEqAeval h ⟨X i, 1, by simp, by simp, by simp⟩, fun w hw => ?_⟩⟩
  · rw [pow_one, ← Finset.prod_erase_mul T q hw, map_mul, map_mul, mul_assoc, e]
  · rintro w ⟨r, m, f⟩ z
    refine ⟨r, ?_, (∏ w ∈ T, q w) ^ m, 0, ?_⟩
    · rw [← f, map_pow]; exact mul_ne_zero (pow_ne_zero _ u0) z
    · rw [← f, pow_zero, map_one, one_mul, mul_div_cancel_right₀ _ z]
  · rw [map_prod] at o
    have o' := Finset.prod_ne_zero_iff.1 o w hw
    rw [optionEquivLeftEqAeval h ⟨p w, q w, o', e w, mul_div_cancel₀ _ o'⟩]
    refine (hdivImpl _ _).trans ((add_le_add (hc (p w) F y) (hc (q w) F y)).trans ?_)
    rw [← add_mul, ← Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.single_le_sum (f := fun w => c (p w) + c (q w)) (fun _ _ => Nat.zero_le _) hw))
      (add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _))

end ProjectiveVarieties
