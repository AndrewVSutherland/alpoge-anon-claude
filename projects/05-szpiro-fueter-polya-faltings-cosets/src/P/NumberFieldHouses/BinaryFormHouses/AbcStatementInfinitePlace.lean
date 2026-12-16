import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition

noncomputable section
namespace Arithmetic.BinaryForms
open NumberField Module Arithmetic.modularFormCard

namespace ArithmeticCondition_368

theorem logDiscrNonneg_2 (F : Type) [Field F] [NumberField F] : 0 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold logDiscr
  linarith

theorem sumBound_191 {ι : Type} [Fintype ι] (m u : ι → ℝ) (hm : ∀ v, 1 ≤ m v) (hu : ∀ v, 0 ≤ u v) (w : ι) :
    u w ≤ ∑ v, m v * u v := by
  calc u w ≤ m w * u w := le_mul_of_one_le_left (hu w) (hm w)
    _ ≤ ∑ v, m v * u v :=
      Finset.single_le_sum (f := fun v => m v * u v)
        (fun v _ => mul_nonneg (le_trans zero_le_one (hm v)) (hu v)) (Finset.mem_univ w)

end ArithmeticCondition_368

open ArithmeticCondition_368 in
theorem abcStatementInfinitePlace : ArithmeticCondition_368 := by
  intro hP F _ _ x y hy hupImpl w
  set h := AbcStatement.ht ((x : F) / y)
  set t : InfinitePlace F → ℝ := fun v => Real.log (max (v (x : F)) (v (y : F))) with ht
  have hsum := hP F x y hy
  have hN : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) := Real.log_natCast_nonneg _
  have hmult : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hdefImpl : ∑ v : InfinitePlace F, (v.mult : ℝ) * (h + logDiscr F - t v) ≤ finrank ℚ F * logDiscr F := by
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * (h + logDiscr F - t v) =
        (∑ v : InfinitePlace F, (v.mult : ℝ)) * (h + logDiscr F) - ∑ v : InfinitePlace F, (v.mult : ℝ) * t v := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, hmult]
    simp only [ht]
    linarith
  have hw := sumBound_191 (fun v : InfinitePlace F => (v.mult : ℝ)) (fun v => h + logDiscr F - t v)
    (fun v => InfinitePlace.one_le_mult) (fun v => by simp only [ht]; linarith [hupImpl v]) w
  have hL := logDiscrNonneg_2 F
  simp only [ht] at hw
  linarith

end Arithmetic.BinaryForms
