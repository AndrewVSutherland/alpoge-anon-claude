import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition2

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Module Arithmetic.modularFormCard Arithmetic.F

namespace ProCondition_5

variable {F : Type} [Field F] [NumberField F]

theorem rangeCoeffIdentity_18 {R : Type} [CommRing R] {G : MvPolynomial (Fin 2) R} {n : ℕ}
    (hG : G.IsHomogeneous n) (c x y : R) : rangeCoeff G (c * x) (c * y) = c ^ n * rangeCoeff G x y := by
  unfold rangeCoeff
  have hvImpl : (![c * x, c * y] : Fin 2 → R) = fun i => c * ![x, y] i := by
    funext i
    fin_cases i <;> rfl
  rw [hvImpl, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdegImpl : (∑ i ∈ m.support, m i) = n := by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem logDiscrNonneg_2 : 0 ≤ logDiscr F := by
  unfold logDiscr
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  linarith

theorem valueNonneg_2 (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem aBound_5 {x : 𝓞 F} {L : ℝ} (hL : 0 ≤ L) (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L) :
    varLocalHeight x ≤ L := by
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    simpa using h (InfinitePlace.mk φ)
  have h2 : max 1 (house (x : F)) ≤ Real.exp L := max_le (Real.one_le_exp hL) h1
  unfold varLocalHeight
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) := Real.log_le_log (by positivity) h2
    _ = L := Real.log_exp L

theorem submoduleIdentity_98 {R : Type} [CommRing R] (x y j : R) : Ideal.span {x + j * y, y} = Ideal.span {x, y} := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))),
      Ideal.subset_span (by simp)⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, Ideal.subset_span (by simp)⟩
    have h := Ideal.sub_mem (Ideal.span {x + j * y, y})
      (Ideal.subset_span (show x + j * y ∈ ({x + j * y, y} : Set R) by simp))
      (Ideal.mul_mem_left _ j (Ideal.subset_span (show y ∈ ({x + j * y, y} : Set R) by simp)))
    simpa using h

end ProCondition_5

open ProCondition_5 in
theorem proCondition_3 : ProCondition_5 := by
  intro hunitInProof_4 finrankLog_3 hGG hAlg hCoeff _ F _ _ q G B a b hG hhom hB branchInProof_26 hb hvalImpl
  obtain ⟨a₁, μ, hμ, hab, hmax, hnorm⟩ := hunitInProof_4 F a b hb
  have hPolynomialEqMinpoly : (μ : F) ≠ 0 := by exact_mod_cast hμ
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have hptImpl : (a₁ : F) / μ = (a : F) / b := by
    rw [div_eq_div_iff hPolynomialEqMinpoly hbF]
    have h : ((a₁ * b : 𝓞 F) : F) = ((μ * a : 𝓞 F) : F) := by rw [hab]
    push_cast at h
    linear_combination h
  have hlowImpl := finrankLog_3 F a₁ μ hμ (by rw [hptImpl]; exact hmax)
  rw [hptImpl] at hlowImpl
  obtain ⟨j, hj, hj0, hValuationLeOne_2⟩ := hGG F q G hG hhom a₁ μ _ hlowImpl
  have hG1Impl : rangeCoeff G a₁ μ ≠ 0 := by
    intro h0
    have e : μ ^ q * rangeCoeff G a b = b ^ q * rangeCoeff G a₁ μ := by
      rw [← rangeCoeffIdentity_18 hhom μ a b, ← rangeCoeffIdentity_18 hhom b a₁ μ,
        mul_comm b a₁, hab, mul_comm b μ]
    rw [h0, mul_zero] at e
    exact mul_ne_zero (pow_ne_zero _ hμ) hvalImpl e
  have hL : 0 ≤ AbcStatement.ht ((a : F) / b) + logDiscr F := add_nonneg (valueNonneg_2 _) logDiscrNonneg_2
  have hM : ∀ w : InfinitePlace F, max (w (a₁ : F)) (w (μ : F)) ≤ Real.exp (AbcStatement.ht ((a : F) / b) + logDiscr F) := by
    intro w
    have hpos : 0 < max (w (a₁ : F)) (w (μ : F)) :=
      lt_max_of_lt_right (InfinitePlace.pos_iff.2 hPolynomialEqMinpoly)
    exact (Real.log_le_iff_le_exp hpos).1 (hmax w)
  have hjR : (j : ℝ) ≤ finrank ℚ F + q := by exact_mod_cast hj
  refine ⟨a₁ + j * μ, μ, j, by rw [add_sub_cancel_right]; exact hab, hμ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hAlg (𝓞 F) (j : 𝓞 F) G).2.1 a₁ μ]
    exact hG1Impl
  · rw [(hAlg (𝓞 F) (j : 𝓞 F) G).2.2.1]
    exact hj0
  · intro i
    have h1 := hCoeff F q G B j hhom hB branchInProof_26 i
    have h2 : Real.log (2 * ((j : ℝ) + 1)) ≤ Real.log (2 * (finrank ℚ F + q + 1)) :=
      Real.log_le_log (by positivity) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) q)
    linarith
  · intro w
    push_cast
    exact hValuationLeOne_2 w
  · have hn : (0 : ℝ) < finrank ℚ F + q + 1 := by positivity
    refine aBound_5 (by have := Real.log_nonneg     (by linarith : (1 : ℝ) ≤ finrank ℚ F + q + 1); linarith)
      fun w => ?_
    rw [Real.exp_add, Real.exp_log hn]
    have h1 : w ((a₁ + j * μ : 𝓞 F) : F) ≤ w (a₁ : F) + j * w (μ : F) := by
      push_cast
      calc w ((a₁ : F) + j * μ) ≤ w (a₁ : F) + w ((j : F) * μ) := w.1.add_le _ _
        _ = w (a₁ : F) + j * w (μ : F) := by rw [map_mul, InfinitePlace.map_natCast]
    have ha := (le_max_left _ _).trans (hM w)
    have hm := (le_max_right _ _).trans (hM w)
    have hj' : (j : ℝ) * w (μ : F) ≤ j * Real.exp (AbcStatement.ht ((a : F) / b) + logDiscr F) :=
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg j)
    have he := Real.exp_pos (AbcStatement.ht ((a : F) / b) + logDiscr F)
    nlinarith
  · exact aBound_5 hL fun w => (le_max_right _ _).trans (hM w)
  · rw [submoduleIdentity_98]
    exact hnorm

end Arithmetic.BinaryForms
