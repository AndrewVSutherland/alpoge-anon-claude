import P.NumberFieldHouses.SlopeTwoReduction.UseExt

noncomputable section
namespace Arithmetic.Flat.ArithmeticFlatCondition_3
open MvPolynomial NumberField Arithmetic.modularFormCard

variable {F : Type} [Field F] [NumberField F]

theorem aevalIdentity_85 {ι : Type} (w : ι → ℕ) (z : ι → 𝓞 F) (c : F) (i D : ℕ) {P : MvPolynomial ι ℤ}
    (hP : P.IsWeightedHomogeneous w D) :
    aeval (fun l => (z l : F) / c ^ (w l * i)) P = ((aeval z P : 𝓞 F) : F) / c ^ (D * i) := by
  have hc : ((aeval z P : 𝓞 F) : F) = aeval (fun l => (z l : F)) P := by
    have h := MvPolynomial.aeval_algebraMap_apply (R := ℤ) (B := F) z P
    simpa [Function.comp_def] using h.symm
  have hfunImpl : (fun l => (z l : F) / c ^ (w l * i)) = fun l => ((c ^ i)⁻¹) ^ w l * (z l : F) := by
    funext l
    rw [div_eq_inv_mul, inv_pow, ← pow_mul, mul_comm i]
  rw [hc, hfunImpl]
  have key : aeval (fun l => ((c ^ i)⁻¹) ^ w l * (z l : F)) P = ((c ^ i)⁻¹) ^ D * aeval (fun l => (z l : F)) P := by
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hw : Finsupp.weight w d = D := hP (mem_support_iff.mp hd)
    rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
    simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
      Finsupp.sum, smul_eq_mul]
    simp only [mul_comm (w _) (d _)]
    ring
  rw [key, inv_pow, ← pow_mul, div_eq_inv_mul, mul_comm i D]

theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ varLocalHeight x :=
  Real.log_nonneg (le_max_left _ _)

theorem houseLeExp (x : 𝓞 F) : house (x : F) ≤ Real.exp (varLocalHeight x) := by
  unfold varLocalHeight
  rw [Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

theorem logBound_76 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : varLocalHeight x ≤ Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem mulLeAdd_3 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ Real.exp (varLocalHeight x + varLocalHeight y) := by
    rw [Real.exp_add]
    push_cast
    exact (house_mul_le _ _).trans (mul_le_mul (houseLeExp x) (houseLeExp y) (house_nonneg _)
      (Real.exp_pos _).le)
  have h1 : (1 : ℝ) ≤ Real.exp (varLocalHeight x + varLocalHeight y) := Real.one_le_exp (add_nonneg (valueNonneg_7 x) (valueNonneg_7 y))
  simpa using logBound_76 h1 h

theorem houseBound (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem houseLeB {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem finrankBound_18 {U x : 𝓞 F} {Y : ℝ} (hU : ∀ v : InfinitePlace F, house (U : F) ≤ 3 * v U) (hU0Impl : U ≠ 0)
    (hY : 0 ≤ Y) (h : varLocalHeight (x * U) ≤ Y + varLocalHeight U) : varLocalHeight x ≤ Y + Real.log 3 := by
  have hIdealDistinct_4 : (U : F) ≠ 0 := by simpa using hU0Impl
  have h1 : 1 ≤ house (U : F) := one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe U) hIdealDistinct_4
  have hLogIdentity_25 : varLocalHeight U = Real.log (house (U : F)) := by unfold varLocalHeight; rw [max_eq_right h1]
  have hxU : house ((x * U : 𝓞 F) : F) ≤ Real.exp Y * house (U : F) := by
    refine (houseLeExp _).trans ?_
    calc Real.exp (varLocalHeight (x * U)) ≤ Real.exp (Y + varLocalHeight U) := Real.exp_le_exp.mpr h
      _ = Real.exp Y * house (U : F) := by
        rw [Real.exp_add, hLogIdentity_25, Real.exp_log (zero_lt_one.trans_le h1)]
  have hvImpl : ∀ v : InfinitePlace F, v (x : F) ≤ 3 * Real.exp Y := by
    intro v
    have hvU : 0 < v (U : F) := (AbsoluteValue.pos_iff _).mpr hIdealDistinct_4
    have hm : v (x : F) * v (U : F) ≤ 3 * Real.exp Y * v (U : F) := by
      calc v (x : F) * v (U : F) = v ((x * U : 𝓞 F) : F) := by push_cast; rw [map_mul]
        _ ≤ house ((x * U : 𝓞 F) : F) := houseBound v _
        _ ≤ Real.exp Y * house (U : F) := hxU
        _ ≤ Real.exp Y * (3 * v (U : F)) := mul_le_mul_of_nonneg_left (hU v) (Real.exp_pos _).le
        _ = 3 * Real.exp Y * v (U : F) := by ring
    exact le_of_mul_le_mul_right hm hvU
  have h3 : (1 : ℝ) ≤ 3 * Real.exp Y := by
    have := Real.one_le_exp hY
    linarith
  calc varLocalHeight x ≤ Real.log (3 * Real.exp Y) := logBound_76 h3 (houseLeB hvImpl)
    _ = Y + Real.log 3 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, add_comm]

theorem logBound_89 {x y : 𝓞 F} {b : ℝ} (hb : 0 ≤ b) (hx : varLocalHeight x ≤ b) (hy : varLocalHeight y ≤ b) :
    varLocalHeight (x - y) ≤ Real.log 2 + b := by
  have h : house ((x - y : 𝓞 F) : F) ≤ 2 * Real.exp b := by
    have hs : house ((x - y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
      push_cast
      unfold house
      rw [map_sub]
      exact norm_sub_le _ _
    have h1 := (houseLeExp x).trans (Real.exp_le_exp.mpr hx)
    have h2 := (houseLeExp y).trans (Real.exp_le_exp.mpr hy)
    linarith
  have h1 : (1 : ℝ) ≤ 2 * Real.exp b := by have := Real.one_le_exp hb; linarith
  calc varLocalHeight (x - y) ≤ Real.log (2 * Real.exp b) := logBound_76 h1 h
    _ = Real.log 2 + b := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]

theorem sumLeLog {α : Type} (s : Finset α) (x : α → 𝓞 F) {b : ℝ} (hb : 0 ≤ b) (h : ∀ a ∈ s, varLocalHeight (x a) ≤ b) :
    varLocalHeight (∑ a ∈ s, x a) ≤ Real.log (s.card + 1) + b := by
  have hs : house ((∑ a ∈ s, x a : 𝓞 F) : F) ≤ (s.card + 1) * Real.exp b := by
    push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    calc ∑ a ∈ s, house (x a : F) ≤ ∑ _a ∈ s, Real.exp b :=
          Finset.sum_le_sum fun a ha => (houseLeExp _).trans (Real.exp_le_exp.mpr (h a ha))
      _ = s.card * Real.exp b := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s.card + 1) * Real.exp b := by nlinarith [Real.exp_pos b]
  have h1 : (1 : ℝ) ≤ (s.card + 1) * Real.exp b := by
    have := Real.one_le_exp hb
    have : (1 : ℝ) ≤ s.card + 1 := by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]
    nlinarith
  calc varLocalHeight (∑ a ∈ s, x a) ≤ Real.log ((s.card + 1) * Real.exp b) := logBound_76 h1 hs
    _ = Real.log (s.card + 1) + b := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]

theorem powIdentity_193 {Q : F} (a b : F) {x y T : ℕ} (h : x + y = T) :
    a / Q ^ x * (b / Q ^ y) = a * b / Q ^ T := by
  rw [div_mul_div_comm, ← pow_add, h]

end Arithmetic.Flat.ArithmeticFlatCondition_3
