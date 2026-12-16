module
public import P.EffectiveFunctionFields.IntegralPointCorollaries.CorollariesIntegralCondition

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic.V AbcStatement Corollaries.Curves
private lemma oneBound_52 (w : FinitePlace ℚ) (z : ℤ) : w (z : ℚ) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun a b => FinitePlace.add_le w a b)

private lemma maxBound_137 (w : FinitePlace ℚ) {rationalInProof_9 rationalInProof_10 R : ℤ}
    (hdivImpl : ∀ q : ℤ, q ∣ rationalInProof_9 → q ∣ rationalInProof_10 → q ∣ R) : w (R : ℚ) ≤ max (w (rationalInProof_9 : ℚ)) (w (rationalInProof_10 : ℚ)) := by
  obtain ⟨k, hk⟩ := hdivImpl _ (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)
  have hb : ((Int.gcd rationalInProof_9 rationalInProof_10 : ℤ) : ℚ) = rationalInProof_9 * rationalInProof_9.gcdA rationalInProof_10 + rationalInProof_10 * rationalInProof_9.gcdB rationalInProof_10 := by
    exact_mod_cast Int.gcd_eq_gcd_ab rationalInProof_9 rationalInProof_10
  calc w (R : ℚ) = w ((Int.gcd rationalInProof_9 rationalInProof_10 : ℤ) : ℚ) * w (k : ℚ) := by rw [hk, Int.cast_mul, map_mul]
    _ ≤ w ((Int.gcd rationalInProof_9 rationalInProof_10 : ℤ) : ℚ) * 1 :=
      mul_le_mul_of_nonneg_left (oneBound_52 w k) (apply_nonneg                 w _)
    _ = w ((rationalInProof_9 : ℚ) * rationalInProof_9.gcdA rationalInProof_10 + rationalInProof_10 * rationalInProof_9.gcdB rationalInProof_10) := by rw [mul_one, hb]
    _ ≤ max (w ((rationalInProof_9 : ℚ) * rationalInProof_9.gcdA rationalInProof_10)) (w ((rationalInProof_10 : ℚ) * rationalInProof_9.gcdB rationalInProof_10)) := FinitePlace.add_le w _ _
    _ ≤ max (w (rationalInProof_9 : ℚ)) (w (rationalInProof_10 : ℚ)) := by
      rw [map_mul, map_mul]
      exact max_le_max (mul_le_of_le_one_right (apply_nonneg w _)           (oneBound_52 w _))
        (mul_le_of_le_one_right (apply_nonneg w _) (oneBound_52                 w _))

private lemma mapMulOneBoundEq (w : FinitePlace ℚ) {a b : ℤ} (h : w ((a : ℚ) * b) = 1) :
    w (a : ℚ) = 1 ∧ w (b : ℚ) = 1 := by
  rw [map_mul] at h
  have ha := oneBound_52 w a
  have hb := oneBound_52 w b
  have ha0 := apply_nonneg w (a : ℚ)
  have hb0Impl := apply_nonneg w (b : ℚ)
  exact ⟨le_antisymm ha (by nlinarith), le_antisymm hb (by nlinarith)⟩

private lemma addEqOne_24 (w : FinitePlace ℚ) {a : ℤ} (h : w (a : ℚ) ≠ 1) : w ((a : ℚ) + 1) = 1 := by
  have hna : IsNonarchimedean (w : ℚ → ℝ) := fun u v => FinitePlace.add_le w u v
  have hlt : w (a : ℚ) < w 1 := by rw [map_one]; exact lt_of_le_of_ne (oneBound_52 w a) h
  rw [hna.add_eq_right_of_lt (map_neg_eq_map w) hlt, map_one]

private lemma addEqLog_2 (w : FinitePlace ℚ) {x y rationalInProof_9 rationalInProof_10 c R : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hR : R ≠ 0) (hAddEqC : x * rationalInProof_9 + y * rationalInProof_10 = c) (hdivImpl : ∀ q : ℤ, q ∣ rationalInProof_9 → q ∣ rationalInProof_10 → q ∣ R) :
    ∃ i : Fin 4, ![(rationalInProof_10 : ℚ) / x, -rationalInProof_9 / y, rationalInProof_10 / (x + 1), -rationalInProof_9 / (y + 1)] i ≠ 0 ∧
      (w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) = 1) ∧
      Real.log (w (R : ℚ)) ≤ Real.log (w (![(rationalInProof_10 : ℚ) / x, -rationalInProof_9 / y, rationalInProof_10 / (x + 1), -rationalInProof_9 / (y + 1)] i)) := by
  suffices h : ∃ i : Fin 4, (w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) = 1) ∧
      w (R : ℚ) ≤ w (![(rationalInProof_10 : ℚ) / x, -rationalInProof_9 / y, rationalInProof_10 / (x + 1), -rationalInProof_9 / (y + 1)] i) by
    obtain ⟨i, hu, hle⟩ := h
    have hIsWeightedHomogeneousGtOne : 0 < w (R : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hR)
    exact ⟨i, FinitePlace.pos_iff.1 (hIsWeightedHomogeneousGtOne.trans_le hle), hu, Real.log_le_log hIsWeightedHomogeneousGtOne hle⟩
  have hxw : 0 < w (x : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hx)
  have hyw : 0 < w (y : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hy)
  have hx1 := oneBound_52 w x
  have hy1 := oneBound_52 w y
  have hR1 := oneBound_52 w R
  by_cases hc : w (c : ℚ) = 1
  · have hsum : (c : ℚ) = x * rationalInProof_9 + y * rationalInProof_10 := by exact_mod_cast hAddEqC.symm
    have hle := FinitePlace.add_le w ((x : ℚ) * rationalInProof_9)   ((y : ℚ) * rationalInProof_10)
    rw [← hsum, hc] at hle
    have hX : w ((x : ℚ) * rationalInProof_9) ≤ 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hx1 (apply_nonneg  w _)).trans
        ((one_mul _).trans_le (oneBound_52                     w _))
    have hY : w ((y : ℚ) * rationalInProof_10) ≤ 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hy1 (apply_nonneg  w _)).trans
        ((one_mul _).trans_le (oneBound_52                     w _))
    have honeImpl : w ((x : ℚ) * rationalInProof_9) = 1 ∨ w ((y : ℚ)  * rationalInProof_10) = 1 := by
      by_contra! h
      have := max_lt (lt_of_le_of_ne hX h.1) (lt_of_le_of_ne hY h.2)
      linarith
    rcases honeImpl with h | h
    · obtain ⟨hxu, polynomialAeval_27⟩ := mapMulOneBoundEq                     w h
      by_cases hyuImpl : w (y : ℚ) = 1
      · refine ⟨1, fun _ => hyuImpl, ?_⟩
        show w (R : ℚ) ≤ w (-(rationalInProof_9 : ℚ) / y)
        rw [neg_div, map_neg_eq_map, map_div₀, polynomialAeval_27,    hyuImpl, div_one]
        exact hR1
      · have hy' := addEqOne_24 w hyuImpl
        refine ⟨3, fun _ => by simpa using hy', ?_⟩
        show w (R : ℚ) ≤ w (-(rationalInProof_9 : ℚ) / (y + 1))
        rw [neg_div, map_neg_eq_map, map_div₀, polynomialAeval_27,    hy', div_one]
        exact hR1
    · obtain ⟨hyuImpl, hSingleIdentity⟩ := mapMulOneBoundEq                 w h
      by_cases hxu : w (x : ℚ) = 1
      · refine ⟨0, fun _ => hxu, ?_⟩
        show w (R : ℚ) ≤ w ((rationalInProof_10 : ℚ) / x)
        rw [map_div₀, hSingleIdentity, hxu, div_one]
        exact hR1
      · have hx' := addEqOne_24 w hxu
        refine ⟨2, fun _ => by simpa using hx', ?_⟩
        show w (R : ℚ) ≤ w ((rationalInProof_10 : ℚ) / (x + 1))
        rw [map_div₀, hSingleIdentity, hx', div_one]
        exact hR1
  · have key := maxBound_137 w hdivImpl
    by_cases hxy : w (rationalInProof_9 : ℚ) ≤ w (rationalInProof_10 : ℚ)
    · refine ⟨0, fun h => absurd h hc, ?_⟩
      show w (R : ℚ) ≤ w ((rationalInProof_10 : ℚ) / x)
      rw [map_div₀]
      exact (key.trans (max_le hxy le_rfl)).trans (le_div_self (apply_nonneg w _) hxw hx1)
    · refine ⟨1, fun h => absurd h hc, ?_⟩
      show w (R : ℚ) ≤ w (-(rationalInProof_9 : ℚ) / y)
      rw [neg_div, map_neg_eq_map, map_div₀]
      exact (key.trans (max_le le_rfl (le_of_not_ge hxy))).trans (le_div_self (apply_nonneg w _) hyw hy1)

private lemma addNeLog_2 {n : ℕ} (hn : 1 ≤ n) {x y rationalInProof_9 rationalInProof_10 : ℤ} {B : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (evalPderiv_4 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(rationalInProof_9 : ℝ)| |(rationalInProof_10 : ℝ)|) :
    ∃ i : Fin 4, ![(rationalInProof_10 : ℚ) / x, -rationalInProof_9 / y, rationalInProof_10 / (x + 1), -rationalInProof_9 / (y + 1)] i ≠ 0 ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B ≤
      Real.log |(((![(rationalInProof_10 : ℚ) / x, -rationalInProof_9 / y, rationalInProof_10 / (x + 1), -rationalInProof_9 / (y + 1)] i : ℚ)) : ℝ)| := by
  have hxa : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx
  have hya : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy
  have hAevalEqRange : |(x : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_left _ _
  have toExtInProof_19 : |(y : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_right _ _
  have hM1 : (1 : ℝ) ≤ max |(x : ℝ)| |(y : ℝ)| := hxa.trans hAevalEqRange
  have hM0Impl : (0 : ℝ) < max |(x : ℝ)| |(y : ℝ)| := zero_lt_one.trans_le hM1
  have hG0Impl : (0 : ℝ) ≤ max |(rationalInProof_9 : ℝ)| |(rationalInProof_10 : ℝ)| := le_max_of_le_left (abs_nonneg _)
  have hbasisApply : 0 < B * max |(rationalInProof_9 : ℝ)| |(rationalInProof_10 : ℝ)| := zero_lt_one.trans_le ((one_le_pow₀ hM1).trans evalPderiv_4)
  have hG : (0 : ℝ) < max |(rationalInProof_9 : ℝ)| |(rationalInProof_10 : ℝ)| := by
    rcases hG0Impl.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hbasisApply; exact absurd hbasisApply (lt_irrefl 0)
  have hB : 0 < B := by
    by_contra! h
    nlinarith
  have differentiableOnEqExp : ((n : ℝ) - 1) * Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
      Real.log B + Real.log (max |(rationalInProof_9 : ℝ)| |(rationalInProof_10 : ℝ)|) := by
    have h := Real.log_le_log (pow_pos hM0Impl _) evalPderiv_4
    rw [Real.log_pow, Real.log_mul hB.ne' hG.ne', Nat.cast_sub hn, Nat.cast_one] at h
    exact h
  have main : ∀ t : ℝ, max |(rationalInProof_9 : ℝ)| |(rationalInProof_10 : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ t →
      ((n : ℝ) - 2) * Real.log (max |(x : ℝ)| |(y : ℝ)|) - Real.log B ≤ Real.log t := by
    intro t ht
    have h1 := Real.log_le_log (div_pos hG hM0Impl) ht
    rw [Real.log_div hG.ne' hM0Impl.ne'] at h1
    linarith
  by_cases h : |(rationalInProof_9 : ℝ)| ≤ |(rationalInProof_10 : ℝ)|
  · have hq : max |(rationalInProof_9 : ℝ)| |(rationalInProof_10 : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ |(((rationalInProof_10 : ℚ) / x : ℚ) : ℝ)| := by
      push_cast
      rw [abs_div, max_eq_right h]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (zero_lt_one.trans_le hxa) hAevalEqRange
    refine ⟨0, ?_, main _ hq⟩
    show (rationalInProof_10 : ℚ) / x ≠ 0
    intro h0
    rw [h0, Rat.cast_zero, abs_zero] at hq
    exact absurd hq (not_le.2 (div_pos hG hM0Impl))
  · have hq : max |(rationalInProof_9 : ℝ)| |(rationalInProof_10 : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ |((-(rationalInProof_9 : ℚ) / y : ℚ) : ℝ)| := by
      push_cast
      rw [abs_div, abs_neg, max_eq_left (le_of_not_ge h)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (zero_lt_one.trans_le hya) toExtInProof_19
    refine ⟨1, ?_, main _ hq⟩
    show -(rationalInProof_9 : ℚ) / y ≠ 0
    intro h0
    rw [h0, Rat.cast_zero, abs_zero] at hq
    exact absurd hq (not_le.2 (div_pos hG hM0Impl))

theorem addEqLog_3 {n : ℕ} (hn : 1 ≤ n) {x y rationalInProof_9 rationalInProof_10 c R : ℤ} {B : ℝ} (hx : x ≠ 0)
    (hy : y ≠ 0) (hR : R ≠ 0) (hAddEqC : x * rationalInProof_9 + y * rationalInProof_10 = c) (hdivImpl : ∀ q : ℤ, q ∣ rationalInProof_9 → q ∣ rationalInProof_10 → q ∣ R)
    (evalPderiv_4 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(rationalInProof_9 : ℝ)| |(rationalInProof_10 : ℝ)|) :
    ∃ (a : InfinitePlace ℚ → Fin 4) (b : FinitePlace ℚ → Fin 4),
      (∀ v, ![(rationalInProof_10 : ℚ) / x, -rationalInProof_9 / y, rationalInProof_10 / (x + 1), -rationalInProof_9 / (y + 1)] (a v) ≠ 0) ∧
      (∀ w, ![(rationalInProof_10 : ℚ) / x, -rationalInProof_9 / y, rationalInProof_10 / (x + 1), -rationalInProof_9 / (y + 1)] (b w) ≠ 0) ∧
      (∀ w : FinitePlace ℚ, w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] (b w) : ℤ) : ℚ) = 1) ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤
        infinitePlaceMult_5 (fun v => ![(rationalInProof_10 : ℚ) / x, -rationalInProof_9 / y, rationalInProof_10 / (x + 1), -rationalInProof_9 / (y + 1)] (a v))
          (fun w => ![(rationalInProof_10 : ℚ) / x, -rationalInProof_9 / y, rationalInProof_10 / (x + 1), -rationalInProof_9 / (y + 1)] (b w)) := by
  classical
  obtain ⟨i₀, hFinitePlace_26, hi₀⟩ := addNeLog_2 hn hx hy evalPderiv_4
  choose b hb using fun w : FinitePlace ℚ => addEqLog_2 w hx hy hR hAddEqC hdivImpl
  refine ⟨fun _ => i₀, b, fun _ => hFinitePlace_26, fun w => (hb w).1, fun w hw => (hb w).2.1 hw, ?_⟩
  have hAevalIdentity_18 : (R : ℚ) ≠ 0 := by exact_mod_cast hR
  have hLogLePow_15 : ∑ᶠ w : FinitePlace ℚ, Real.log (w (R : ℚ)) = -Real.log |(R : ℝ)| := by
    rw [← Real.log_finprod (fun w => FinitePlace.pos_iff.2 hAevalIdentity_18), FinitePlace.prod_eq_inv_abs_norm hAevalIdentity_18,
      Algebra.norm_self, MonoidHom.id_apply]
    push_cast
    rw [Real.log_inv]
  have hfin : -Real.log |(R : ℝ)| ≤ ∑ᶠ w : FinitePlace ℚ,
      Real.log (w (![(rationalInProof_10 : ℚ) / x, -rationalInProof_9 / y, rationalInProof_10 / (x + 1), -rationalInProof_9 / (y + 1)] (b w))) := by
    rw [← hLogLePow_15]
    refine finsum_le_finsum ?_ ?_ fun w => (hb w).2.2
    · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hAevalIdentity_18) fun w hw => ?_
      simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
      exact fun h => hw (by rw [h, Real.log_one])
    · have hS : ∀ i : Fin 4, (Function.support fun w : FinitePlace ℚ =>
          Real.log (w (![(rationalInProof_10 : ℚ) / x, -rationalInProof_9 / y, rationalInProof_10 / (x + 1), -rationalInProof_9 / (y + 1)] i))).Finite := by
        intro i
        by_cases h0 : ![(rationalInProof_10 : ℚ) / x, -rationalInProof_9 / y, rationalInProof_10 / (x + 1), -rationalInProof_9 / (y + 1)] i = 0
        · simp [h0]
        · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport h0) fun w hw => ?_
          simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
          exact fun h => hw (by rw [h, Real.log_one])
      exact (Set.finite_iUnion hS).subset fun w hw => Set.mem_iUnion.2 ⟨b w, hw⟩
  have hmult : (default : InfinitePlace ℚ).mult = 1 := by
    exact InfinitePlace.mult_isReal ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
  rw [infinitePlaceMult_5, Fintype.sum_unique, hmult, Module.finrank_self, Nat.cast_one, one_mul, div_one,
    Rat.infinitePlace_apply]
  dsimp only
  rw [Rat.cast_abs]
  linarith

theorem addEqLog_4 {n : ℕ} (hn : 1 ≤ n) {x y rationalInProof_9 rationalInProof_10 c R : ℤ} {B : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hR : R ≠ 0) (hAddEqC : x * rationalInProof_9 + y * rationalInProof_10 = c) (hdivImpl : ∀ q : ℤ, q ∣ rationalInProof_9 → q ∣ rationalInProof_10 → q ∣ R)
    (evalPderiv_4 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(rationalInProof_9 : ℝ)| |(rationalInProof_10 : ℝ)|) :
    ∃ (a : InfinitePlace ℚ → Fin 4) (b : FinitePlace ℚ → Fin 4),
      (∀ w : FinitePlace ℚ, w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] (b w) : ℤ) : ℚ) = 1) ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤
        infinitePlaceMult_5 (fun v => ![(rationalInProof_10 : ℚ) / x, -rationalInProof_9 / y, rationalInProof_10 / (x + 1), -rationalInProof_9 / (y + 1)] (a v))
          (fun w => ![(rationalInProof_10 : ℚ) / x, -rationalInProof_9 / y, rationalInProof_10 / (x + 1), -rationalInProof_9 / (y + 1)] (b w)) := by
  obtain ⟨a, b, -, -, h⟩ := addEqLog_3 hn hx hy hR hAddEqC hdivImpl evalPderiv_4
  exact ⟨a, b, h⟩
end Corollaries.Integral
