module
public import P.EffectiveFunctionFields.IntegralPointCorollaries.CorollariesIntegralCondition

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic.V AbcStatement Corollaries.Curves

def corollariesIntegral_4 {R : Type} [Field R] (a x y : R) : Fin 5 → R :=
  ![x, y, (3 * x ^ 2 + a) / 2, x + 1, y + 1]

def corollariesIntegral_3 {R : Type} [Field R] (a x y : R) : Fin 5 → R :=
  ![1 / x, (3 * x ^ 2 + a) / (2 * y ^ 2), 6 * x / (3 * x ^ 2 + a), 1 / (x + 1), (3 * x ^ 2 + a) / (2 * y * (y + 1))]

variable {F : Type} [Field F] [NumberField F] {a b x y : F}

private lemma powBoundInProof_1175 (w : AbsoluteValue F ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hdy : 3 * x ^ 2 + a ≠ 0) :
    ∃ e, w (y / x) ≤ w (y * corollariesIntegral_3 a x y e) ∧
      w ((3 * x ^ 2 + a) / 2 / y) ≤ w (y * corollariesIntegral_3 a x y e) ∧
      w (3 * x * y / ((3 * x ^ 2 + a) / 2)) ≤ w (y * corollariesIntegral_3 a x y e) := by
  have h0 : y * corollariesIntegral_3 a x y 0 = y / x := by simp [corollariesIntegral_3, div_eq_mul_inv]
  have h1 : y * corollariesIntegral_3 a x y 1 = (3 * x ^ 2 + a) / 2 / y := by
    simp only [corollariesIntegral_3, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
  have h2 : y * corollariesIntegral_3 a x y 2 = 3 * x * y / ((3 * x ^ 2 + a) / 2) := by
    simp only [corollariesIntegral_3, Matrix.cons_val]
    field_simp
    ring
  obtain ⟨e, he⟩ : ∃ e, w (y * corollariesIntegral_3 a x y e) = max (w (y / x))
      (max (w ((3 * x ^ 2 + a) / 2 / y)) (w (3 * x * y / ((3 * x ^ 2 + a) / 2)))) := by
    rcases max_choice (w (y / x)) (max (w ((3 * x ^ 2 + a) / 2 / y)) (w (3 * x * y / ((3 * x ^ 2 + a) / 2))))
      with h | h
    · exact ⟨0, by rw [h0, h]⟩
    · rcases max_choice (w ((3 * x ^ 2 + a) / 2 / y)) (w (3 * x * y / ((3 * x ^ 2 + a) / 2))) with h' | h'
      · exact ⟨1, by rw [h1, h, h']⟩
      · exact ⟨2, by rw [h2, h, h']⟩
  exact ⟨e, he ▸ le_max_left _ _, he ▸ (le_max_left _ _).trans (le_max_right _ _),
    he ▸ (le_max_right _ _).trans (le_max_right _ _)⟩

private lemma oneBound_173 (w : FinitePlace F) : w (3 : F) ≤ 1 := by
  have h2 : w (2 : F) ≤ 1 := by
    rw [show (2 : F) = 1 + 1 by norm_num]
    exact (w.add_le 1 1).trans (by simp)
  rw [show (3 : F) = 2 + 1 by norm_num]
  exact (w.add_le 2 1).trans (by simp [h2])

theorem powBoundInProof_854 (hloc : CharZeroAbsoluteValueCondition) (v : InfinitePlace F)
    (hPolynomialMembership : y ^ 2 = x ^ 3 + a * x + b) (hx : x ≠ 0) (hy : y ≠ 0) (hdy : 3 * x ^ 2 + a ≠ 0) :
    ∃ e, ∀ i, v (![x ^ 6, a ^ 3, b ^ 2] i) ≤ v (y * corollariesIntegral_3 a x y e) ^ 12 := by
  obtain ⟨e, h1, h2, h3⟩ := powBoundInProof_1175 v.1 hx hy hdy
  obtain ⟨⟨hX, -⟩, ⟨hA, -⟩, ⟨hB, -⟩⟩ := (hloc F v.1 a b x y hPolynomialMembership hx hy hdy).1 _ h1 h2 h3
  refine ⟨e, fun i => ?_⟩
  simp only [← InfinitePlace.coe_apply] at hX hA hB
  set μ := v (y * corollariesIntegral_3 a x y e)
  have hμ : 0 ≤ μ := apply_nonneg _ _
  have hMapNatCastIdentity : v (3 : F) = 3 := by simpa using v.map_natCast 3
  have memComplSingletonIff_3 : v (27 : F) = 27 := by simpa using v.map_natCast 27
  rw [map_mul, hMapNatCastIdentity] at hX hA
  rw [map_mul, memComplSingletonIff_3] at hB
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hX hA hB
  have hx0 := apply_nonneg v x
  have ha0 := apply_nonneg v a
  have hb0Impl := apply_nonneg v b
  fin_cases i
  · have h : v x ≤ μ ^ 2 := by nlinarith
    simpa [map_pow, ← pow_mul] using pow_le_pow_left₀ hx0 h 6
  · have h : v a ≤ μ ^ 4 := by nlinarith
    simpa [map_pow, ← pow_mul] using pow_le_pow_left₀ ha0 h 3
  · have h : v b ≤ μ ^ 6 := by nlinarith [pow_nonneg hμ 6]
    simpa [map_pow, ← pow_mul] using pow_le_pow_left₀ hb0Impl h 2

theorem powBoundInProof_633 (hloc : CharZeroAbsoluteValueCondition) (w : FinitePlace F)
    (hPolynomialMembership : y ^ 2 = x ^ 3 + a * x + b) (hx : x ≠ 0) (hy : y ≠ 0) (hdy : 3 * x ^ 2 + a ≠ 0) :
    ∃ e, ∀ i, w 3 ^ 6 * w (![x ^ 6, a ^ 3, b ^ 2] i) ≤ w (y * corollariesIntegral_3 a x y e) ^ 12 := by
  obtain ⟨e, h1, h2, h3⟩ := powBoundInProof_1175 w.1 hx hy hdy
  have hna : IsNonarchimedean w.1 := fun s t => w.add_le s t
  obtain ⟨⟨-, hX⟩, ⟨-, hA⟩, ⟨-, hB⟩⟩ := (hloc F w.1 a b x y hPolynomialMembership hx hy hdy).1 _ h1 h2 h3
  replace hX : w 3 * w x ≤ w (y * corollariesIntegral_3 a x y e) ^ 2 := by
    simpa [← FinitePlace.coe_apply, map_mul] using hX hna
  replace hA : w 3 * w a ≤ w (y * corollariesIntegral_3 a x y e) ^ 4 := by
    simpa [← FinitePlace.coe_apply, map_mul] using hA hna
  replace hB : w 3 ^ 3 * w b ≤ w (y * corollariesIntegral_3 a x y e) ^ 6 := by
    have memComplSingletonIff_3 : w (27 : F) = w 3 ^ 3 := by rw [← map_pow]; norm_num
    simpa [← FinitePlace.coe_apply, map_mul, memComplSingletonIff_3] using hB hna
  refine ⟨e, fun i => ?_⟩
  set μ := w (y * corollariesIntegral_3 a x y e)
  have hPowBound_74 := apply_nonneg w (3 : F)
  have h31 := oneBound_173 w
  fin_cases i
  · have := pow_le_pow_left₀ (mul_nonneg hPowBound_74 (apply_nonneg w x)) hX 6
    simpa [map_pow, mul_pow, ← pow_mul] using this
  · have := pow_le_pow_left₀ (mul_nonneg hPowBound_74 (apply_nonneg w a)) hA 3
    have famCondition_2 : w 3 ^ 3 ≤ 1 := pow_le_one₀ hPowBound_74 h31
    have key : w 3 ^ 6 * w a ^ 3 ≤ (w 3 * w a) ^ 3 := by
      rw [mul_pow, show w 3 ^ 6 = w 3 ^ 3 * w 3 ^ 3 by ring, mul_assoc]
      exact mul_le_of_le_one_left (by positivity) famCondition_2
    simpa [map_pow, ← pow_mul] using key.trans this
  · have := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hPowBound_74 3) (apply_nonneg w b)) hB 2
    simpa [map_pow, mul_pow, ← pow_mul] using this

theorem mulIdentity_522 (hloc : CharZeroAbsoluteValueCondition) (w : FinitePlace F) (h6Impl : w 6 = 1) (ha : w a ≤ 1)
    (hb : w b ≤ 1) (hxw : w x ≤ 1) (hΔ : w (4 * a ^ 3 + 27 * b ^ 2) = 1) (hPolynomialMembership : y ^ 2 = x ^ 3 + a * x + b)
    (hx : x ≠ 0) (hy : y ≠ 0) (hdy : 3 * x ^ 2 + a ≠ 0) :
    ∃ e, w (corollariesIntegral_4 a x y e) = 1 ∧ w (y * corollariesIntegral_3 a x y e) = 1 := by
  have hna : IsNonarchimedean w.1 := fun s t => w.add_le s t
  rcases (hloc F w.1 a b x y hPolynomialMembership hx hy hdy).2 hna h6Impl ha hb hxw hΔ with ⟨hy1, hx1 | hx1⟩ | ⟨hd1Impl, hy1⟩
  · change w y = 1 at hy1
    change w x = 1 at hx1
    refine ⟨0, by simpa [corollariesIntegral_4] using hx1, ?_⟩
    simp [corollariesIntegral_3, map_mul, hx1, hy1]
  · change w y = 1 at hy1
    change w (x + 1) = 1 at hx1
    refine ⟨3, by simpa [corollariesIntegral_4] using hx1, ?_⟩
    simp [corollariesIntegral_3, map_mul, hx1, hy1]
  · change w ((3 * x ^ 2 + a) / 2) = 1 at hd1Impl
    change w (y + 1) = 1 at hy1
    have hCoeffIdentity_8 : y + 1 ≠ 0 := by
      intro h
      rw [h, map_zero] at hy1
      exact zero_ne_one hy1
    refine ⟨4, by simpa [corollariesIntegral_4] using hy1, ?_⟩
    have heq : y * corollariesIntegral_3 a x y 4 = (3 * x ^ 2 + a) / 2 / (y + 1) := by
      simp only [corollariesIntegral_3, Matrix.cons_val]
      field_simp
    rw [heq, map_div₀, hd1Impl, hy1, div_one]

end Corollaries.Integral
