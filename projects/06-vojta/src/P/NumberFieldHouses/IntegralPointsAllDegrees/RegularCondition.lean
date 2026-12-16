import P.NumberFieldHouses.IntegralPointsAllDegrees.SiegelCondition

noncomputable section
namespace Arithmetic.IntegralPoints
open NumberField Polynomial IntermediateField Module
open PlaneModel (AlgebraicNumbers)

namespace RegularCondition_4
variable {F : Type} [Field F] [NumberField F]

theorem addLeLog_2 (x y : F) : AbcStatement.ht (x + y) ≤ 1 + AbcStatement.ht x + AbcStatement.ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [totalWeight_eq_finrank F] at h
  have h2 : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F :=
    mul_le_of_le_one_right hd.le (by linarith [Real.log_two_lt_d9])
  unfold AbcStatement.ht
  rw [add_assoc, ← add_div, add_div' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

theorem mulLeAdd_2 (x y : F) : AbcStatement.ht (x * y) ≤ AbcStatement.ht x + AbcStatement.ht y := by
  unfold AbcStatement.ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem logBound_10 (e : ℕ) : AbcStatement.ht (e : F) ≤ Real.log e := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sum_le (K := F) (Finset.range e) fun _ => 1
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    mul_zero, add_zero, totalWeight_eq_finrank F] at h
  unfold AbcStatement.ht
  rw [div_le_iff₀ hd, mul_comm]
  exact h

theorem abcStatementLeLog {n : ℤ} (hn : n ≠ 0) : AbcStatement.ht (n : F) ≤ Real.log (max 1 (house (n : ℚ))) := by
  have h : AbcStatement.ht (n : F) = AbcStatement.ht (n.natAbs : F) := by
    rcases Int.natAbs_eq n with h | h
    · conv_lhs => rw [h, Int.cast_natCast]
    · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast]
      unfold AbcStatement.ht
      rw [Height.logHeight₁_neg]
  rw [h, house_intCast]
  refine (logBound_10 _).trans (Real.log_le_log (by exact_mod_cast Int.natAbs_pos.2 hn) (le_max_of_le_right ?_))
  rw [Nat.cast_natAbs]

theorem powLeLog_10 {X Y : ℝ} (hX : 2 ≤ X) (hY : 1 ≤ Y) :
    2 * (X ^ 20 * Y) + 2 * X ^ 3 + X + 2 + 3 * (X ^ 150 * (X ^ 20 * (X ^ 20 * Y + 1) + 1)) ≤ X ^ 200 * Y := by
  have h1 : 1 ≤ X := by linarith
  have finrankEqSubmodule : ∀ i : ℕ, i ≤ 190 → X ^ i ≤ X ^ 190 * Y := fun i hi =>
    (pow_le_pow_right₀ h1 hi).trans (le_mul_of_one_le_right (by positivity) hY)
  have a : X ^ 20 * Y ≤ X ^ 190 * Y := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by norm_num)) (by linarith)
  have b : 2 ^ 10 * (X ^ 190 * Y) ≤ X ^ 10 * (X ^ 190 * Y) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hX 10) (by positivity)
  have c : X ^ 150 * (X ^ 20 * (X ^ 20 * Y + 1) + 1) = X ^ 190 * Y + X ^ 170 + X ^ 150 := by ring
  have d : X ^ 200 * Y = X ^ 10 * (X ^ 190 * Y) := by ring
  have e := finrankEqSubmodule 1 (by norm_num)
  rw [pow_one] at e
  rw [c, d]
  linarith [finrankEqSubmodule 3 (by norm_num), finrankEqSubmodule 170 (by norm_num), finrankEqSubmodule 150 (by norm_num)]

end RegularCondition_4

open RegularCondition_4 in
theorem regularCondition_9 : RegularCondition_4 := by
  intro hS hF hP δ H f Ω _ _ x y hf hgen hg
  obtain ⟨M, C₀, κ, a₀, hκ, ha₀, heightLeFinrank, ht, hM, coeffInProof_52, -⟩ := hS δ ℚ (algebraMap ℚ AlgebraicNumbers)
    (MvPolynomial.map (Int.castRingHom ℚ) f) H Ω x y
    ((Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hf.1)
    (fun m => by
      rw [MvPolynomial.coeff_map]
      exact ((SiegelCondition_3.abcStatementIffPow _ H).2 (hf.2 m)).trans
        (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])))
    (by rwa [MvPolynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom AlgebraicNumbers)])
  obtain ⟨M', C₁, b, hb, ht', hM', hflatImpl⟩ := hF δ _ M Ω C₀ _ hM coeffInProof_52
  obtain ⟨E, _, _, i, A, B, Q, u, hu, hQ, hIdealEqBy_14, e₁, e₂⟩ := hP δ _ M' Ω C₁ _ hM' hflatImpl hg
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (a₀ : ℚ) = n := ⟨Rat.ringOfIntegersEquiv a₀, (Rat.ringOfIntegersEquiv_apply_coe a₀).symm⟩
  have hn0Impl : n ≠ 0 := fun h => ha₀ (RingOfIntegers.coe_eq_zero_iff.1 (hn.trans (by rw [h, Int.cast_zero])))
  simp only [finrank_self, Nat.cast_one, mul_one] at heightLeFinrank hIdealEqBy_14
  rw [hn] at heightLeFinrank e₂
  rw [map_intCast, map_intCast] at e₂
  have hb0Impl : C₀.t - b ≠ 0 := fun h => C₀.transcendental (by
    rw [sub_eq_zero.1 h]; exact isAlgebraic_natCast b)
  have e₀ : (x - κ * y - b) * C₁.t = 1 := by rw [ht', ← ht]; exact mul_inv_cancel₀ hb0Impl
  have hA0Impl : A ≠ 0 := fun h => by
    rw [h, Polynomial.map_zero, map_zero, mul_eq_zero, ht', inv_eq_zero] at e₁
    have alg : IsAlgebraic AlgebraicNumbers u := ⟨Q.map i, (Polynomial.map_ne_zero_iff i.injective).2 hQ, e₁.resolve_left hb0Impl⟩
    have := isAlgebraic_adjoin_simple alg.isIntegral
    exact hgen.2.1 (IntermediateField.isAlgebraic_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (R := AlgebraicNumbers) (⟨x, hu ▸ mem_top⟩ : AlgebraicNumbers⟮u⟯)))
  generalize hX : (δ : ℝ) + 2 = Z at heightLeFinrank hIdealEqBy_14 ⊢
  generalize hY : (H : ℝ) + 1 = Y at heightLeFinrank hIdealEqBy_14 ⊢
  obtain ⟨dA, sAImpl⟩ := hIdealEqBy_14 A (by simp)
  obtain ⟨dBImpl, sBImpl⟩ := hIdealEqBy_14 B (by simp)
  obtain ⟨matrixLog_2, sQ⟩ := hIdealEqBy_14 Q (by simp)
  have hδ : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hZ2 : 2 ≤ Z := by linarith
  have hHahnSeriesIdentity : 1 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) H]
  have num := powLeLog_10 hZ2 hHahnSeriesIdentity
  have isUnitEqMul := (abcStatementLeLog (F := E) hn0Impl).trans heightLeFinrank
  have constantCoeffEqAdd : AbcStatement.ht (b : E) ≤ 2 * Z ^ 3 := by
    have h₁ : (b : ℝ) ≤ 2 * (δ : ℝ) ^ 3 := by exact_mod_cast hb
    have h₂ : (δ : ℝ) ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ hδ (by linarith) 3
    linarith [logBound_10 (F := E) b, Real.log_le_self (Nat.cast_nonneg (α := ℝ) b)]
  have hSqSqrtIdentity : AbcStatement.ht (κ : E) ≤ Z := by
    have h₁ : (κ : ℝ) ≤ δ := by exact_mod_cast hκ
    linarith [logBound_10 (F := E) κ, Real.log_le_self (Nat.cast_nonneg (α := ℝ) κ)]
  have p₁ : (0 : ℝ) ≤ Z ^ 20 * Y := by positivity
  have p₂ : (0 : ℝ) ≤ Z ^ 3 := by positivity
  have p₃ : (0 : ℝ) ≤ Z ^ 150 * (Z ^ 20 * (Z ^ 20 * Y + 1) + 1) := by
    positivity
  refine ⟨E, inferInstance, inferInstance, i, C ((n : E) * b) * A + C (n : E) * Q + C (κ : E) * B, B, C (n : E) * A, u,
    hu, mul_ne_zero (C_ne_zero.2 (Int.cast_ne_zero.2 hn0Impl)) hA0Impl, fun P hP => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · refine ⟨natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans dA)
        ((natDegree_C_mul_le _ _).trans matrixLog_2)) ((natDegree_C_mul_le _ _).trans dBImpl), fun k => ?_⟩
      rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul]
      linarith [addLeLog_2 ((n : E) * b * A.coeff k + n * Q.coeff k) (κ * B.coeff k),
        addLeLog_2 ((n : E) * b * A.coeff k) (n * Q.coeff k), mulLeAdd_2 ((n : E) * b) (A.coeff k),
        mulLeAdd_2 (n : E) b, mulLeAdd_2 (n : E) (Q.coeff k), mulLeAdd_2 (κ : E) (B.coeff k), sAImpl k, sBImpl k, sQ k]
    · exact ⟨dBImpl, fun k => by linarith [sBImpl k]⟩
    · refine ⟨(natDegree_C_mul_le _ _).trans dA, fun k => ?_⟩
      rw [coeff_C_mul]
      linarith [mulLeAdd_2 (n : E) (A.coeff k), sAImpl k]
  · simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_add, map_mul, aeval_C, map_intCast, map_natCast,
      Polynomial.map_intCast, Polynomial.map_natCast]
    rw [← e₁, ← e₂]
    linear_combination ((n : Ω) * aeval u (Q.map i)) * e₀
  · simp only [Polynomial.map_mul, map_C, map_mul, aeval_C, map_intCast, Polynomial.map_intCast]
    rw [← e₁, ← e₂]
    ring

end Arithmetic.IntegralPoints
