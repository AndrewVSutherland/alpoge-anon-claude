module
public import P.ResidueBoxFamilies.BoxSideParameters.SideN2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2

theorem sideBound_4 : ∀ (C cp ϑ A₁ a : ℝ), ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), SideAddBoundMGeSideData C cp ϑ A₁ a x η n m L side →
    1 ≤ algebraMapNeZero a x * zilberPinkHeightsIdentity A₁ x * matrixEqN C A₁ a x * n2Impl C A₁ a x ∧
      ((algebraMapNeZero a x * zilberPinkHeightsIdentity A₁ x * matrixEqN C A₁ a x * n2Impl C A₁ a x : ℕ) : ℝ) ≤ x ^ depInProof_5 C A₁ a := by
  intro C cp ϑ A₁ a
  refine ⟨2, ?_⟩
  intro x hx η n m L side h
  have hC : 1 ≤ C := h.hOneLeC
  have hA : 20 ≤ A₁ := h.hLe_31
  have hxpos : 0 < x := by linarith
  have hx0 : 0 ≤ x := hxpos.le
  have hx1 : 1 ≤ x := by linarith
  set b := hasDerivAtGtAeval a with hcposInProof_3
  set K := kkImpl C A₁ with derivInProof_4
  have hb : 6 ≤ b := by
    simp only [hcposInProof_3, hasDerivAtGtAeval]
    linarith [le_max_right a 4]
  have hByIdentity_587 : 30 ≤ K := by
    simp only [derivInProof_4, kkImpl]
    omega
  have hKr : (30 : ℝ) ≤ K := by exact_mod_cast hByIdentity_587
  set s := C * b * (K : ℝ) ^ 3 with hs_defImpl
  have subgroupInProof_124 : (27000 : ℝ) ≤ (K : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 30) hKr 3
    norm_num at this
    linarith
  have hPowEqPowLePowRight_135 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hValueEqZero_18 : 25 * b ≤ b * (K : ℝ) ^ 3 := by nlinarith
  have hs1 : b * 25 ≤ s := by
    have : b * (K : ℝ) ^ 3 ≤ C * (b * (K : ℝ) ^ 3) := le_mul_of_one_le_left (by positivity) hC
    rw [hs_defImpl]
    nlinarith
  have hs2Impl : b * K * K * C ≤ s := by
    calc b * K * K * C = (C * b) * (K : ℝ) ^ 2 := by ring
      _ ≤ (C * b) * (K : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hPowEqPowLePowRight_135 (by positivity)
      _ = s := by rw [hs_defImpl]
  have hs0 : 0 ≤ s := by rw [hs_defImpl]; positivity
  set w := x ^ s with algebraMapInProof_188
  have hw1 : 1 ≤ w := Real.one_le_rpow hx1 hs0
  have hw0 : 0 ≤ w := by linarith
  set v := (x ^ A₁) ^ 2 with gramSchmidtNormedInProof_2
  have hv1 : 1 ≤ v := one_le_pow₀ (Real.one_le_rpow hx1 (by linarith))
  have hv0Impl : 0 ≤ v := by linarith
  have e1 : artinLSeries_33 a x ^ 25 = x ^ (b * ((25 : ℕ) : ℝ)) := by
    simp only [artinLSeries_33, ← hcposInProof_3]
    rw [Real.rpow_mul_natCast hx0]
  have e3Impl : aevalDistinct_6 C A₁ a x = x ^ (b * (K : ℝ) * (K : ℝ)) := by
    simp only [aevalDistinct_6, artinLSeries_22, artinLSeries_33, ← hcposInProof_3, ← derivInProof_4]
    rw [Real.rpow_mul_natCast hx0, Real.rpow_mul_natCast hx0]
  have e4 : aevalDistinct_8 C A₁ a x = x ^ (b * (K : ℝ) * (K : ℝ) * ((30 * K : ℕ) : ℝ)) := by
    rw [show aevalDistinct_8 C A₁ a x = aevalDistinct_6 C A₁ a x ^ (30 * K) from rfl, e3Impl, ← Real.rpow_mul_natCast hx0]
  have hZeroLtIffIdentity_3 : 0 < aevalDistinct_6 C A₁ a x := by rw [e3Impl]; exact Real.rpow_pos_of_pos hxpos _
  have hRpowPosOfPosIdentity : 0 < aevalDistinct_8 C A₁ a x := by rw [e4]; exact Real.rpow_pos_of_pos hxpos _
  have hAevalDistinctEqRpowMul : aevalDistinct_6 C A₁ a x ^ C = x ^ (b * K * K * C) := by rw [e3Impl, ← Real.rpow_mul hx0]
  have hAevalDistinctEqPow : aevalDistinct_6 C A₁ a x ^ (25 * C) = x ^ (b * K * K * C * ((25 : ℕ) : ℝ)) := by
    rw [e3Impl, ← Real.rpow_mul hx0]
    congr 1
    push_cast
    ring
  have hAevalDistinctEqPow_2 : aevalDistinct_8 C A₁ a x ^ C = w ^ 30 := by
    rw [e4, ← Real.rpow_mul hx0, algebraMapInProof_188, ← Real.rpow_mul_natCast hx0]
    congr 1
    rw [hs_defImpl]
    push_cast
    ring
  have h3C : aevalDistinct_6 C A₁ a x ^ C ≤ w := by
    rw [hAevalDistinctEqRpowMul, algebraMapInProof_188]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hs2Impl
  have hAevalDistinctEqRpowNonneg : 0 ≤ aevalDistinct_6 C A₁ a x ^ C := Real.rpow_nonneg hZeroLtIffIdentity_3.le _
  have hn0Impl : (algebraMapNeZero a x : ℝ) ≤ 2 * w := by
    have hy0 : 0 ≤ artinLSeries_33 a x ^ 25 := by rw [e1]; positivity
    have hc := Nat.ceil_lt_add_one hy0
    have hy : artinLSeries_33 a x ^ 25 ≤ w := by
      rw [e1, algebraMapInProof_188]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    simp only [algebraMapNeZero]
    linarith
  have realInProof_51 : (zilberPinkHeightsIdentity A₁ x : ℝ) ≤ 2 * v := by
    have e : (x ^ (-A₁))⁻¹ ^ 2 = v := by rw [gramSchmidtNormedInProof_2, Real.rpow_neg hx0, inv_inv]
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (x ^ (-A₁))⁻¹ ^ 2 by positivity)
    simp only [zilberPinkHeightsIdentity]
    rw [e] at hc ⊢
    linarith
  have hn1 : (matrixEqN C A₁ a x : ℝ) ≤ 2 * w ^ 25 := by
    have hy0 : 0 ≤ aevalDistinct_6 C A₁ a x ^ (25 * C) := Real.rpow_nonneg hZeroLtIffIdentity_3.le _
    have hc := Nat.ceil_lt_add_one hy0
    have hy : aevalDistinct_6 C A₁ a x ^ (25 * C) ≤ w ^ 25 := by
      rw [hAevalDistinctEqPow, algebraMapInProof_188, ← Real.rpow_mul_natCast hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; nlinarith)
    have hPowEqOneLePow_102 : 1 ≤ w ^ 25 := one_le_pow₀ hw1
    simp only [matrixEqN]
    linarith
  have hLeTransIdentity_3 : (0 : ℝ) ≤ matrixEqN C A₁ a x := Nat.cast_nonneg _
  have hn2 : (n2Impl C A₁ a x : ℝ) ≤ 442 * w ^ 60 := by
    have hB0 : 0 ≤ 10 * (aevalDistinct_6 C A₁ a x ^ C * matrixEqN C A₁ a x) + aevalDistinct_8 C A₁ a x ^ C := by
      have := Real.rpow_nonneg hRpowPosOfPosIdentity.le C
      positivity
    have hB : 10 * (aevalDistinct_6 C A₁ a x ^ C * matrixEqN C A₁ a x) + aevalDistinct_8 C A₁ a x ^ C ≤ 21 * w ^ 30 := by
      have h1 : aevalDistinct_6 C A₁ a x ^ C * matrixEqN C A₁ a x ≤ w * (2 * w ^ 25) := mul_le_mul h3C hn1 hLeTransIdentity_3 hw0
      have h2 : w ^ 26 ≤ w ^ 30 := pow_le_pow_right₀ hw1 (by norm_num)
      have e : w * (2 * w ^ 25) = 2 * w ^ 26 := by ring
      rw [hAevalDistinctEqPow_2]
      linarith
    have hsq : (10 * (aevalDistinct_6 C A₁ a x ^ C * matrixEqN C A₁ a x) + aevalDistinct_8 C A₁ a x ^ C) ^ 2 ≤ 441 * w ^ 60 := by
      calc (10 * (aevalDistinct_6 C A₁ a x ^ C * matrixEqN C A₁ a x) + aevalDistinct_8 C A₁ a x ^ C) ^ 2 ≤ (21 * w ^ 30) ^ 2 :=
            pow_le_pow_left₀ hB0 hB 2
        _ = 441 * w ^ 60 := by ring
    have hc := Nat.ceil_lt_add_one (sq_nonneg (10 * (aevalDistinct_6 C A₁ a x ^ C * matrixEqN C A₁ a x) + aevalDistinct_8 C A₁ a x ^ C))
    have hZeroLeOneIdentity_2 : 1 ≤ w ^ 60 := one_le_pow₀ hw1
    simp only [n2Impl]
    linarith
  have hpos : ∀ y : ℝ, 0 < y → 0 < ⌈y⌉₊ := fun y hy => Nat.ceil_pos.2 hy
  refine ⟨?_, ?_⟩
  · have p0 : 0 < algebraMapNeZero a x := hpos _ (by rw [e1]; exact Real.rpow_pos_of_pos hxpos _)
    have p1 : 0 < zilberPinkHeightsIdentity A₁ x := hpos _ (by have := Real.rpow_pos_of_pos hxpos (-A₁); positivity)
    have p2 : 0 < matrixEqN C A₁ a x := hpos _ (Real.rpow_pos_of_pos hZeroLtIffIdentity_3 _)
    have p3Impl : 0 < n2Impl C A₁ a x := hpos _ (by
      have := Real.rpow_pos_of_pos hRpowPosOfPosIdentity C
      have := Real.rpow_nonneg hZeroLtIffIdentity_3.le C
      positivity)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p0 p1) p2) p3Impl
  · have ePImpl : x ^ depInProof_5 C A₁ a = w ^ 200 * v * x ^ 20 := by
      have e : depInProof_5 C A₁ a = s * ((200 : ℕ) : ℝ) + A₁ * ((2 : ℕ) : ℝ) + 1 * ((20 : ℕ) : ℝ) := by
        simp only [depInProof_5, ← hcposInProof_3, ← derivInProof_4]
        rw [hs_defImpl]
        push_cast
        ring
      rw [e, Real.rpow_add hxpos, Real.rpow_add hxpos, Real.rpow_mul_natCast hx0, Real.rpow_mul_natCast hx0,
        Real.rpow_mul_natCast hx0, Real.rpow_one]
    have hCastNonnegIdentity_27 : (0 : ℝ) ≤ algebraMapNeZero a x := Nat.cast_nonneg _
    have hk0Impl : (0 : ℝ) ≤ zilberPinkHeightsIdentity A₁ x := Nat.cast_nonneg _
    have hPowNePowNeZero_2 : (0 : ℝ) ≤ n2Impl C A₁ a x := Nat.cast_nonneg _
    push_cast
    calc (algebraMapNeZero a x : ℝ) * zilberPinkHeightsIdentity A₁ x * matrixEqN C A₁ a x * n2Impl C A₁ a x
        ≤ (2 * w) * (2 * v) * (2 * w ^ 25) * (442 * w ^ 60) := by
          apply mul_le_mul _ hn2 hPowNePowNeZero_2 (by positivity)
          apply mul_le_mul _ hn1 hLeTransIdentity_3 (by positivity)
          exact mul_le_mul hn0Impl realInProof_51 hk0Impl (by positivity)
      _ = 3536 * w ^ 86 * v := by ring
      _ ≤ x ^ 20 * w ^ 200 * v := by
          have h1 : w ^ 86 ≤ w ^ 200 := pow_le_pow_right₀ hw1 (by norm_num)
          have h2 : (3536 : ℝ) ≤ x ^ 20 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 20)
          exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by positivity) (by positivity)) hv0Impl
      _ = x ^ depInProof_5 C A₁ a := by rw [ePImpl]; ring

end ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2
