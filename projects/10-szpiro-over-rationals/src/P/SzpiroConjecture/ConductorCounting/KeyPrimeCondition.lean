module

public import P.SzpiroConjecture.ConductorCounting.CardConditionCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds Finset

private theorem valuePos_96 (A B : ℤ) : 0 < natAbsPrimeFactors_2 A B :=
  Finset.prod_pos fun p hp => by
    have hp0 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
    split_ifs <;> positivity

private theorem iccBound_20 (N : ℕ) : ∑ d ∈ Icc 1 N, ((d : ℝ) ^ 2)⁻¹ ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← add_sum_Ioc_eq_sum_Icc hN]
  have h := sum_Ioc_inv_sq_le_sub (α := ℝ) one_ne_zero hN
  have h0 : 0 ≤ ((N : ℝ))⁻¹ := by positivity
  simp only [Nat.cast_one, inv_one, one_pow] at h ⊢
  linarith

private theorem powBoundInProof_1285 {d c : ℝ} (hd : 1 ≤ d) (hc : 1 / 4 ≤ c) :
    d ^ 3 ≤ (d ^ 12) ^ c := by
  calc d ^ 3 = ((d ^ 3) ^ 4) ^ ((4 : ℕ)⁻¹ : ℝ) :=
        (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ (d ^ 12) ^ c := by
        rw [← pow_mul]
        exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hd) (by norm_num; linarith)

private theorem powLeMul_67 {d : ℝ} (hd : 1 ≤ d) :
    (36 * d) ^ ((1 : ℝ) / 36) ≤ 2 * d := by
  rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num),
    show (2 * d) ^ (36 : ℝ) = (2 * d) ^ 36 by exact_mod_cast Real.rpow_natCast (2 * d) 36,
    mul_pow]
  have : d ≤ d ^ 36 := le_self_pow₀ hd (by norm_num)
  nlinarith

private theorem cardLePow_72 {C₁ C₂ : ℕ → ℕ} (hind : PrimeConditionCardCondition_4 C₁ C₂) (n : ℕ)
    {X Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) {d : ℕ} (hd : 1 ≤ d) (F : Finset (ℤ × ℤ))
    (hF : ∀ q ∈ F, PrimeCondition q.1 q.2 ∧ negCubicDiscr q.1 q.2 ≠ 0 ∧
      (d : ℝ) ^ 12 * natAbsPrimeFactors_2 q.1 q.2 ≤ X ∧
      Y < 36 * (d : ℝ) * (natAbsInProof_6 q.1 q.2 : ℝ) ^ 3) :
    (F.card : ℝ) ≤ (corollariesInProof_21 n * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) +
      4 * (C₁ n + C₂ n) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36)) *
        ((d : ℝ) ^ 2)⁻¹ := by
  have hClosedBallMembership : 0 ≤ X := by linarith
  have hY0Impl : 0 < Y := by linarith
  have eqnsInProof_3 := Real.rpow_nonneg hClosedBallMembership ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1))
  rcases F.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · simp only [card_empty, Nat.cast_zero]
    have := Real.rpow_nonneg hClosedBallMembership ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1))
    have := Real.rpow_nonneg hY0Impl.le (-(1 : ℝ) / 36)
    positivity
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hPowEqDivLeDivOfNonnegLeft : (0 : ℝ) < (d : ℝ) ^ 12 := by positivity
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hX' : 1 ≤ X / (d : ℝ) ^ 12 := by
    have h1 : (1 : ℝ) ≤ natAbsPrimeFactors_2 q₀.1 q₀.2 := by
      exact_mod_cast valuePos_96 q₀.1 q₀.2
    rw [le_div_iff₀ hPowEqDivLeDivOfNonnegLeft]
    nlinarith [(hF q₀ hq₀).2.2.1]
  set v := (Y / (36 * d)) ^ ((1 : ℝ) / 36) with hvImpl
  have hv0Impl : 0 < v := by positivity
  have hPowEqMul_12 : v ^ 36 = Y / (36 * d) := by
    have := Real.rpow_inv_natCast_pow (x := Y / (36 * d)) (n := 36) (by positivity) (by norm_num)
    rw [hvImpl, one_div]
    exact_mod_cast this
  have hT : (v ^ 12) ^ (-(1 : ℝ) / 12) = v⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv0Impl.le]
    norm_num [Real.rpow_neg_one]
  have hSmulMemIdentity : v⁻¹ ≤ 2 * d * Y ^ (-(1 : ℝ) / 36) := by
    rw [hvImpl, ← Real.inv_rpow (by positivity), inv_div, Real.div_rpow (by positivity) hY0Impl.le,
      neg_div, Real.rpow_neg hY0Impl.le, div_eq_mul_inv]
    gcongr
    exact powLeMul_67 hd1Impl
  have hcard := hind n (X / (d : ℝ) ^ 12) (v ^ 12) hX' (by positivity) F fun q hq => by
    obtain ⟨hr, hD, hN, hJImpl⟩ := hF q hq
    refine ⟨hr, hD, by rw [le_div_iff₀ hPowEqDivLeDivOfNonnegLeft]; linarith, ?_⟩
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    rw [← pow_mul, hPowEqMul_12, div_lt_iff₀ (by positivity)]
    linarith
  have ha : (X / (d : ℝ) ^ 12) ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) ≤
      X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) / (d : ℝ) ^ 2 := by
    rw [Real.div_rpow hClosedBallMembership hPowEqDivLeDivOfNonnegLeft.le]
    refine div_le_div_of_nonneg_left (Real.rpow_nonneg hClosedBallMembership _) (by positivity) ?_
    exact (pow_le_pow_right₀ hd1Impl (by norm_num)).trans (powBoundInProof_1285 hd1Impl (by linarith))
  have hb : (X / (d : ℝ) ^ 12) ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) ≤
      X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) / (d : ℝ) ^ 3 := by
    rw [Real.div_rpow hClosedBallMembership hPowEqDivLeDivOfNonnegLeft.le]
    exact div_le_div_of_nonneg_left eqnsInProof_3 (by positivity) (powBoundInProof_1285 hd1Impl (by linarith))
  rw [hT] at hcard
  refine hcard.trans ?_
  calc _ ≤ corollariesInProof_21 n * (X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) / (d : ℝ) ^ 2) +
        2 * (C₁ n + C₂ n) * (X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) / (d : ℝ) ^ 3) *
          (2 * d * Y ^ (-(1 : ℝ) / 36)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hSmulMemIdentity (by positivity)
            (mul_nonneg (by positivity) (div_nonneg eqnsInProof_3 (by positivity))))
    _ = _ := by
        field_simp
        ring

theorem keyPrimeCondition : CardConditionCondition_20 := by
  intro hred C₁ C₂ hind f n X Y hY hYX S hS
  have hX : 1 ≤ X := hY.trans hYX
  have key : ∀ q ∈ S, ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧ q.1 = (d : ℤ) ^ 4 * A' ∧
      q.2 = (d : ℤ) ^ 6 * B' ∧ PrimeCondition A' B' ∧ negCubicDiscr A' B' ≠ 0 ∧
      (d : ℝ) ^ 12 * natAbsPrimeFactors_2 A' B' ≤ X ∧
      Y < 36 * (d : ℝ) * (natAbsInProof_6 A' B' : ℝ) ^ 3 := fun q hq => by
    obtain ⟨d, A', B', h1, h2, h3, h4, h5, h6Impl, h7, -⟩ := hred f X Y hX hY q.1 q.2 (hS q hq)
    exact ⟨d, A', B', h1, h2, h3, h4, h5, h6Impl, h7⟩
  choose! d A' B' hd hA hB hr hD hN hJImpl using key
  have hmaps : (S : Set (ℤ × ℤ)).MapsTo d (Icc 1 ⌊X⌋₊) := by
    intro q hq
    refine mem_Icc.2 ⟨hd q hq, Nat.le_floor ?_⟩
    have h1 : (1 : ℝ) ≤ natAbsPrimeFactors_2 (A' q) (B' q) := by
      exact_mod_cast valuePos_96 _ _
    have h2 : (d q : ℝ) ≤ (d q : ℝ) ^ 12 := le_self_pow₀ (by exact_mod_cast hd q hq) (by norm_num)
    nlinarith [hN q hq]
  set M := corollariesInProof_21 n * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) +
    4 * (C₁ n + C₂ n) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) with hM
  have hSLeUniv : ∀ e ∈ Icc 1 ⌊X⌋₊, ((S.filter fun q => d q = e).card : ℝ) ≤ M * ((e : ℝ) ^ 2)⁻¹ := by
    intro e he
    have hinj : Set.InjOn (fun q => (A' q, B' q)) (S.filter fun q => d q = e) := by
      intro q hq r hr hqr
      rw [mem_coe, mem_filter] at hq hr
      simp only [Prod.mk.injEq] at hqr
      exact Prod.ext (by rw [hA q hq.1, hA r hr.1, hq.2, hr.2, hqr.1])
        (by rw [hB q hq.1, hB r hr.1, hq.2, hr.2, hqr.2])
    rw [← card_image_of_injOn hinj]
    refine cardLePow_72 hind n hX hY (mem_Icc.1 he).1 _ ?_
    simp only [mem_image, mem_filter]
    rintro _ ⟨q, ⟨hq, rfl⟩, rfl⟩
    exact ⟨hr q hq, hD q hq, hN q hq, hJImpl q hq⟩
  have hClosedBallMembership : 0 ≤ X := by linarith
  have hM0Impl : 0 ≤ M := by
    have := Real.rpow_nonneg hClosedBallMembership ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1))
    have := Real.rpow_nonneg hClosedBallMembership ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1))
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Y) (-(1 : ℝ) / 36)
    positivity
  have hab : X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) ≤
      X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) := by
    calc _ ≤ X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1) + -(1 : ℝ) / 36) :=
          Real.rpow_le_rpow_of_exponent_le hX (by linarith)
      _ = X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * X ^ (-(1 : ℝ) / 36) :=
          Real.rpow_add (by linarith) _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith) hYX (by norm_num)) (Real.rpow_nonneg hClosedBallMembership _)
  calc (S.card : ℝ) = ∑ e ∈ Icc 1 ⌊X⌋₊, ((S.filter fun q => d q = e).card : ℝ) := by
        rw [card_eq_sum_card_fiberwise hmaps]
        push_cast
        rfl
    _ ≤ ∑ e ∈ Icc 1 ⌊X⌋₊, M * ((e : ℝ) ^ 2)⁻¹ := sum_le_sum hSLeUniv
    _ = M * ∑ e ∈ Icc 1 ⌊X⌋₊, ((e : ℝ) ^ 2)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ M * 2 := mul_le_mul_of_nonneg_left (iccBound_20 _) hM0Impl
    _ ≤ _ := by
        rw [hM, corollariesInProof_73]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg (α := ℝ) (corollariesInProof_21 n))]

end Corollaries.ConductorCount
