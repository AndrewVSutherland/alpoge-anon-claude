module
public import P.SzpiroConjecture.DiscriminantVolumes.ComputableMaxCondition

public section

namespace Corollaries.ConductorCountBounds

open AbcStatement

private lemma natAbsPos {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : negCubicDiscr A B ≠ 0) :
    0 < (natAbsInProof_7 A B).1 ∧ 0 < (natAbsInProof_7 A B).2 ∧
      (natAbsInProof_7 A B).1.Coprime (natAbsInProof_7 A B).2 := by
  have hg0 : 0 < gcdNatAbs A B := Nat.gcd_pos_of_pos_right _ (by positivity)
  have toIntegerInProof : (4 * A ^ 3).natAbs = 4 * A.natAbs ^ 3 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have hsq : (27 * B ^ 2).natAbs = 27 * B.natAbs ^ 2 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have hu : corollariesInProof_55 A B * gcdNatAbs A B = 4 * A ^ 3 :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (toIntegerInProof ▸ Nat.gcd_dvd_left _ _))
  have hvImpl : corollariesInProof_58 A B * gcdNatAbs A B = 27 * B ^ 2 :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (hsq ▸ Nat.gcd_dvd_right _ _))
  have hw : corollariesInProof_70 A B * gcdNatAbs A B = negCubicDiscr A B := by
    rw [corollariesInProof_70, add_mul, hu, hvImpl, negCubicDiscr]
  have hu0 : corollariesInProof_55 A B ≠ 0 := left_ne_zero_of_mul (by rw [hu]; positivity)
  have hv0Impl : corollariesInProof_58 A B ≠ 0 := left_ne_zero_of_mul (by rw [hvImpl]; positivity)
  have hw0 : corollariesInProof_70 A B ≠ 0 := left_ne_zero_of_mul (by rw [hw]; exact hD)
  have hcop : IsCoprime (corollariesInProof_55 A B) (corollariesInProof_58 A B) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h := Int.gcd_mul_right (corollariesInProof_55 A B) (gcdNatAbs A B) (corollariesInProof_58 A B)
    rw [hu, hvImpl, Int.natAbs_natCast, Int.gcd_eq_natAbs, toIntegerInProof, hsq] at h
    exact (Nat.mul_eq_right hg0.ne').mp h.symm
  obtain ⟨x, y, hxy⟩ := hcop
  have hwu : IsCoprime (corollariesInProof_70 A B) (corollariesInProof_55 A B) :=
    ⟨y, x - y, by rw [corollariesInProof_70]; linear_combination hxy⟩
  have hvw : IsCoprime (corollariesInProof_58 A B) (corollariesInProof_70 A B) :=
    ⟨y - x, x, by rw [corollariesInProof_70]; linear_combination hxy⟩
  unfold natAbsInProof_7
  split_ifs
  · exact ⟨Int.natAbs_pos.mpr hu0, Int.natAbs_pos.mpr hv0Impl,
      Int.isCoprime_iff_nat_coprime.mp ⟨x, y, hxy⟩⟩
  · exact ⟨Int.natAbs_pos.mpr hw0, Int.natAbs_pos.mpr hu0, Int.isCoprime_iff_nat_coprime.mp hwu⟩
  · exact ⟨Int.natAbs_pos.mpr hv0Impl, Int.natAbs_pos.mpr hw0, Int.isCoprime_iff_nat_coprime.mp hvw⟩

private lemma natAbsPos_2 (hPR : PrimeConditionNaturalRadical) {K : ℕ → ℕ}
    (hH : CoprimeNaturalRadicalCondition_2 K) {X Z : ℝ} (hX : 1 ≤ X) (hZImpl : 1 ≤ Z) {s : ℕ} (hs : 1 ≤ s)
    {A B : ℤ} (hAB : PrimeConditionCondition X Z A B) (hst : gcdNatAbs_2 A B = s) :
    0 < (natAbsInProof_7 A B).1 ∧ 0 < (natAbsInProof_7 A B).2 ∧
      (natAbsInProof_7 A B).1.Coprime (natAbsInProof_7 A B).2 ∧
      (((natAbsInProof_7 A B).1 + (natAbsInProof_7 A B).2 : ℕ) : ℝ) ≤ maxInProof_48 K * X ^ 8 ∧
      (naturalRadical ((natAbsInProof_7 A B).1 * (natAbsInProof_7 A B).2 * ((natAbsInProof_7 A B).1 + (natAbsInProof_7 A B).2)) :
          ℝ) ≤
        (((natAbsInProof_7 A B).1 + (natAbsInProof_7 A B).2 : ℕ) : ℝ) *
          (corollariesInProof_10 * X * Z ^ (-(1 : ℝ) / 6) / s) := by
  obtain ⟨hred, hA, hB, hD, hN, hHZ⟩ := hAB
  obtain ⟨ha, hb, hab⟩ := natAbsPos hA hB hD
  obtain ⟨h1, h2⟩ := hPR A B hred hA hB hD
  rw [hst] at h1
  set a := (natAbsInProof_7 A B).1
  set b := (natAbsInProof_7 A B).2
  have hCLeH : ((a + b : ℕ) : ℝ) ≤ 31 * (integralExistsLift A B : ℝ) := by exact_mod_cast h2
  set r : ℝ := (naturalRadical (a * b * (a + b)) : ℝ)
  set c : ℝ := ((a + b : ℕ) : ℝ) with submoduleInProof_696
  set H : ℝ := (integralExistsLift A B : ℝ)
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hc : 0 < c := by rw [submoduleInProof_696]; exact_mod_cast Nat.add_pos_left ha b
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hR : (1 : ℝ) ≤ corollariesInProof_10 := by unfold corollariesInProof_10; norm_num
  have key : r * s ≤ corollariesInProof_10 * X * c * H ^ (-(1 : ℝ) / 6) := by
    calc r * s ≤ corollariesInProof_10 * natAbsPrimeFactors_2 A B * c * H ^ (-(1 : ℝ) / 6) := h1
      _ ≤ corollariesInProof_10 * X * c * H ^ (-(1 : ℝ) / 6) := by gcongr
  have hIsCoprimeIffNatCoprime : 0 < c / 31 := by positivity
  have hPowIdentity_945 : H ^ (-(1 : ℝ) / 6) ≤ (c / 31) ^ (-(1 : ℝ) / 6) :=
    Real.rpow_le_rpow_of_nonpos hIsCoprimeIffNatCoprime (by linarith) (by norm_num)
  have hPowEqLeTrans_6 : c * (c / 31) ^ (-(1 : ℝ) / 6) ≤ 31 * c ^ ((5 : ℝ) / 6) := by
    calc c * (c / 31) ^ (-(1 : ℝ) / 6)
        = 31 * ((c / 31) ^ (1 : ℝ) * (c / 31) ^ (-(1 : ℝ) / 6)) := by rw [Real.rpow_one]; ring
      _ = 31 * (c / 31) ^ ((5 : ℝ) / 6) := by rw [← Real.rpow_add hIsCoprimeIffNatCoprime]; norm_num
      _ ≤ 31 * c ^ ((5 : ℝ) / 6) := by gcongr; linarith
  have hL : r ≤ 31 * corollariesInProof_10 * X * c ^ ((5 : ℝ) / 6) := by
    calc r ≤ r * s := le_mul_of_one_le_right hr hs'
      _ ≤ corollariesInProof_10 * X * c * H ^ (-(1 : ℝ) / 6) := key
      _ ≤ corollariesInProof_10 * X * (c * (c / 31) ^ (-(1 : ℝ) / 6)) := by
          rw [mul_assoc _ c]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPowIdentity_945 hc.le) (by positivity)
      _ ≤ corollariesInProof_10 * X * (31 * c ^ ((5 : ℝ) / 6)) := by gcongr
      _ = 31 * corollariesInProof_10 * X * c ^ ((5 : ℝ) / 6) := by ring
  have hL1Impl : (1 : ℝ) ≤ 31 * corollariesInProof_10 * X := by nlinarith
  refine ⟨ha, hb, hab, ?_, ?_⟩
  · calc c ≤ (K 34 : ℝ) ^ 7 * (31 * corollariesInProof_10 * X) ^ 8 := hH _ hL1Impl a b ha hb hab hL
      _ = ((K 34 ^ 7 * (31 * corollariesInProof_10) ^ 8 : ℕ) : ℝ) * X ^ 8 := by push_cast; ring
      _ ≤ maxInProof_48 K * X ^ 8 := by
          gcongr
          unfold maxInProof_48
          exact_mod_cast le_max_right _ _
  · rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    calc r * s ≤ corollariesInProof_10 * X * c * H ^ (-(1 : ℝ) / 6) := key
      _ ≤ corollariesInProof_10 * X * c * Z ^ (-(1 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hHZ (by norm_num))
            (by positivity)
      _ = c * (corollariesInProof_10 * X * Z ^ (-(1 : ℝ) / 6)) := by ring

private lemma maxBound_172 {K : ℕ → ℕ} (hK : NumberFieldFinrankCondition_22 K) (m : ℕ) {X₁ Y : ℝ}
    (hX₁ : 1 ≤ X₁) (hY : 0 < Y) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : ((a + b : ℕ) : ℝ) ≤ X₁) (hr : (naturalRadical (a * b * (a + b)) : ℝ) ≤ ((a + b : ℕ) : ℝ) * Y) :
    max 1 Y ≤ max 1 (K m : ℝ) * X₁ ^ (1 / ((m : ℝ) + 1)) * Y := by
  set d : ℝ := 1 / ((m : ℝ) + 1)
  have hd : 0 ≤ d := by positivity
  have hDerivativeIdentity_3 : 1 ≤ X₁ ^ d := Real.one_le_rpow hX₁ hd
  have hM : 1 ≤ max 1 (K m : ℝ) := le_max_left _ _
  rcases le_total 1 Y with h | h
  · rw [max_eq_right h]
    calc Y = 1 * 1 * Y := by ring
      _ ≤ max 1 (K m : ℝ) * X₁ ^ d * Y := by gcongr
  rw [max_eq_left h]
  set c : ℝ := ((a + b : ℕ) : ℝ) with submoduleInProof_696
  have hc0 : 0 < c := by rw [submoduleInProof_696]; exact_mod_cast Nat.add_pos_left ha b
  have habc : c ≤ K m * (naturalRadical (a * b * (a + b)) : ℝ) ^ (1 + d) := hK m a b (a + b) ha hb hab rfl
  have h1 : (naturalRadical (a * b * (a + b)) : ℝ) ^ (1 + d) ≤ (c * Y) ^ (1 + d) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hr (by positivity)
  have h2 : (c * Y) ^ (1 + d) = c * c ^ d * Y ^ (1 + d) := by
    rw [Real.mul_rpow hc0.le hY.le, Real.rpow_add hc0, Real.rpow_one]
  have h3 : Y ^ (1 + d) ≤ Y := by
    calc Y ^ (1 + d) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hY h (by linarith)
      _ = Y := Real.rpow_one Y
  have h4 : c ^ d ≤ X₁ ^ d := Real.rpow_le_rpow hc0.le hc hd
  have hExpBound_11 : (K m : ℝ) ≤ max 1 (K m : ℝ) := le_max_right _ _
  refine le_of_mul_le_mul_left ?_ hc0
  calc c * 1 = c := mul_one c
    _ ≤ K m * (naturalRadical (a * b * (a + b)) : ℝ) ^ (1 + d) := habc
    _ ≤ max 1 (K m : ℝ) * (c * c ^ d * Y ^ (1 + d)) := by rw [← h2]; gcongr
    _ ≤ max 1 (K m : ℝ) * (c * X₁ ^ d * Y) := by gcongr
    _ = c * (max 1 (K m : ℝ) * X₁ ^ d * Y) := by ring

private lemma primeFactorsLePow_5 (hO : PrimeFactorsCardCondition) (m : ℕ) {X₁ : ℝ} (hX₁ : 1 ≤ X₁)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : ((a + b : ℕ) : ℝ) ≤ X₁) :
    6 * (2 : ℝ) ^ (6 * a * b * (a + b)).primeFactors.card ≤
      36 * arithmeticExplicitInequalities_3 m * X₁ ^ (3 * (1 / ((m : ℝ) + 1))) := by
  set d : ℝ := 1 / ((m : ℝ) + 1)
  have hd0Impl : 0 ≤ d := by positivity
  have hd1Impl : d ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hN : 1 ≤ 6 * a * b * (a + b) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hNBound_5 : ((6 * a * b * (a + b) : ℕ) : ℝ) ≤ 6 * ((a + b : ℕ) : ℝ) ^ 3 := by
    have hab : a * b ≤ (a + b) ^ 2 := by nlinarith
    have : 6 * a * b * (a + b) ≤ 6 * (a + b) ^ 3 := by
      calc 6 * a * b * (a + b) = 6 * (a * b) * (a + b) := by ring
        _ ≤ 6 * (a + b) ^ 2 * (a + b) := by gcongr
        _ = 6 * (a + b) ^ 3 := by ring
    exact_mod_cast this
  have hc0 : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) := Nat.cast_nonneg _
  have h6Impl : (6 : ℝ) ^ d ≤ 6 := by
    calc (6 : ℝ) ^ d ≤ 6 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hd1Impl
      _ = 6 := Real.rpow_one 6
  have hpowImpl : (((a + b : ℕ) : ℝ) ^ 3) ^ d ≤ (X₁ ^ 3) ^ d :=
    Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ hc0 hc 3) hd0Impl
  have varsX : X₁ ^ (3 * d) = (X₁ ^ 3) ^ d := by
    rw [Real.rpow_mul (by linarith), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc 6 * (2 : ℝ) ^ (6 * a * b * (a + b)).primeFactors.card
      ≤ 6 * (arithmeticExplicitInequalities_3 m * ((6 * a * b * (a + b) : ℕ) : ℝ) ^ d) := by gcongr; exact hO m _ hN
    _ ≤ 6 * (arithmeticExplicitInequalities_3 m * (6 * ((a + b : ℕ) : ℝ) ^ 3) ^ d) := by gcongr
    _ = 6 * arithmeticExplicitInequalities_3 m * (6 ^ d * (((a + b : ℕ) : ℝ) ^ 3) ^ d) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
    _ ≤ 6 * arithmeticExplicitInequalities_3 m * (6 * (X₁ ^ 3) ^ d) := by gcongr
    _ = 36 * arithmeticExplicitInequalities_3 m * X₁ ^ (3 * d) := by rw [varsX]; ring

theorem maxUnfold_3 : CorollariesCondition_208 := by
  intro hPR hF hO K C hK hH hC n X Z hX hZImpl s hs S hS
  set d : ℝ := 1 / (((80 * n + 79 : ℕ) : ℝ) + 1) with hd
  set X₁ : ℝ := maxInProof_48 K * X ^ 8 with hX₁
  set Y : ℝ := corollariesInProof_10 * X * Z ^ (-(1 : ℝ) / 6) / s with hY
  have hA1 : (2 : ℝ) ≤ maxInProof_48 K := by
    unfold maxInProof_48; exact_mod_cast le_max_left _ _
  have hByIdentity_377 : 2 ≤ X₁ := by
    calc (2 : ℝ) = 2 * 1 := by ring
      _ ≤ maxInProof_48 K * X ^       8 := mul_le_mul hA1 (one_le_pow₀ hX) zero_le_one (by positivity)
  have hY0Impl : 0 < Y := by
    have : (0 : ℝ) < corollariesInProof_10 := by unfold corollariesInProof_10; positivity
    have : (0 : ℝ) < s := by exact_mod_cast hs
    have : (0 : ℝ) < Z := by linarith
    have : (0 : ℝ) < X := by linarith
    positivity
  set T := S.image fun q : ℤ × ℤ ↦ natAbsInProof_7 q.1 q.2 with hSubmatrixSucc
  have hT : ∀ t ∈ T, 0 < t.1 ∧ 0 < t.2 ∧ t.1.Coprime t.2 ∧ ((t.1 + t.2 : ℕ) : ℝ) ≤ X₁ ∧
      (naturalRadical (t.1 * t.2 * (t.1 + t.2)) : ℝ) ≤ ((t.1 + t.2 : ℕ) : ℝ) * Y := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    exact natAbsPos_2 hPR hH hX hZImpl hs (hS q hq).1 (hS q hq).2
  rcases S.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (by linarith) _)) (Nat.cast_nonneg _)
  have hMaxEqMaxLe_5 : max 1 Y ≤ max 1 (K (80 * n + 79) : ℝ) * X₁ ^ d * Y := by
    obtain ⟨ha, hb, hab, hc, hr⟩ := hT _ (Finset.mem_image_of_mem _ hq₀)
    exact maxBound_172 hK _ (by linarith) hY0Impl ha hb hab hc hr
  have hcell : (T.card : ℝ) ≤ C (80 * n + 79) * max 1 Y * X₁ ^ d := by
    refine hC _ X₁ (max 1 Y) hByIdentity_377 (le_max_left _ _) T fun t ht ↦ ?_
    obtain ⟨ha, hb, hab, hc, hr⟩ := hT t ht
    exact ⟨ha, hb, hab, hc, hr.trans (by gcongr; exact le_max_right _ _)⟩
  have hSLeUniv : ∀ t ∈ T, ((S.filter fun q ↦ natAbsInProof_7 q.1 q.2 = t).card : ℝ) ≤
      36 * arithmeticExplicitInequalities_3 (80 * n + 79) * X₁ ^ (3 * d) := by
    intro t ht
    obtain ⟨ha, hb, -, hc, -⟩ := hT t ht
    have h := hF t.1 t.2 s (S.filter fun q ↦ natAbsInProof_7 q.1 q.2 = t) fun q hq ↦ by
      rw [Finset.mem_filter] at hq
      obtain ⟨⟨hred, hA, hB, hD, -, -⟩, htsImpl⟩ := hS q hq.1
      exact ⟨hred, hA, hB, hD, hq.2, htsImpl⟩
    calc ((S.filter fun q ↦ natAbsInProof_7 q.1 q.2 = t).card : ℝ)
        ≤ 6 * (2 : ℝ) ^ (6 * t.1 * t.2 * (t.1 + t.2)).primeFactors.card := by exact_mod_cast h
      _ ≤ _ := primeFactorsLePow_5 hO _ (by linarith) ha hb hc
  have hcard : (S.card : ℝ) ≤ T.card * (36 * arithmeticExplicitInequalities_3 (80 * n + 79) * X₁ ^ (3 * d)) := by
    calc (S.card : ℝ) = ∑ t ∈ T, ((S.filter fun q ↦ natAbsInProof_7 q.1 q.2 = t).card : ℝ) := by
          exact_mod_cast Finset.card_eq_sum_card_image (fun q : ℤ × ℤ ↦ natAbsInProof_7 q.1 q.2) S
      _ ≤ ∑ _t ∈ T, (36 * arithmeticExplicitInequalities_3 (80 * n + 79) * X₁ ^ (3 * d)) := Finset.sum_le_sum hSLeUniv
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hMulNonnegIdentity_22 : 0 < X₁ := by linarith
  have hm : ((80 * n + 79 : ℕ) : ℝ) + 1 = 80 * ((n : ℝ) + 1) := by push_cast; ring
  have lamInProof_92 : X₁ ^ (5 * d) ≤ maxInProof_48 K * X ^ (1 / (2 * ((n : ℝ) + 1))) := by
    have hPowEqHiter : 5 * d ≤ 1 := by
      rw [hd, hm, mul_one_div, div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [hX₁, Real.mul_rpow (by linarith) (by positivity)]
    refine mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by linarith)
    · calc (maxInProof_48 K : ℝ) ^ (5 * d) ≤ (maxInProof_48 K : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hPowEqHiter
        _ = maxInProof_48 K := Real.rpow_one _
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), hd, hm]
      congr 1
      field_simp
      norm_num
  have hF0 : 0 ≤ 36 * (arithmeticExplicitInequalities_3 (80 * n + 79) : ℝ) * X₁ ^ (3 * d) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.rpow_nonneg hMulNonnegIdentity_22.le _)
  have hLogBound_84 : (T.card : ℝ) ≤ C (80 * n + 79) * (max 1 (K (80 * n + 79) : ℝ) * X₁ ^ d * Y) *
      X₁ ^ d :=
    hcell.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMaxEqMaxLe_5 (Nat.cast_nonneg _))
      (Real.rpow_nonneg hMulNonnegIdentity_22.le _))
  calc (S.card : ℝ) ≤ T.card * (36 * arithmeticExplicitInequalities_3 (80 * n + 79) * X₁ ^ (3 * d)) := hcard
    _ ≤ C (80 * n + 79) * (max 1 (K (80 * n + 79) : ℝ) * X₁ ^ d * Y) * X₁ ^ d *
          (36 * arithmeticExplicitInequalities_3 (80 * n + 79) * X₁ ^ (3 * d)) := mul_le_mul_of_nonneg_right hLogBound_84 hF0
    _ = 36 * arithmeticExplicitInequalities_3 (80 * n + 79) * C (80 * n + 79) * max 1 (K (80 * n + 79) : ℝ) * Y *
          X₁ ^ (5 * d) := by
        rw [show 5 * d = d + d + 3 * d by ring, Real.rpow_add hMulNonnegIdentity_22, Real.rpow_add hMulNonnegIdentity_22]
        ring
    _ ≤ 36 * arithmeticExplicitInequalities_3 (80 * n + 79) * C (80 * n + 79) * max 1 (K (80 * n + 79) : ℝ) * Y *
          (maxInProof_48 K * X ^ (1 / (2 * ((n : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left lamInProof_92 <| mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (zero_le_one.trans (le_max_left _ _))) hY0Impl.le
    _ = maxInProof_39 K C n * X ^ (1 + 1 / (2 * ((n : ℝ) + 1))) * Z ^ (-(1 : ℝ) / 6) / s := by
        rw [Real.rpow_add (by linarith), Real.rpow_one, hY]
        unfold maxInProof_39
        push_cast
        ring

end Corollaries.ConductorCountBounds
