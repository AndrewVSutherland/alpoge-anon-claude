module
public import P.DiophantineApplications.PolynomialValueRadicals.CastRingHomSeparableCondition
public import P.DiophantineApplications.PolynomialValueRadicals.QualitativeNaturalAbcCondition

@[expose] public section

noncomputable section

namespace Corollaries

open Polynomial AbcStatement

def IsCoprimePrimeConditionCondition (B : ℕ) : Prop :=
  ∀ a r : ℤ, r ≠ 0 → IsCoprime a r → (∀ k : ℕ, k < 5 → a + k * r ≠ 0 ∧ IsPowerful (a + k * r)) →
    |a| ≤ (B : ℤ) ∧ |r| ≤ (B : ℤ)

def corollariesInProof_128 (K : ℕ → ℕ → ℕ → ℕ) : ℕ := (5 ^ 5 * K 5 50 3 ^ 2) ^ 2

private lemma primeCondition_16 {x y : ℤ} (hx : IsPowerful x) (hy : IsPowerful y) : IsPowerful (x * y) := by
  intro p hp hd
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
  · exact (hx p hp h).mul_right y
  · exact (hy p hp h).mul_left x

private lemma oneLeAbcStatement (m : ℕ) : 1 ≤ naturalRadical m :=
  Finset.one_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le

private lemma naturalRadicalLeN {m : ℕ} (hm : m ≠ 0) : naturalRadical m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

private lemma naturalRadicalBound (m n : ℕ) : naturalRadical (m * n) ≤ naturalRadical m * naturalRadical n := by
  have hm1 := oneLeAbcStatement m
  have hn1 := oneLeAbcStatement n
  have h0 : naturalRadical 0 = 1 := by simp [naturalRadical]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_mul, h0, one_mul]
    exact hn1
  rcases eq_or_ne n 0 with rfl | hn
  · rw [mul_zero, h0, mul_one]
    exact hm1
  unfold naturalRadical
  rw [Nat.primeFactors_mul hm hn, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)

private lemma naturalRadicalLeNatAbs {x : ℤ} (hx0 : x ≠ 0) (hx : IsPowerful x) : naturalRadical x.natAbs ^ 2 ≤ x.natAbs := by
  have hn : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx0
  unfold naturalRadical
  rw [← Finset.prod_pow]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_le_prod fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd : (p : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  have h2 : p ^ 2 ∣ x.natAbs := Int.natCast_dvd.mp (by exact_mod_cast hx p hpr hd)
  exact (hpr.pow_dvd_iff_le_factorization hn).mp h2

private lemma natDegreeIdentity_6 (f : ℤ[X]) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    (rangeNatDegree f a b : ℚ) = (b : ℚ) ^ f.natDegree * (f.map (Int.castRingHom ℚ)).eval ((a : ℚ) / b) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [eval_eq_sum_range, natDegree_map_eq_of_injective (RingHom.injective_int _), Finset.mul_sum, rangeNatDegree]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, eq_intCast, div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hi, pow_add]
  field_simp

private def rangeInProof_97 : ℤ[X] := ∏ i ∈ Finset.range 5, (X + C (i : ℤ))

private lemma rangeIdentity_321 : rangeInProof_97.natDegree = 5 := by
  rw [rangeInProof_97, natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C _]
  rw [Finset.sum_congr rfl fun (i : ℕ) _ => natDegree_X_add_C (i : ℤ)]
  simp

private lemma rangeCastRingHom_2 : (rangeInProof_97.map (Int.castRingHom ℚ)).Separable := by
  have h : rangeInProof_97.map (Int.castRingHom ℚ) = ∏ i ∈ Finset.range 5, (X - C (-(i : ℚ))) := by
    simp [rangeInProof_97, Polynomial.map_prod, sub_eq_add_neg]
  rw [h, separable_prod_X_sub_C_iff']
  intro i _ j _ hij
  exact_mod_cast neg_inj.mp hij

private lemma rangeEqAdd_24 (x : ℚ) :
    (rangeInProof_97.map (Int.castRingHom ℚ)).eval x = x * (x + 1) * (x + 2) * (x + 3) * (x + 4) := by
  simp [rangeInProof_97, Finset.prod_range_succ]

private lemma rangeEqAdd_13 (a : ℤ) {r : ℤ} (hr : r ≠ 0) :
    rangeNatDegree rangeInProof_97 a r = a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) := by
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  have h := natDegreeIdentity_6 rangeInProof_97 a hr
  rw [rangeIdentity_321, rangeEqAdd_24] at h
  have h' : (rangeNatDegree rangeInProof_97 a r : ℚ) =
      ((a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) : ℤ) : ℚ) := by
    rw [h]
    push_cast
    field_simp
  exact_mod_cast h'

private lemma rangeEqPow_25 : rangeInProof_97 =
    X ^ 5 + C 10 * X ^ 4 + C 35 * X ^ 3 + C 50 * X ^ 2 + C 24 * X ^ 1 := by
  simp only [rangeInProof_97, Finset.prod_range_succ, Finset.prod_range_zero, map_ofNat, map_natCast]
  push_cast
  ring

private lemma rangeBound_74 (i : ℕ) : |rangeInProof_97.coeff i| ≤ (50 : ℕ) := by
  rw [rangeEqPow_25]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow]
  split_ifs <;> first | omega | norm_num

private lemma maxLeRange_7 {K : ℝ}
    (hMulDistinct_2 : ∀ a b : ℤ, IsCoprime a b → b * rangeNatDegree rangeInProof_97 a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((rangeInProof_97.natDegree : ℝ) - 1 - 1 / (((3 : ℕ) : ℝ) + 1)) ≤
        K * (naturalRadical (b * rangeNatDegree rangeInProof_97 a b).natAbs : ℝ))
    {a r : ℤ} (hr : r ≠ 0) (hcoImpl : IsCoprime a r)
    (hk : ∀ k : ℕ, k < 5 → a + k * r ≠ 0 ∧ IsPowerful (a + k * r)) :
    max |(a : ℝ)| |(r : ℝ)| ≤ (5 ^ 5 * K ^ 2) ^ 2 := by
  obtain ⟨h0, p0⟩ : a ≠ 0 ∧ IsPowerful a := by simpa using hk 0 (by norm_num)
  obtain ⟨h1, p1⟩ : a + r ≠ 0 ∧ IsPowerful (a + r) := by simpa using hk 1 (by norm_num)
  obtain ⟨h2, p2⟩ : a + 2 * r ≠ 0 ∧ IsPowerful (a + 2 * r) := by simpa using hk 2 (by norm_num)
  obtain ⟨h3, p3Impl⟩ : a + 3 * r ≠ 0 ∧ IsPowerful (a + 3 * r) := by simpa using hk 3 (by norm_num)
  obtain ⟨h4, primrecGtPair⟩ : a + 4 * r ≠ 0 ∧ IsPowerful (a + 4 * r) := by simpa using hk 4 (by norm_num)
  set M : ℤ := a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) with hM
  have hM0Impl : M ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3) h4
  have hMp : IsPowerful M :=
    primeCondition_16 (primeCondition_16 (primeCondition_16 (primeCondition_16 p0 p1) p2) p3Impl) primrecGtPair
  have hNeInProof : r * rangeNatDegree rangeInProof_97 a r ≠ 0 := by
    rw [rangeEqAdd_13 a hr]
    exact mul_ne_zero hr hM0Impl
  have hlowImpl := hMulDistinct_2 a r hcoImpl hNeInProof
  rw [rangeEqAdd_13 a hr, rangeIdentity_321] at hlowImpl
  have hNaturalRadicalEqBy : naturalRadical (r * M).natAbs ^ 2 ≤ r.natAbs ^ 2 * M.natAbs := by
    rw [Int.natAbs_mul]
    calc naturalRadical (r.natAbs * M.natAbs) ^ 2 ≤ (r.natAbs * naturalRadical M.natAbs) ^ 2 :=
          Nat.pow_le_pow_left ((naturalRadicalBound _ _).trans
            (Nat.mul_le_mul_right _ (naturalRadicalLeN (Int.natAbs_ne_zero.mpr hr)))) 2
      _ = r.natAbs ^ 2 * naturalRadical M.natAbs ^ 2 := mul_pow _ _ _
      _ ≤ r.natAbs ^ 2 * M.natAbs := Nat.mul_le_mul_left _ (naturalRadicalLeNatAbs hM0Impl hMp)
  set H : ℝ := max |(a : ℝ)| |(r : ℝ)| with hH
  set R : ℝ := (naturalRadical (r * M).natAbs : ℝ) with hSubmoduleConditionEqMaxSubmodule
  have hUniqueFactorizationMonoid : |(r : ℝ)| ≤ H := le_max_right _ _
  have haHImpl : |(a : ℝ)| ≤ H := le_max_left _ _
  have expInProof_149 : 1 ≤ H := by
    have : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr
    linarith
  have hH0 : 0 < H := by linarith
  have htermImpl : ∀ k : ℝ, 0 ≤ k → k ≤ 4 → |(a : ℝ) + k * r| ≤ 5 * H := by
    intro k hk0Impl hPowLeT_2
    calc |(a : ℝ) + k * r| ≤ |(a : ℝ)| + |k * (r : ℝ)| := abs_add_le _ _
      _ = |(a : ℝ)| + k * |(r : ℝ)| := by rw [abs_mul, abs_of_nonneg hk0Impl]
      _ ≤ H + 4 * H := by nlinarith [abs_nonneg (r : ℝ)]
      _ = 5 * H := by ring
  have infinitePlaceInProof_45 : |(M : ℝ)| ≤ (5 * H) ^ 5 := by
    have e : |(M : ℝ)| = |(a : ℝ) + 0 * r| * |(a : ℝ) + 1 * r| * |(a : ℝ) + 2 * r| *
        |(a : ℝ) + 3 * r| * |(a : ℝ) + 4 * r| := by
      simp only [hM]; push_cast; simp [abs_mul]
    rw [e, pow_succ, pow_succ, pow_succ, pow_succ, pow_one]
    gcongr <;> exact htermImpl _ (by norm_num) (by norm_num)
  have hR2Impl : R ^ 2 ≤ 5 ^ 5 * H ^ 7 := by
    have hc : (R ^ 2 : ℝ) ≤ (r.natAbs : ℝ) ^ 2 * (M.natAbs : ℝ) := by
      simp only [hSubmoduleConditionEqMaxSubmodule]; exact_mod_cast hNaturalRadicalEqBy
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at hc
    calc R ^ 2 ≤ |(r : ℝ)| ^ 2 * |(M : ℝ)| := hc
      _ ≤ H ^ 2 * (5 * H) ^ 5 := by gcongr
      _ = 5 ^ 5 * H ^ 7 := by ring
  have hexpImpl : ((5 : ℕ) : ℝ) - 1 - 1 / (((3 : ℕ) : ℝ) + 1) = 15 / 4 := by norm_num
  rw [hexpImpl] at hlowImpl
  have hsq : (H ^ (15 / 4 : ℝ)) ^ 2 = H ^ 7 * Real.sqrt H := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast H 7,
      ← Real.rpow_add hH0]
    norm_num
  have hR0Impl : 0 ≤ R := Nat.cast_nonneg _
  have hRangeOrderOf : H ^ 7 * Real.sqrt H ≤ H ^ 7 * (5 ^ 5 * K ^ 2) := by
    have hE : 0 ≤ H ^ (15 / 4 : ℝ) := by positivity
    calc H ^ 7 * Real.sqrt H = (H ^ (15 / 4 : ℝ)) ^ 2 := hsq.symm
      _ ≤ (K * R) ^ 2 := pow_le_pow_left₀ hE hlowImpl 2
      _ = K ^ 2 * R ^ 2 := mul_pow _ _ _
      _ ≤ K ^ 2 * (5 ^ 5 * H ^ 7) := mul_le_mul_of_nonneg_left hR2Impl (sq_nonneg K)
      _ = H ^ 7 * (5 ^ 5 * K ^ 2) := by ring
  have hs : Real.sqrt H ≤ 5 ^ 5 * K ^ 2 := le_of_mul_le_mul_left hRangeOrderOf (by positivity)
  calc H = Real.sqrt H ^ 2 := (Real.sq_sqrt hH0.le).symm
    _ ≤ (5 ^ 5 * K ^ 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2

theorem rangeNatDegree_13 {K : ℕ → ℕ → ℕ → ℕ} (h : CastRingHomSeparableCondition_3 K) :
    IsCoprimePrimeConditionCondition (corollariesInProof_128 K) := by
  intro a r hr hcoImpl hk
  have hB := maxLeRange_7 (K := (K rangeInProof_97.natDegree 50 3 : ℝ))
    (fun a b hab hNeInProof => h rangeInProof_97 rangeCastRingHom_2 50 3 rangeBound_74 a b hab hNeInProof)
    hr hcoImpl hk
  rw [rangeIdentity_321] at hB
  have hC : ((corollariesInProof_128 K : ℤ) : ℝ) = (5 ^ 5 * (K 5 50 3 : ℝ) ^ 2) ^ 2 := by
    simp [corollariesInProof_128]
    norm_num
  have ha : (|a| : ℝ) ≤ ((corollariesInProof_128 K : ℤ) : ℝ) := by
    rw [hC]; exact (le_max_left _ _).trans hB
  have hr' : (|r| : ℝ) ≤ ((corollariesInProof_128 K : ℤ) : ℝ) := by
    rw [hC]; exact (le_max_right _ _).trans hB
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hr'⟩

theorem finiteIccProd_3 {B : ℕ} (h : IsCoprimePrimeConditionCondition B) : IsCoprimePrimeConditionCondition_2 := by
  refine ((Set.finite_Icc (-(B : ℤ)) B).prod (Set.finite_Icc (-(B : ℤ)) B)).subset ?_
  rintro ⟨a, r⟩ ⟨hr, hcoImpl, hk⟩
  obtain ⟨ha, hr'⟩ := h a r hr hcoImpl hk
  exact ⟨abs_le.mp ha, abs_le.mp hr'⟩

end Corollaries
