module

public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition2

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds

private theorem notPadicIntNormNatCastEqOneIff {p : ℕ} (hPBound : 5 ≤ p) : ¬ (p : ℤ) ∣ 4 := fun h => by
  have h4 : p ∣ 4 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) h4
  omega

private theorem notLeOfDvdDvdOfDvdPow {p : ℕ} (hp : p.Prime) (hPBound : 5 ≤ p) : ¬ (p : ℤ) ∣ 27 :=
  fun h => by
    have memComplSingletonIff_3 : p ∣ 3 ^ 3 := by norm_num; exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow memComplSingletonIff_3)
    omega

private theorem powDivisibility_77 {p : ℕ} (hp : p.Prime) {c A : ℤ} (hc : ¬ (p : ℤ) ∣ c)
    {a e : ℕ} (ha : (p : ℤ) ^ a ∣ A) (ha' : ¬ (p : ℤ) ^ (a + 1) ∣ A) :
    ¬ (p : ℤ) ^ (e * a + 1) ∣ c * A ^ e := by
  obtain ⟨A', rfl⟩ := ha
  have hA' : ¬ (p : ℤ) ∣ A' := fun h => ha' (by rw [pow_succ]; exact mul_dvd_mul_left _ h)
  have realInProof_45 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [show c * ((p : ℤ) ^ a * A') ^ e = (p : ℤ) ^ (e * a) * (c * A' ^ e) by
      rw [mul_pow, pow_mul']; ring,
    pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))]
  intro h
  rcases realInProof_45.dvd_mul.mp h with h | h
  · exact hc h
  · exact hA' (realInProof_45.dvd_of_dvd_pow h)

private theorem loLePow (q X : ℤ) {lo c : ℕ} (hlo : lo ≤ c) (h : q ^ lo ∣ X) :
    ∃ a, lo ≤ a ∧ a ≤ c ∧ ∀ i ≤ c, (q ^ i ∣ X ↔ i ≤ a) :=
  ⟨Nat.findGreatest (fun i => q ^ i ∣ X) c, Nat.le_findGreatest hlo h, Nat.findGreatest_le c,
    fun _ hi => ⟨fun hi' => Nat.le_findGreatest hi hi',
      fun hia => (pow_dvd_pow q hia).trans (Nat.findGreatest_spec (P := fun i => q ^ i ∣ X) hlo h)⟩⟩

private theorem valueEqZero_1468 {p k : ℕ} {A B : ℤ} (hk : 9 ≤ k) :
    corollariesConductorCount_7 p A B k = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

private theorem addIdentity_803 {p e : ℕ} {A B : ℤ} (he : 2 ≤ e) :
    (corollariesInProof_19 p e A B : ℝ) = corollariesConductorCount (negCubicDiscr A B ≠ 0 ∧ CorollariesCondition_20 p A B ∧
      CorollariesConductorCountCondition p A B ∧ corollariesInProof_31 p A B + 2 = e) := by
  simp only [corollariesInProof_19, corollariesConductorCount, show e ≠ 0 by omega, show e ≠ 1 by omega, ite_false]
  split_ifs <;> simp

open Classical in
private theorem corollariesConductorCountEq (P : Prop) :
    corollariesConductorCount P = ((if P then 1 else 0 : ℤ) : ℝ) := by
  rw [corollariesConductorCount]
  split_ifs <;> simp

private theorem addIdentity_1017 {p : ℕ} {A B : ℤ} {a b : ℕ}
    (hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a) (hA2 : (p : ℤ) ^ 2 ∣ A ↔ 2 ≤ a) (hA3 : (p : ℤ) ^ 3 ∣ A ↔ 3 ≤ a)
    (frameInProof_4 : (p : ℤ) ^ 4 ∣ A ↔ 4 ≤ a) (hB2 : (p : ℤ) ^ 2 ∣ B ↔ 2 ≤ b)
    (frameInProof_3 : (p : ℤ) ^ 3 ∣ B ↔ 3 ≤ b) (frameInProof_8 : (p : ℤ) ^ 4 ∣ B ↔ 4 ≤ b)
    (hMap_12 : (p : ℤ) ^ 5 ∣ B ↔ 5 ≤ b) (integerInProof_24 : (p : ℤ) ^ 6 ∣ B ↔ 6 ≤ b)
    (hD : ∀ m, (p : ℤ) ^ m ∣ negCubicDiscr A B ↔ negCubicDiscr A B = 0 ∨ m ≤ padicValIntInProof_2 p A B)
    (hlowImpl : negCubicDiscr A B = 0 ∨ min (3 * a) (2 * b) ≤ padicValIntInProof_2 p A B)
    (hMulDistinct_7 : a < 4 → 3 * a < 2 * b → negCubicDiscr A B ≠ 0 ∧ padicValIntInProof_2 p A B ≤ 3 * a)
    (hLogIdentity_48 : b < 6 → 2 * b < 3 * a → negCubicDiscr A B ≠ 0 ∧ padicValIntInProof_2 p A B ≤ 2 * b)
    (ha4 : a ≤ 4) (hVAddEqB : b ≤ 6) {k : ℕ} (hk : 1 ≤ k) (hKBound_2 : k ≤ 8) :
    corollariesConductorCount (negCubicDiscr A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ padicValIntInProof_2 p A B ∧ padicValIntInProof_2 p A B + 1 = k + 2) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ padicValIntInProof_2 p A B = k + 2))) =
      corollariesConductorCount (CorollariesCondition_26 p (k + 1) A B) - corollariesConductorCount (CorollariesCondition_26 p (k + 2) A B) +
      (if 5 ≤ k then
        corollariesConductorCount (CorollariesCondition_35 p (k - 4) A B) - corollariesConductorCount (CorollariesCondition_35 p (k - 3) A B)
      else 0) + corollariesConductorCount_7 p A B k := by
  interval_cases k <;> interval_cases a <;> interval_cases b <;>
    simp only [corollariesConductorCount_7, CorollariesCondition_26, CorollariesCondition_35, CorollariesConductorCountCondition_2, corollariesConductorCountEq,
      pow_one, hA1, hA2, hA3, frameInProof_4, hB2, frameInProof_3, frameInProof_8, hMap_12, integerInProof_24, hD, Nat.reduceLeDiff, Nat.reduceAdd,
      Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, true_and, and_true, false_and,
      and_false, not_true_eq_false, not_false_eq_true, false_or, or_false, add_zero, sub_zero,
      ← Int.cast_sub, ← Int.cast_add, Int.cast_inj] <;>
    clear hA1 hA2 hA3 frameInProof_4 hB2 frameInProof_3 frameInProof_8 hMap_12 integerInProof_24 hD <;>
    generalize padicValIntInProof_2 p A B = v at * <;>
    generalize negCubicDiscr A B = D at * <;>
    (try split_ifs) <;> omega

private theorem addIdentity_685 {p : ℕ} {A B : ℤ} {a b : ℕ}
    (hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a) (hA2 : (p : ℤ) ^ 2 ∣ A ↔ 2 ≤ a) (hA3 : (p : ℤ) ^ 3 ∣ A ↔ 3 ≤ a)
    (frameInProof_3 : (p : ℤ) ^ 3 ∣ B ↔ 3 ≤ b)
    (hD : ∀ m, (p : ℤ) ^ m ∣ negCubicDiscr A B ↔ negCubicDiscr A B = 0 ∨ m ≤ padicValIntInProof_2 p A B)
    (hMulDistinct_7 : a < 4 → 3 * a < 2 * b → negCubicDiscr A B ≠ 0 ∧ padicValIntInProof_2 p A B ≤ 3 * a)
    (hLogIdentity_48 : b < 6 → 2 * b < 3 * a → negCubicDiscr A B ≠ 0 ∧ padicValIntInProof_2 p A B ≤ 2 * b)
    {k : ℕ} (hKBound_5 : 9 ≤ k) :
    corollariesConductorCount (negCubicDiscr A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ padicValIntInProof_2 p A B ∧ padicValIntInProof_2 p A B + 1 = k + 2) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ padicValIntInProof_2 p A B = k + 2))) =
      corollariesConductorCount (CorollariesCondition_26 p (k + 1) A B) - corollariesConductorCount (CorollariesCondition_26 p (k + 2) A B) +
      (if 5 ≤ k then
        corollariesConductorCount (CorollariesCondition_35 p (k - 4) A B) - corollariesConductorCount (CorollariesCondition_35 p (k - 3) A B)
      else 0) + corollariesConductorCount_7 p A B k := by
  simp only [valueEqZero_1468 hKBound_5, show 5 ≤ k by omega, ite_true, CorollariesCondition_26,
    CorollariesCondition_35, corollariesConductorCountEq, hA1, hA2, hA3, frameInProof_3, hD]
  simp only [add_zero, ← Int.cast_sub, ← Int.cast_add, Int.cast_inj]
  generalize padicValIntInProof_2 p A B = v at *
  generalize negCubicDiscr A B = D at *
  split_ifs <;> omega

theorem primeCondition_9 : PrimeCondition_27 := by
  intro p hp hPBound A B
  have := Fact.mk hp
  obtain ⟨a, -, ha4, hA⟩ := loLePow (p : ℤ) A (lo := 0) (c := 4) (by norm_num)
    (by simp)
  obtain ⟨b, -, hVAddEqB, hB⟩ := loLePow (p : ℤ) B (lo := 0) (c := 6) (by norm_num)
    (by simp)
  have hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a := by simpa using hA 1 (by norm_num)
  have hD : ∀ m, (p : ℤ) ^ m ∣ negCubicDiscr A B ↔ negCubicDiscr A B = 0 ∨ m ≤ padicValIntInProof_2 p A B :=
    fun m => padicValInt_dvd_iff m _
  have hD1 : (p : ℤ) ∣ negCubicDiscr A B ↔ negCubicDiscr A B = 0 ∨ 1 ≤ padicValIntInProof_2 p A B := by
    simpa using hD 1
  have toIntegerInProof : (p : ℤ) ^ (3 * a) ∣ 4 * A ^ 3 :=
    dvd_mul_of_dvd_right (by rw [pow_mul']; exact pow_dvd_pow_of_dvd ((hA a ha4).mpr le_rfl) 3) 4
  have hElimLogEqZeroLe : (p : ℤ) ^ (2 * b) ∣ 27 * B ^ 2 :=
    dvd_mul_of_dvd_right (by rw [pow_mul']; exact pow_dvd_pow_of_dvd ((hB b hVAddEqB).mpr le_rfl) 2) 27
  have hlowImpl : negCubicDiscr A B = 0 ∨ min (3 * a) (2 * b) ≤ padicValIntInProof_2 p A B :=
    (hD _).mp (dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans toIntegerInProof)
      ((pow_dvd_pow _ (min_le_right _ _)).trans hElimLogEqZeroLe))
  have hMulDistinct_7 : a < 4 → 3 * a < 2 * b → negCubicDiscr A B ≠ 0 ∧ padicValIntInProof_2 p A B ≤ 3 * a := by
    intro ha hab
    have h := powDivisibility_77 (e := 3) hp (notPadicIntNormNatCastEqOneIff hPBound) ((hA a ha4).mpr le_rfl)
      (by rw [hA (a + 1) (by omega)]; omega)
    rw [← dvd_add_left ((pow_dvd_pow _ (by omega : 3 * a + 1 ≤ 2 * b)).trans hElimLogEqZeroLe)] at h
    change ¬ _ ∣ negCubicDiscr A B at h
    rw [hD] at h
    push Not at h
    exact ⟨h.1, by omega⟩
  have hLogIdentity_48 : b < 6 → 2 * b < 3 * a → negCubicDiscr A B ≠ 0 ∧ padicValIntInProof_2 p A B ≤ 2 * b := by
    intro hb hab
    have h := powDivisibility_77 (e := 2) hp (notLeOfDvdDvdOfDvdPow hp hPBound)
      ((hB b hVAddEqB).mpr le_rfl) (by rw [hB (b + 1) (by omega)]; omega)
    rw [← dvd_add_right ((pow_dvd_pow _ (by omega : 2 * b + 1 ≤ 3 * a)).trans toIntegerInProof)] at h
    change ¬ _ ∣ negCubicDiscr A B at h
    rw [hD] at h
    push Not at h
    exact ⟨h.1, by omega⟩
  have hFalseOr : ¬ p < 5 := by omega
  have hA2 := hA 2 (by norm_num)
  have hA3 := hA 3 (by norm_num)
  have frameInProof_4 := hA 4 le_rfl
  have hB2 := hB 2 (by norm_num)
  have frameInProof_3 := hB 3 (by norm_num)
  have frameInProof_8 := hB 4 (by norm_num)
  have hMap_12 := hB 5 (by norm_num)
  have integerInProof_24 := hB 6 le_rfl
  have hFalseOr_2 : CorollariesCondition_20 p A B ↔
      (negCubicDiscr A B = 0 ∨ 2 ≤ padicValIntInProof_2 p A B) ∧ (1 ≤ a → 2 ≤ b) := by
    simp only [CorollariesCondition_20, hFalseOr, false_or, hA1, hB2, hD]
  have hred : CorollariesConductorCountCondition p A B ↔ ¬ (4 ≤ a ∧ 6 ≤ b) := by
    simp only [CorollariesConductorCountCondition, frameInProof_4, integerInProof_24]
  have primeFactorsInProof_6 : corollariesInProof_14 p A B =
      if negCubicDiscr A B = 0 ∨ 1 ≤ padicValIntInProof_2 p A B then if 1 ≤ a then 2 else 1 else 0 := by
    simp only [corollariesInProof_14, hFalseOr, hD1, hA1, ite_false]
  have hcondImpl : ∀ e, (negCubicDiscr A B ≠ 0 ∧ CorollariesCondition_20 p A B ∧ CorollariesConductorCountCondition p A B ∧
      corollariesInProof_31 p A B + 2 = e) ↔ negCubicDiscr A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ padicValIntInProof_2 p A B ∧ padicValIntInProof_2 p A B + 1 = e) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ padicValIntInProof_2 p A B = e)) := by
    intro e
    rw [hFalseOr_2, hred, corollariesInProof_31, primeFactorsInProof_6]
    generalize padicValIntInProof_2 p A B = v at *
    generalize negCubicDiscr A B = D at *
    split_ifs <;> omega
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · simp only [corollariesConductorCountEq, ← Int.cast_add, ← Int.cast_neg, Int.cast_inj]
    simp only [corollariesInProof_19, CorollariesCondition_20, CorollariesCondition_26, CorollariesConductorCountCondition_2, hFalseOr, false_or, one_ne_zero, ite_false,
      ite_true, pow_one, hA1, hB2, hD]
    generalize padicValIntInProof_2 p A B = v at *
    generalize negCubicDiscr A B = D at *
    split_ifs <;> omega
  · apply Int.cast_injective (α := ℝ)
    rw [addIdentity_803 le_rfl, hcondImpl, corollariesConductorCount, Int.cast_zero]
    split_ifs with hc
    · revert hc hlowImpl
      generalize padicValIntInProof_2 p A B = v
      omega
    · rfl
  · rw [addIdentity_803 (by omega), hcondImpl]
    rcases (show k ≤ 8 ∨ 9 ≤ k by omega) with hKBound_2 | hKBound_5
    · exact addIdentity_1017 hA1 hA2 hA3 frameInProof_4 hB2 frameInProof_3 frameInProof_8 hMap_12 integerInProof_24 hD hlowImpl hMulDistinct_7 hLogIdentity_48
        ha4 hVAddEqB hk hKBound_2
    · exact addIdentity_685 hA1 hA2 hA3 frameInProof_3 hD hMulDistinct_7 hLogIdentity_48 hKBound_5

end Corollaries.ConductorCount
