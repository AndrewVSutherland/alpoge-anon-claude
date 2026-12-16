module
public import P.SzpiroConjecture.ConductorCounting.CardConditionCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds

private theorem powIdentity_195 (d : ℕ) (A B : ℤ) :
    negCubicDiscr ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = (d : ℤ) ^ 12 * negCubicDiscr A B := by
  unfold negCubicDiscr; ring

private theorem powIff_31 {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) (k m : ℕ)
    (X : ℤ) : (p : ℤ) ^ k ∣ (d : ℤ) ^ m * X ↔ (p : ℤ) ^ k ∣ X := by
  refine ⟨fun h => ?_, fun h => h.mul_left _⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) ((d : ℤ) ^ m) := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.isCoprime_iff_coprime]
    exact Nat.Coprime.pow k m ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd)
  exact hcop.dvd_of_dvd_mul_left h

private theorem powIff_48 {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) (m : ℕ) (X : ℤ) :
    (p : ℤ) ∣ (d : ℤ) ^ m * X ↔ (p : ℤ) ∣ X := by
  simpa using powIff_31 hp hpd 1 m X

private theorem powIdentity_805 {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (hD : negCubicDiscr A B ≠ 0) :
    padicValIntInProof_2 p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = padicValIntInProof_2 p A B := by
  have := Fact.mk hp
  have hd : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; exact hpd (dvd_zero p))
  have hnd : ¬ (p : ℤ) ∣ (d : ℤ) ^ 12 := by
    simpa using (powIff_48 hp hpd 12 1).not.mpr (by exact_mod_cast hp.not_dvd_one)
  rw [padicValIntInProof_2, padicValIntInProof_2, powIdentity_195, padicValInt.mul (pow_ne_zero _ hd) hD,
    padicValInt.eq_zero_of_not_dvd hnd, zero_add]

private theorem powIdentity_457 {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (hD : negCubicDiscr A B ≠ 0) :
    corollariesInProof_31 p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = corollariesInProof_31 p A B := by
  simp only [corollariesInProof_31, corollariesInProof_14, powIdentity_805 hp hpd hD, powIdentity_195,
    powIff_48 hp hpd]

private theorem powIdentityPowIff {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (h : CorollariesCondition_20 p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B)) : CorollariesCondition_20 p A B := by
  simpa only [CorollariesCondition_20, powIdentity_195, powIff_48 hp hpd,
    powIff_31 hp hpd] using h

private theorem factorizationIdentity_7 {d J : ℕ} (hd : d ≠ 0) (hJImpl : J ≠ 0) (p : ℕ) :
    (36 * d * J ^ 3).factorization p =
      (36 : ℕ).factorization p + d.factorization p + 3 * J.factorization p := by
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ hJImpl),
    Nat.factorization_mul (by norm_num) hd, Nat.factorization_pow]
  simp

private theorem valueNeZero_355 (hI : NatAbsPrimeCondition) {A B : ℤ} (hD : negCubicDiscr A B ≠ 0) :
    natAbsInProof_6 A B ≠ 0 := by
  intro h
  have hNLeJ := (hI A B hD).1
  rw [h, mul_zero, eq_comm, Int.natAbs_eq_zero] at hNLeJ
  exact hD hNLeJ

private theorem valueNonneg_409 (f : ℕ → ℤ → ℤ → ℕ) (p e : ℕ) (A B : ℤ) :
    0 ≤ corollariesConductorCount_2 f p e A B := by
  unfold corollariesConductorCount_2
  split_ifs <;> positivity

private theorem minDiscOrdLeMax (hI : NatAbsPrimeCondition) (f : ℕ → ℤ → ℤ → ℕ) {d : ℕ} {A' B' : ℤ}
    (hd : 1 ≤ d) (hD : negCubicDiscr A' B' ≠ 0) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hs : corollariesInProof_19 p e ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0) :
    e ≤ (36 * d * natAbsInProof_6 A' B' ^ 3).factorization p ∧
      corollariesConductorCount_2 f p e ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≤
        (p : ℝ) ^ (natAbsInProof_6 A' B').factorization p := by
  obtain ⟨hJpImpl, -, -, factorialCondition_15⟩ := (hI A' B' hD).2 p hp
  have hJImpl := valueNeZero_355 hI hD
  have hM := factorizationIdentity_7 (by omega : d ≠ 0) hJImpl p
  have pointsInProof_13 : p < 5 → 2 ≤ (36 : ℕ).factorization p := fun h5 => by
    rw [← hp.pow_dvd_iff_le_factorization (by norm_num)]
    interval_cases p <;> first | (norm_num at hp; done) | norm_num
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rcases Nat.lt_or_ge e 2 with he2Impl | he2Impl
  · obtain rfl : e = 1 := by omega
    have hsvImpl : CorollariesCondition_20 p ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') := by
      by_contra h
      simp [corollariesInProof_19, h] at hs
    refine ⟨?_, by simpa [corollariesConductorCount_2] using one_le_pow₀ hp1⟩
    by_cases h5 : p < 5
    · have := pointsInProof_13 h5
      omega
    by_cases hpd : p ∣ d
    · have := (hp.dvd_iff_one_le_factorization (by omega)).mp hpd
      omega
    · have := (factorialCondition_15 (by omega)).mp (powIdentityPowIff hp hpd hsvImpl)
      omega
  · have hNeInProof : ¬ (e = 0) ∧ ¬ (e = 1) := by omega
    simp only [corollariesInProof_19, hNeInProof.1, hNeInProof.2, ↓reduceIte] at hs
    split_ifs at hs with hc
    · obtain ⟨-, hsvImpl, hred, hidx⟩ := hc
      have hpd : ¬ p ∣ d := by
        rintro ⟨k, rfl⟩
        exact hred ⟨Dvd.intro (k ^ 4 * A') (by push_cast; ring),
          Dvd.intro (k ^ 6 * B') (by push_cast; ring)⟩
      rw [powIdentity_457 hp hpd hD, ← hJpImpl]         at hidx
      refine ⟨?_, ?_⟩
      · by_cases h5 : p < 5
        · have := pointsInProof_13 h5
          omega
        · have := (factorialCondition_15 (by omega)).mp (powIdentityPowIff hp hpd hsvImpl)
          omega
      · simp only [corollariesConductorCount_2, show ¬ e < 2        by omega, ↓reduceIte]
        rw [← hidx, Nat.add_sub_cancel]
        exact div_le_self (by positivity) (one_le_pow₀ hp1)
    · exact absurd rfl hs

private theorem prodMemPrimeFactors (n : ℕ) {J : ℕ} (hJImpl : J ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ J.factorization p ∣ J := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hJImpl,
    Finsupp.prod_of_support_subset (s := n.primeFactors ∪ J.factorization.support) _
      Finset.subset_union_right _ fun _ _ => pow_zero _]
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left

theorem finsuppProdInProof : CorollariesConductorCountCondition_11 := by
  intro hI f d A' B' hd _ hD n hn hs
  have hJImpl := valueNeZero_355 hI hD
  rw [factorizationProd, Finsupp.prod, Nat.support_factorization, Finset.prod_ne_zero_iff] at hs
  have hloc := fun p (hp : p ∈ n.primeFactors) =>
    minDiscOrdLeMax hI f hd hD (Nat.prime_of_mem_primeFactors hp)
      (((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization (by omega)).mp
        (Nat.dvd_of_mem_primeFactors hp)) (hs p hp)
  refine ⟨(Nat.factorization_le_iff_dvd (by omega)
    (mul_ne_zero (mul_ne_zero (by norm_num) (by omega)) (pow_ne_zero _ hJImpl))).mp ?_, ?_⟩
  · rw [Finsupp.le_def]
    intro p
    by_cases hp : p ∈ n.primeFactors
    · exact (hloc p hp).1
    · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
      simp [hp]
  · calc factorizationProd_2 f n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')
        = ∏ p ∈ n.primeFactors,
            corollariesConductorCount_2 f p (n.factorization p) ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') := by
          rw [factorizationProd_2, Finsupp.prod, Nat.support_factorization]
      _ ≤ ∏ p ∈ n.primeFactors, (p : ℝ) ^ (natAbsInProof_6 A' B').factorization p :=
          Finset.prod_le_prod₀ (fun p _ => valueNonneg_409 f _ _ _ _) fun p hp => (hloc p hp).2
      _ ≤ natAbsInProof_6 A' B' := by
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hJImpl) (prodMemPrimeFactors n hJImpl)

end Corollaries.ConductorCount
