module

public import P.SzpiroConjecture.ConductorCounting.CardConditionCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds MonoidAlgebra

private theorem powDivisibility_34 {p : ℕ} {A B : ℤ}
    (h : ¬ CorollariesConductorCountCondition p A B) : (p : ℤ) ^ 2 ∣ negCubicDiscr A B := by
  obtain ⟨hA, hB⟩ : (p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B := by simpa [CorollariesConductorCountCondition] using h
  have hA' : (p : ℤ) ^ 2 ∣ A ^ 3 :=
    ((pow_dvd_pow _ (by norm_num)).trans hA).trans (dvd_pow_self A three_ne_zero)
  have hB' : (p : ℤ) ^ 2 ∣ B ^ 2 :=
    ((pow_dvd_pow _ (by norm_num)).trans hB).trans (dvd_pow_self B two_ne_zero)
  exact dvd_add (dvd_mul_of_dvd_right hA' 4) (dvd_mul_of_dvd_right hB' 27)

private theorem inrPowDivisibility {p : ℕ} {A B : ℤ} (h : ¬ CorollariesConductorCountCondition p A B) :
    CorollariesCondition_20 p A B := by
  obtain ⟨-, hB⟩ : (p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B := by simpa [CorollariesConductorCountCondition] using h
  exact Or.inr ⟨powDivisibility_34 h,
    fun _ ↦ (pow_dvd_pow _ (by norm_num)).trans hB⟩

private noncomputable def monoidAlgebraInProof (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (p e : ℕ) : MonoidAlgebra ℝ ℝ :=
  single (corollariesConductorCount_2 f p e A B) (corollariesInProof_19 p e A B : ℝ)

private theorem monoidAlgebraEqOne (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (p : ℕ) : monoidAlgebraInProof f A B p 0 = 1 := by
  simp [monoidAlgebraInProof, corollariesConductorCount_2, corollariesInProof_19, one_def]

private theorem factorizationEqSingle (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (n : ℕ) :
    n.factorization.prod (monoidAlgebraInProof f A B) = single (factorizationProd_2 f n A B) (factorizationProd n A B : ℝ) := by
  change (n.factorization.prod fun p e ↦ single (corollariesConductorCount_2 f p e A B) (corollariesInProof_19 p e A B : ℝ)) = _
  rw [finsuppProd_single]
  simp [factorizationProd_2, factorizationProd, Finsupp.prod]

private noncomputable def inrInl_2 (φ : ℝ → ℝ) (x : MonoidAlgebra ℝ ℝ) : ℝ :=
  Finsupp.linearCombination ℝ φ x.coeff

private theorem inrInlEqMul (φ : ℝ → ℝ) (v a : ℝ) :
    inrInl_2 φ (single v a) = a * φ v := by
  simp [inrInl_2, coeff_single, Finsupp.linearCombination_single]

private theorem inrInlIdentity_7 {ι : Type*} (φ : ℝ → ℝ) (s : Finset ι)
    (x : ι → MonoidAlgebra ℝ ℝ) : inrInl_2 φ (∑ i ∈ s, x i) = ∑ i ∈ s, inrInl_2 φ (x i) := by
  simp [inrInl_2, coeff_sum, map_sum]

private theorem powDvdNatAbs (hI : NatAbsPrimeCondition) {A B : ℤ}
    (hD : negCubicDiscr A B ≠ 0) {p : ℕ} (hp : p.Prime) (hs : CorollariesCondition_20 p A B) :
    p ^ (corollariesInProof_31 p A B + 2) ∣ 36 * (negCubicDiscr A B).natAbs ^ 3 := by
  obtain ⟨hJImpl, hloc⟩ := hI A B hD
  obtain ⟨hfac, -, -, factorialCondition_15⟩ := hloc p hp
  have hpi : p ^ corollariesInProof_31 p A B ∣ (negCubicDiscr A B).natAbs :=
    (hfac ▸ Nat.ordProj_dvd (natAbsInProof_6 A B) p).trans (Dvd.intro_left _ hJImpl)
  rw [pow_add]
  by_cases h5 : p < 5
  · have pointsInProof_13 : p ^ 2 ∣ 36 := by
      have := hp.two_le
      interval_cases p <;> first | decide | exact absurd hp (by norm_num)
    rw [mul_comm]
    exact mul_dvd_mul pointsInProof_13 (hpi.trans (dvd_pow_self _ three_ne_zero))
  · have h1 : corollariesInProof_31 p A B ≠ 0 := by have := (factorialCondition_15 (by omega)).mp hs; omega
    have hpD : p ∣ (negCubicDiscr A B).natAbs := (dvd_pow_self p h1).trans hpi
    rw [show (negCubicDiscr A B).natAbs ^ 3 = (negCubicDiscr A B).natAbs * (negCubicDiscr A B).natAbs ^ 2 by
      ring]
    exact Dvd.dvd.mul_left (mul_dvd_mul hpi (pow_dvd_pow_of_dvd hpD 2)) 36

private theorem rangeEqSingle (hI : NatAbsPrimeCondition) (f : ℕ → ℤ → ℤ → ℕ) {A B : ℤ}
    (hD : negCubicDiscr A B ≠ 0) {p : ℕ} (hp : p ∈ (36 * (negCubicDiscr A B).natAbs ^ 3).primeFactors) :
    ∑ e ∈ Finset.range ((36 * (negCubicDiscr A B).natAbs ^ 3).factorization p + 1),
        monoidAlgebraInProof f A B p e =
      single ((p : ℝ) ^ corollariesInProof_31 p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0))
        (corollariesConductorCount (CorollariesConductorCountCondition p A B)) := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hM : 36 * (negCubicDiscr A B).natAbs ^ 3 ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  obtain ⟨v, hvImpl⟩ := Nat.exists_eq_add_of_le'
    ((hp'.dvd_iff_one_le_factorization hM).mp (Nat.dvd_of_mem_primeFactors hp))
  rw [hvImpl, Finset.sum_range_succ', Finset.sum_range_succ']
  by_cases hs : CorollariesCondition_20 p A B
  · have hlt : corollariesInProof_31 p A B < v := by
      have := (hp'.pow_dvd_iff_le_factorization hM).mp (powDvdNatAbs hI hD hp' hs)
      omega
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hlt) fun e _ he ↦ by
      simp [monoidAlgebraInProof, corollariesInProof_19, Ne.symm he]]
    have h1 : corollariesInProof_19 p 1 A B = -1 := by simp [corollariesInProof_19, hs]
    have h2 :
        (corollariesInProof_19 p (corollariesInProof_31 p A B + 2) A B : ℝ) = corollariesConductorCount (CorollariesConductorCountCondition p A B) := by
      unfold corollariesInProof_19 corollariesConductorCount
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases hr : CorollariesConductorCountCondition p A B
      · rw [ite_eq_left ⟨hD, hs, hr, rfl⟩, ite_eq_left hr, Int.cast_one]
      · rw [ite_eq_right fun h ↦ hr h.2.2.1, ite_eq_right hr, Int.cast_zero]
    have h3 : corollariesConductorCount_2 f p (corollariesInProof_31 p A B + 1 + 1) A B =
        (p : ℝ) ^ corollariesInProof_31 p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0) := by
      simp [corollariesConductorCount_2]
    have h4 : corollariesConductorCount_2 f p 1 A B = 1 ∧ corollariesConductorCount_2 f p 0 A B = 1 ∧ corollariesInProof_19 p 0 A B = 1 := by
      simp [corollariesConductorCount_2, corollariesInProof_19]
    simp only [monoidAlgebraInProof, zero_add, h1, h2, h3, h4]
    rw [add_assoc, ← single_add]
    simp
  · have h5 : ¬ p < 5 := fun h ↦ hs (Or.inl h)
    have h0 : corollariesInProof_31 p A B = 0 := by
      have := mt (((hI A B hD).2 p hp').2.2.2 (by omega)).mpr hs
      omega
    have hr : CorollariesConductorCountCondition p A B := fun h ↦ hs (inrPowDivisibility (not_not.mpr h))
    simp [monoidAlgebraInProof, corollariesInProof_19, corollariesConductorCount_2, hs, h5, h0, hr, corollariesConductorCount]

private theorem natAbsEqPrimeCondition {A B : ℤ} (hD : negCubicDiscr A B ≠ 0) :
    ∏ p ∈ (36 * (negCubicDiscr A B).natAbs ^ 3).primeFactors, corollariesConductorCount (CorollariesConductorCountCondition p A B) =
      corollariesConductorCount (PrimeCondition A B) := by
  have hM : 36 * (negCubicDiscr A B).natAbs ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  by_cases h : PrimeCondition A B
  · rw [corollariesConductorCount, ite_eq_left h]
    exact Finset.prod_eq_one fun p hp ↦ by
      rw [corollariesConductorCount,
        ite_eq_left (show CorollariesConductorCountCondition p A B from h p (Nat.prime_of_mem_primeFactors hp))]
  · rw [corollariesConductorCount, ite_eq_right h]
    obtain ⟨p, hp, hnr⟩ : ∃ p, p.Prime ∧ ¬ CorollariesConductorCountCondition p A B := by
      simpa [PrimeCondition, CorollariesConductorCountCondition] using h
    have hpD : p ∣ (negCubicDiscr A B).natAbs := Int.natCast_dvd.mp
      ((dvd_pow_self (p : ℤ) two_ne_zero).trans (powDivisibility_34 hnr))
    refine Finset.prod_eq_zero (i := p) (Nat.mem_primeFactors.mpr ⟨hp, ?_, hM⟩) ?_
    · exact (hpD.trans (dvd_pow_self _ three_ne_zero)).mul_left 36
    · rw [corollariesConductorCount, ite_eq_right hnr]

private theorem natAbsIdentity_40 (hI : NatAbsPrimeCondition) (f : ℕ → ℤ → ℤ → ℕ) {A B : ℤ}
    (hD : negCubicDiscr A B ≠ 0) :
    ∏ p ∈ (36 * (negCubicDiscr A B).natAbs ^ 3).primeFactors,
        ((p : ℕ) : ℝ) ^ corollariesInProof_31 p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0) =
      ((|negCubicDiscr A B| : ℤ) : ℝ) / corollariesConductorCount_3 f A B := by
  set M := 36 * (negCubicDiscr A B).natAbs ^ 3
  have hM : M ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  obtain ⟨hJImpl, hloc⟩ := hI A B hD
  have hJ0Impl : natAbsInProof_6 A B ≠ 0 := right_ne_zero_of_mul (hJImpl.trans_ne (Int.natAbs_ne_zero.mpr hD))
  have inlInr : natAbsPrimeFactors_2 A B ≠ 0 :=
    left_ne_zero_of_mul (hJImpl.trans_ne (Int.natAbs_ne_zero.mpr hD))
  have argumentInProof_8 : natAbsInProof_6 A B ∣ M :=
    ((Dvd.intro_left _ hJImpl).trans (dvd_pow_self _ three_ne_zero)).mul_left 36
  have injectiveIndex_3 : ∏ p ∈ M.primeFactors, p ^ corollariesInProof_31 p A B = natAbsInProof_6 A B := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hJ0Impl]
    rw [Finsupp.prod_of_support_subset _ (by simpa using Nat.primeFactors_mono argumentInProof_8 hM) _
      fun _ _ ↦ pow_zero _]
    exact Finset.prod_congr rfl fun p hp ↦ by rw [(hloc p (Nat.prime_of_mem_primeFactors hp)).1]
  have primeFactorsInProof_8 : ∏ p ∈ M.primeFactors, (p : ℝ) ^ (if p < 5 then f p A B else 0) =
      2 ^ f 2 A B * 3 ^ f 3 A B := by
    have hsub : ({2, 3} : Finset ℕ) ⊆ M.primeFactors := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_primeFactors]
      exact ⟨⟨Nat.prime_two, dvd_mul_of_dvd_left (by norm_num) _, hM⟩,
        ⟨Nat.prime_three, dvd_mul_of_dvd_left (by norm_num) _, hM⟩⟩
    rw [← Finset.prod_subset hsub fun p hp hn ↦ ?_, Finset.prod_pair (by norm_num)]
    · norm_num
    · have hp' := Nat.prime_of_mem_primeFactors hp
      have h5 : ¬ p < 5 := by
        intro h
        have := hp'.two_le
        interval_cases p <;> simp_all
        norm_num at hp'
      rw [ite_eq_right h5, pow_zero]
  have hPrimeFactorsIdentity_3 : ∏ p ∈ M.primeFactors, ((p : ℕ) : ℝ) ^ corollariesInProof_31 p A B = natAbsInProof_6 A B := by
    exact_mod_cast injectiveIndex_3
  rw [Finset.prod_div_distrib, primeFactorsInProof_8, hPrimeFactorsIdentity_3, ← Int.natCast_natAbs, ← hJImpl, corollariesConductorCount_3]
  push_cast
  field_simp

theorem natAbsMulNeZero : CorollariesConductorCountCondition_8 := by
  intro hI hP f A B hD φ
  have hM : 36 * (negCubicDiscr A B).natAbs ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  have key := hP (MonoidAlgebra ℝ ℝ) (monoidAlgebraInProof f A B) (monoidAlgebraEqOne f A B) _ hM
  rw [Finset.prod_congr rfl fun p hp ↦ rangeEqSingle hI f hD hp, prod_single] at key
  calc ∑ n ∈ (36 * (negCubicDiscr A B).natAbs ^ 3).divisors,
        (factorizationProd n A B : ℝ) * φ (factorizationProd_2 f n A B)
      = inrInl_2 φ (∑ n ∈ (36 * (negCubicDiscr A B).natAbs ^ 3).divisors,
          n.factorization.prod (monoidAlgebraInProof f A B)) := by
        simp only [inrInlIdentity_7, factorizationEqSingle, inrInlEqMul]
    _ = _ := by
        rw [key, inrInlEqMul, natAbsEqPrimeCondition hD, natAbsIdentity_40 hI f hD]

end Corollaries.ConductorCount
