module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.NcardConditionCardConditionCondition

@[expose] public section

namespace Arithmetic.WittVectorMethod.CharPAuxiliary
open MvPolynomial

section Lemmas

private theorem TotalDegreeTopCondition.comapLinearMap {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalDegreeTopCondition K R s H) {x : R}
    (hx : x ∈ Φ.F 1) (k : ℕ) : x ^ k ∈ Φ.F k := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih => rw [pow_succ]; exact Φ.mul ih hx

private theorem TotalDegreeTopCondition.prodMemDep_2 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalDegreeTopCondition K R s H) {ι : Type}
    (t : Finset ι) (y : ι → R) (e : ι → ℕ) (h : ∀ i ∈ t, y i ∈ Φ.F (e i)) :
    ∏ i ∈ t, y i ∈ Φ.F (∑ i ∈ t, e i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Φ.mul (h a (Finset.mem_insert_self a t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem TotalDegreeTopCondition.powMemSpace_2 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalDegreeTopCondition K R s H)
    {ξ finiteIndexInProof : R} (hξ : ξ * finiteIndexInProof = 1) (h₁ : ξ ∈ Φ.F 1) (h₂ : finiteIndexInProof ∈ Φ.F 1) {N d e : ℕ} (hle : d ≤ N + e)
    (hgeImpl : N ≤ d + e) : finiteIndexInProof ^ N * ξ ^ d ∈ Φ.F e := by
  rcases le_total N d with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk : finiteIndexInProof ^ N * ξ ^ (N + k) = ξ ^ k := by
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm finiteIndexInProof, hξ, one_pow, one_mul]
    rw [hk]
    exact Φ.mono (by omega) (Φ.comapLinearMap h₁ k)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk : finiteIndexInProof ^ (d + k) * ξ ^ d = finiteIndexInProof ^ k := by
      rw [pow_add, mul_comm (finiteIndexInProof ^ d), mul_assoc, ← mul_pow, mul_comm finiteIndexInProof, hξ, one_pow, mul_one]
    rw [hk]
    exact Φ.mono (by omega) (Φ.comapLinearMap h₂ k)

variable (p : ℕ) [Fact p.Prime]

theorem prodEqFinsupp_2 {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) :
    (b.prod fun v k => (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) ^ k) = ∏ i, ξ i ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
  classical
  rw [Finsupp.prod]
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1 (fun i _ hi => by simp [mvPolynomialWittVector_3, Ne.symm hi]) (by simp)]
  rw [mvPolynomialWittVector_3, if_pos rfl, ← pow_mul, mul_comm]

theorem aevalEqMonomial_2 {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) (r : R) :
    aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) (monomial b r) =
      monomial b (r * ∏ i, ξ i ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b) := by
  rw [aeval_monomial, monomial_eq, algebraMap_eq, C_mul, mul_assoc]
  congr 1
  simp only [mul_pow, Finsupp.prod_mul]
  rw [← prodEqFinsupp_2 p ξ b]
  simp only [Finsupp.prod, map_prod, map_pow]

theorem aevalEqCoeff_7 {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (Q : mvPolynomialWittVector_2 R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q).coeff b =
      Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, coeff_sum]
  simp only [aevalEqMonomial_2, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, not_not] at h
    rw [h, zero_mul]

theorem aevalEqCoeff_10 {R : Type} [CommRing R] {s m : ℕ} (ξ finiteIndexInProof : Fin s → R) (N : ℕ) (Q : mvPolynomialWittVector_2 R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (aevalInProof_8 p ξ finiteIndexInProof N Q).coeff b = (∏ i, finiteIndexInProof i) ^ N * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b) := by
  rw [aevalInProof_8, coeff_C_mul, aevalEqCoeff_7]

theorem evalIdentity_230 {R A : Type} [CommRing R] [CommRing A] {s m : ℕ} (ξ finiteIndexInProof : Fin s → R)
    (hξ : ∀ i, ξ i * finiteIndexInProof i = 1) (f : R →+* A) (x : Fin s × Fin m → A) (Q : mvPolynomialWittVector_2 R s m) :
    eval₂ f (fun v => x v * f (finiteIndexInProof v.1) ^ p ^ ((v.2 : ℕ) + 1))
        (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q) = eval₂ f x Q := by
  have h : (eval₂Hom f fun v : Fin s × Fin m => x v * f (finiteIndexInProof v.1) ^ p ^ ((v.2 : ℕ) + 1)).comp
      (aeval (R := R) (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v)).toRingHom =
      eval₂Hom f x := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, algebraMap_eq,
        coe_eval₂Hom, eval₂_C]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, coe_eval₂Hom,
        eval₂_mul, eval₂_C, eval₂_X]
      rw [map_pow, mul_left_comm, ← mul_pow, ← map_mul, hξ, map_one, one_pow, mul_one]
  exact RingHom.congr_fun h Q

end Lemmas

end Arithmetic.WittVectorMethod.CharPAuxiliary

open MvPolynomial in
theorem Arithmetic.WittVectorMethod.CharPAuxiliary.primeCharP_16 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.WittVectorMethod.CharPAuxiliary.SupportCoeffCondition p K := by
  intro p _ K _ _ s H m l c w₀ D R _ _ Φ ξ finiteIndexInProof Q hξ hQ hD
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rw [mem_support_iff, Arithmetic.WittVectorMethod.CharPAuxiliary.aevalEqCoeff_10] at hb
    have hb' : Q.coeff b ≠ 0 := fun h => hb (by rw [h, zero_mul, mul_zero])
    exact (hQ b (mem_support_iff.mpr hb')).2.1
  · intro b
    rw [Arithmetic.WittVectorMethod.CharPAuxiliary.aevalEqCoeff_10]
    by_cases hb : b ∈ Q.support
    · obtain ⟨hd, -, -⟩ := hQ b hb
      have key : (∏ i, finiteIndexInProof i) ^ (l * p ^ m) * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (Arithmetic.WittVectorMethod.CharPAuxiliary.mvPolynomialWittVector_3 p i) b) =
          Q.coeff b * ∏ i, (finiteIndexInProof i ^ (l * p ^ m) * ξ i ^ Finsupp.weight (Arithmetic.WittVectorMethod.CharPAuxiliary.mvPolynomialWittVector_3 p i) b) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow]
        ring
      rw [key]
      refine Φ.mono ?_ (Φ.mul (hD b) (Φ.prodMemDep_2 Finset.univ _ (fun _ => c * p ^ m) fun i _ => ?_))
      · simp [Finset.sum_const, mul_assoc]
      · have hi := abs_le.mp (hd i)
        refine Φ.powMemSpace_2 (hξ i).1 (hξ i).2.1 (hξ i).2.2 ?_ ?_
        · zify
          linarith [hi.1, hi.2]
        · zify
          linarith [hi.1, hi.2]
    · have h0 : Q.coeff b = 0 := by simpa using hb
      rw [h0, zero_mul, mul_zero]
      exact (Φ.F _).zero_mem
  · intro A _ f x
    rw [Arithmetic.WittVectorMethod.CharPAuxiliary.aevalInProof_8, eval₂_mul, eval₂_C,
      Arithmetic.WittVectorMethod.CharPAuxiliary.evalIdentity_230 p ξ finiteIndexInProof (fun i => (hξ i).1), ← mul_assoc, map_pow f (∏ i, finiteIndexInProof i), ← mul_pow, ← map_mul,
      ← Finset.prod_mul_distrib, Finset.prod_eq_one (fun i _ => (hξ i).1), map_one, one_pow, one_mul]
