import P.AbcPolynomialMethod.WittTaylorShifts.FinsuppWeightCondition

noncomputable section

namespace ExplicitBounds.PrimeCharPCondition_6

open MvPolynomial WittVectorDegrees

variable (p : ℕ)

section Twist

variable {R : Type} [CommRing R] {s m : ℕ}

private theorem prodEqFinsupp_2 (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) :
    (b.prod fun v k => (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) ^ k) =
      ∏ i, ξ i ^ Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b := by
  classical
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul,
    ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1
      (fun i _ hi => by simp [SharpInequalityReduction.natCastNonneg, Ne.symm hi]) (by simp)]
  simp [SharpInequalityReduction.natCastNonneg, ← pow_mul, mul_comm]

private theorem aevalEqMonomial_2 (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) (r : R) :
    aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) (monomial b r) =
      monomial b (r * ∏ i, ξ i ^ Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b) := by
  rw [aeval_monomial, monomial_eq, algebraMap_eq, C_mul, mul_assoc, ← prodEqFinsupp_2]
  simp only [mul_pow, Finsupp.prod, map_prod, map_pow, Finset.prod_mul_distrib]

private theorem aevalEqCoeff_7 (ξ : Fin s → R) (Q : SharpInequalityReduction.mvPolynomialInProof_51 R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q).coeff b =
      Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b := by
  classical
  conv_lhs => rw [Q.as_sum]
  simp only [map_sum, coeff_sum, aevalEqMonomial_2, coeff_monomial, Finset.sum_ite_eq',
    mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, zero_mul]

private theorem evalIdentity_230 {A : Type} [CommRing A] (ξ finiteIndexInProof : Fin s → R)
    (hξ : ∀ i, ξ i * finiteIndexInProof i = 1) (f : R →+* A) (x : Fin s × Fin m → A)
    (Q : SharpInequalityReduction.mvPolynomialInProof_51 R s m) :
    eval₂ f (fun v => x v * f (finiteIndexInProof v.1) ^ p ^ ((v.2 : ℕ) + 1))
        (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q) =
      eval₂ f x Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, aeval_X, eval₂_mul, hP, eval₂_mul, eval₂_C, eval₂_X, mul_left_comm (f _), map_pow,
      ← mul_pow, ← map_mul, hξ, map_one, one_pow, mul_one, eval₂_mul, eval₂_X]

private theorem powMemSpace_2 {K : Type} [Field K] [Algebra K R] {H : ℕ}
    (Φ : SharpInequalityReduction.SpaceSubmoduleMonoParentData K R s H) {ξ finiteIndexInProof : R} (hξ : ξ * finiteIndexInProof = 1) (h₁ : ξ ∈ Φ.space 1) (h₂ :
        finiteIndexInProof ∈ Φ.space 1)
    {N d e : ℕ} (hle : d ≤ N + e) (hgeImpl : N ≤ d + e) : finiteIndexInProof ^ N * ξ ^ d ∈ Φ.space e := by
  rcases le_total N d with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm finiteIndexInProof, hξ, one_pow, one_mul]
    exact Φ.mono (by omega) (powMemSpace Φ h₁ k)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, mul_right_comm, ← mul_pow, mul_comm finiteIndexInProof, hξ, one_pow, one_mul]
    exact Φ.mono (by omega) (powMemSpace Φ h₂ k)

end Twist

variable [Fact p.Prime]

def aevalInProof_8 {R : Type} [CommRing R] {s m : ℕ} (ξ finiteIndexInProof : Fin s → R) (N : ℕ)
    (Q : SharpInequalityReduction.mvPolynomialInProof_51 R s m) : SharpInequalityReduction.mvPolynomialInProof_51 R s m :=
  C ((∏ i, finiteIndexInProof i) ^ N) * aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q

omit [Fact p.Prime] in
private theorem aevalEqCoeff_10 {R : Type} [CommRing R] {s m : ℕ} (ξ finiteIndexInProof : Fin s → R) (N : ℕ)
    (Q : SharpInequalityReduction.mvPolynomialInProof_51 R s m) (b : Fin s × Fin m →₀ ℕ) :
    (aevalInProof_8 p ξ finiteIndexInProof N Q).coeff b =
      (∏ i, finiteIndexInProof i) ^ N * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b) := by
  rw [aevalInProof_8, coeff_C_mul, aevalEqCoeff_7]

variable {p} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem evalIdentity_231 {s H m l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : SharpInequalityReduction.SpaceSubmoduleMonoParentData K R s H) (ξ finiteIndexInProof : Fin s → R) (Q : SharpInequalityReduction.mvPolynomialInProof_51 R s m)
    (hξ : ∀ i, ξ i * finiteIndexInProof i = 1 ∧ ξ i ∈ Φ.space 1 ∧ finiteIndexInProof i ∈ Φ.space 1)
    (hsh : ∀ b ∈ Q.support, FinsuppWeightCondition p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) :
    PolynomialCondition (SharpInequalityReduction.elimInProof_12 p) w₀ (aevalInProof_8 p ξ finiteIndexInProof (l * p ^ m) Q) ∧
      (∀ b, (aevalInProof_8 p ξ finiteIndexInProof (l * p ^ m) Q).coeff b ∈ Φ.space (D + s * c * p ^ m)) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (x : Fin s × Fin m → A), eval₂ f x Q =
        f (∏ i, ξ i) ^ (l * p ^ m) *
          eval₂ f (fun v => x v * f (finiteIndexInProof v.1) ^ p ^ ((v.2 : ℕ) + 1))
            (aevalInProof_8 p ξ finiteIndexInProof (l * p ^ m) Q) := by
  refine ⟨fun b hb => ?_, fun b => ?_, fun A _ f x => ?_⟩
  · rw [mem_support_iff, aevalEqCoeff_10] at hb
    exact (hsh b (mem_support_iff.mpr fun h => hb (by rw [h, zero_mul, mul_zero]))).2.1
  · rw [aevalEqCoeff_10]
    by_cases hb : b ∈ Q.support
    · rw [← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
      refine Φ.mono (le_of_eq (by simp [mul_assoc])) (Φ.mul_mem (hD b)
        (prodMemSpace Φ Finset.univ _ (fun _ => c * p ^ m) fun i _ => ?_))
      have hi := abs_le.mp ((hsh b hb).1 i)
      exact powMemSpace_2 Φ (hξ i).1 (hξ i).2.1 (hξ i).2.2 (by zify; linarith)
        (by zify; linarith)
    · rw [notMem_support_iff.mp hb, zero_mul, mul_zero]
      exact (Φ.space _).zero_mem
  · rw [aevalInProof_8, eval₂_mul, eval₂_C, evalIdentity_230 p ξ finiteIndexInProof (fun i => (hξ i).1), ← mul_assoc,
      map_pow, ← mul_pow, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => (hξ i).1, map_one, one_pow, one_mul]

end ExplicitBounds.PrimeCharPCondition_6
