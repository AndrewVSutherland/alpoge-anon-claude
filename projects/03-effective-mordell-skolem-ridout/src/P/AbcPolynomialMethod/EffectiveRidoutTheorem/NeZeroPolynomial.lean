module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.PrimeLogCondition
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.Squarefree.Basic

@[expose] public section

namespace Arithmetic.Roth
open MvPolynomial

theorem evalEqCoeff_20 {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree ≤ d) :
    eval ![(1 : ℚ), 0] (MvPolynomial.map (Int.castRingHom ℚ) (mvPolynomialInProof_191 d f)) = (f.coeff d : ℚ) := by
  rw [mvPolynomialEqSupport_6, map_sum, Finset.sum_eq_single d]
  · simp
  · intro i hi hidImpl
    have hlt : i < d := lt_of_le_of_ne ((Polynomial.le_natDegree_of_mem_supp i hi).trans hd) hidImpl
    simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
  · intro hd'
    simp only [Polynomial.mem_support_iff, not_not] at hd'
    simp [hd']

theorem evalEqCoeff_22 (d : ℕ) (f : Polynomial ℤ) :
    eval ![(0 : ℚ), 1] (MvPolynomial.map (Int.castRingHom ℚ) (mvPolynomialInProof_191 d f)) = (f.coeff 0 : ℚ) := by
  rw [mvPolynomialEqSupport_6, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0Impl
    simp [zero_pow hi0Impl]
  · intro h0
    simp only [Polynomial.mem_support_iff, not_not] at h0
    simp [h0]

theorem evalEqZero_177 {i : Fin 2} {v : Fin 2 → ℚ} (hvImpl : v i = 0) {p : MvPolynomial (Fin 2) ℚ}
    (h : X i ∣ p) : eval v p = 0 := by
  obtain ⟨q, rfl⟩ := h
  simp [hvImpl]

theorem coeffNeZero_22 {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d) (hd2Impl : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) : f.coeff 0 ≠ 0 := by
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  intro h0
  have hX : (Polynomial.X : Polynomial ℚ) ∣ f.map (Int.castRingHom ℚ) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_map, h0, map_zero]
  have hdegImpl := Polynomial.degree_eq_degree_of_associated (Polynomial.irreducible_X.associated_of_dvd hirr hX)
  rw [Polynomial.degree_X, Polynomial.degree_map_eq_of_injective (RingHom.injective_int _),
    Polynomial.degree_eq_natDegree rEqZero, hd] at hdegImpl
  have h1 : d = 1 := by exact_mod_cast hdegImpl.symm
  omega

theorem neZeroPolynomial_3 : PolynomialNatDegreeCondition_10 := by
  intro d f hd hd2Impl hirr
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hlead : (f.coeff d : ℚ) ≠ 0 := by
    have : f.coeff d ≠ 0 := by
      rw [← hd]
      exact Polynomial.leadingCoeff_ne_zero.mpr rEqZero
    exact_mod_cast this
  have hc0 : (f.coeff 0 : ℚ) ≠ 0 := by exact_mod_cast coeffNeZero_22 hd hd2Impl hirr
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h := ((mvPolynomialIsHomogeneous_12 hd.le).mul (isHomogeneous_X (R := ℤ) (0 : Fin 2))).mul
      (isHomogeneous_X (R := ℤ) (1 : Fin 2))
    have e : d + 1 + 1 = d + 2 := by omega
    rw [e] at h
    exact h
  · set G := MvPolynomial.map (Int.castRingHom ℚ) (mvPolynomialInProof_191 d f) with hG
    have hmapImpl : MvPolynomial.map (Int.castRingHom ℚ) (mvPolynomialInProof_437 d f) = G * X 0 * X 1 := by
      simp [mvPolynomialInProof_437, hG]
    rw [hmapImpl]
    have hClosedBallMembership : Prime (X 0 : MvPolynomial (Fin 2) ℚ) := X_prime
    have hX1 : Prime (X 1 : MvPolynomial (Fin 2) ℚ) := X_prime
    have hG0Impl : ¬ (X 0 : MvPolynomial (Fin 2) ℚ) ∣ G := by
      intro h
      have := evalEqZero_177 (v := ![(0 : ℚ), 1]) (by simp) h
      rw [hG, evalEqCoeff_22] at this
      exact hc0 this
    have hG1Impl : ¬ (X 1 : MvPolynomial (Fin 2) ℚ) ∣ G * X 0 := by
      intro h
      rcases hX1.dvd_or_dvd h with h | h
      · have := evalEqZero_177 (v := ![(1 : ℚ), 0]) (by simp) h
        rw [hG, evalEqCoeff_20 hd.le] at this
        exact hlead this
      · have := evalEqZero_177 (v := ![(1 : ℚ), 0]) (by simp) h
        simp at this
    have hSquarefreeIdentity : Squarefree G := squarefreeMvPolynomial hd hirr
    have hSqrtEqMulNonneg : Squarefree (G * X 0) :=
      squarefree_mul_iff.mpr ⟨(hClosedBallMembership.irreducible.isRelPrime_iff_not_dvd.mpr hG0Impl).symm, hSquarefreeIdentity, hClosedBallMembership.squarefree⟩
    exact squarefree_mul_iff.mpr ⟨(hX1.irreducible.isRelPrime_iff_not_dvd.mpr hG1Impl).symm, hSqrtEqMulNonneg, hX1.squarefree⟩
  · have h := mvPolynomialEqCoefficientNorm d f
    unfold IsOpenIsConnectedCondition at h ⊢
    unfold mvPolynomialInProof_437
    simp only [support_mul_X, Finset.sum_map, addRightEmbedding_apply, coeff_mul_X]
    exact h

end Arithmetic.Roth
