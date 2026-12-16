module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

theorem sumEqPderiv (f : submoduleBinaryPolynomial p) (n : ℕ) :
    (f.sum fun j q => Polynomial.monomial j (pderiv 0 q)).coeff n = pderiv 0 (f.coeff n) := by
  rw [Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> first | rfl | simp [h] | simp_all

theorem coeffEqPderiv_4 (b : ℕ) (f : submoduleBinaryPolynomial p) (n : ℕ) :
    (sumPolynomialInProof p b f).coeff n = pderiv 0 (f.coeff n) -
      C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p * X 0 ^ (p - 1) * (f.coeff (n + 1) * ((n : intermediateFieldFrame p) + 1)) := by
  rw [sumPolynomialInProof, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_derivative, sumEqPderiv]

theorem addIdentity_1006 (b : ℕ) (f g : submoduleBinaryPolynomial p) : sumPolynomialInProof p b (f + g) = sumPolynomialInProof p b f + sumPolynomialInProof p b g := by
  refine Polynomial.ext fun n => ?_
  simp only [coeffEqPderiv_4, Polynomial.coeff_add, map_add]
  ring

theorem mulEqAdd_86 (b : ℕ) (f g : submoduleBinaryPolynomial p) : sumPolynomialInProof p b (f * g) = sumPolynomialInProof p b f * g + f * sumPolynomialInProof p b g := by
  have hD : ((f * g).sum fun j q => Polynomial.monomial j (pderiv 0 q)) =
      (f.sum fun j q => Polynomial.monomial j (pderiv 0 q)) * g +
        f * (g.sum fun j q => Polynomial.monomial j (pderiv 0 q)) := by
    refine Polynomial.ext fun n => ?_
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul, sumEqPderiv, map_sum, Derivation.leibniz,
      smul_eq_mul, Finset.sum_add_distrib]
    refine (add_comm _ _).trans ?_
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [sumPolynomialInProof]
  rw [hD, Polynomial.derivative_mul]
  ring

theorem natDegreeBound_43 (b : ℕ) (f : submoduleBinaryPolynomial p) : (sumPolynomialInProof p b f).natDegree ≤ f.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeffEqPderiv_4, Polynomial.coeff_eq_zero_of_natDegree_lt hN,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < N + 1)]
  simp

end

theorem pderivIsWeightedHomogeneous_3 {R : Type*} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) :
    (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

theorem pderivEqZero_41 {R : Type*} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) (hn : n < w i) :
    pderiv i φ = 0 := by
  ext m
  rw [coeff_pderiv, MvPolynomial.coeff_zero]
  by_contra hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

section
variable {p : ℕ} [Fact p.Prime]

theorem outPrime_41 {a b E : ℕ} {f : submoduleBinaryPolynomial p} (hf : CoeffIsWeightedHomogeneousCondition p a b E f) : CoeffIsWeightedHomogeneousCondition p a b (E - a) (sumPolynomialInProof p b f) := by
  have hp := (Fact.out : p.Prime).pos
  have hw0 : Arithmetic.Roth.wt a b 0 = a := rfl
  intro j
  obtain ⟨h1, h2⟩ := hf j
  obtain ⟨h3, h4⟩ := hf (j + 1)
  have hsplit : p * (a + b) * (j + 1) = p * (a + b) * j + p * a + p * b := by ring
  have hpa : a ≤ p * a := Nat.le_mul_of_pos_left a hp
  rw [coeffEqPderiv_4]
  constructor
  · have hd : (pderiv 0 (f.coeff j)).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (E - a - p * (a + b) * j) := by
      have := pderivIsWeightedHomogeneous_3 h1 0
      rwa [hw0, Nat.sub_right_comm] at this
    by_cases hE : p * (a + b) * (j + 1) ≤ E
    · have hB : (C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p * X 0 ^ (p - 1) : intermediateFieldFrame p).IsWeightedHomogeneous (Arithmetic.Roth.wt a b)
          (p * b + (p - 1) * a) := by
        have := ((isWeightedHomogeneous_C (Arithmetic.Roth.wt a b) (b : intermediateFieldAlgebraicClosure p)).mul
          ((isWeightedHomogeneous_X (intermediateFieldAlgebraicClosure p) (Arithmetic.Roth.wt a b) 1).pow p)).mul
          ((isWeightedHomogeneous_X (intermediateFieldAlgebraicClosure p) (Arithmetic.Roth.wt a b) 0).pow (p - 1))
        simpa [Arithmetic.Roth.wt, smul_eq_mul] using this
      have hn : ((j : intermediateFieldFrame p) + 1) = C ((j : intermediateFieldAlgebraicClosure p) + 1) := by simp
      have hc : (f.coeff (j + 1) * ((j : intermediateFieldFrame p) + 1)).IsWeightedHomogeneous (Arithmetic.Roth.wt a b)
          (E - p * (a + b) * (j + 1)) := by
        rw [hn]
        simpa using h3.mul (isWeightedHomogeneous_C (Arithmetic.Roth.wt a b) ((j : intermediateFieldAlgebraicClosure p) + 1))
      have hprodImpl := hB.mul hc
      have hwt : p * b + (p - 1) * a + (E - p * (a + b) * (j + 1)) = E - a - p * (a + b) * j := by
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        have e1 : (q + 1) * (a + b) * (j + 1) = (q + 1) * (a + b) * j + (q + 1) * b + (q + 1 - 1) * a + a := by
          simp only [Nat.add_sub_cancel]; ring
        omega
      rw [hwt] at hprodImpl
      exact (mem_weightedHomogeneousSubmodule _ _ _ _).1
        (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 hd)
          ((mem_weightedHomogeneousSubmodule _ _ _ _).2 hprodImpl))
    · rw [h4 (by omega), zero_mul, mul_zero, sub_zero]
      exact hd
  · intro hlt
    have hz1Impl : f.coeff (j + 1) = 0 := h4 (by omega)
    have hz0Impl : pderiv 0 (f.coeff j) = 0 := by
      by_cases hE : E < p * (a + b) * j
      · rw [h2 hE, map_zero]
      · exact pderivEqZero_41 h1 0 (by rw [hw0]; omega)
    rw [hz0Impl, hz1Impl]
    simp

end

theorem outPrimeAddIdentity : PrimeNatDegreeCondition := fun _ _ _ b _ f g =>
  ⟨outPrime_41, natDegreeBound_43 b f, mulEqAdd_86 b f g, addIdentity_1006 b f g⟩

end Arithmetic.Roth.WittDerivationOperator
