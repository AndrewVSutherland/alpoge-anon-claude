import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial

namespace MvPolynomialIsHomogeneousCondition_17

variable {R : Type} [CommRing R]

lemma polynomialIdentity_22 (j : R) : mvPolynomialDvdAeval j (X 0) = X 0 - C j * X 1 := by
  simp [mvPolynomialDvdAeval]

lemma algebraMapEqEq (j : R) : mvPolynomialDvdAeval j (X 1) = X 1 := by
  simp [mvPolynomialDvdAeval]

lemma polynomialIdentity_15 (j a : R) : mvPolynomialDvdAeval j (C a) = C a := by
  simp [mvPolynomialDvdAeval, algebraMap_eq]

lemma addIdentity_500 (j : R) (p q : MvPolynomial (Fin 2) R) : mvPolynomialDvdAeval j (p + q) = mvPolynomialDvdAeval j p + mvPolynomialDvdAeval j q := by
  simp [mvPolynomialDvdAeval]

lemma mulIdentity_251 (j : R) (p q : MvPolynomial (Fin 2) R) : mvPolynomialDvdAeval j (p * q) = mvPolynomialDvdAeval j p * mvPolynomialDvdAeval j q := by
  simp [mvPolynomialDvdAeval]

lemma mvPolynomialIdentity_23 (v : Fin 2 → R) (g : Fin 2 → MvPolynomial (Fin 2) R) (φ : MvPolynomial (Fin 2) R) :
    eval v (aeval g φ) = eval (fun i => eval v (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

lemma rangeCoeffIdentity_13 (j : R) (G : MvPolynomial (Fin 2) R) (x y : R) :
    rangeCoeff (mvPolynomialDvdAeval j G) (x + j * y) y = rangeCoeff G x y := by
  unfold rangeCoeff mvPolynomialDvdAeval
  rw [mvPolynomialIdentity_23]
  congr 2
  funext i
  fin_cases i <;> simp

lemma rangeCoeffIdentity_12 (j : R) (G : MvPolynomial (Fin 2) R) :
    rangeCoeff (mvPolynomialDvdAeval j G) 0 1 = rangeCoeff G (-j) 1 := by
  have h := rangeCoeffIdentity_13 j G (-j) 1
  simpa using h

lemma mvPolynomialIsHomogeneous_11 (j : R) (G : MvPolynomial (Fin 2) R) (q : ℕ) (hG : G.IsHomogeneous q) :
    (mvPolynomialDvdAeval j G).IsHomogeneous q := by
  have h := hG.aeval (![X 0 - C j * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1) (fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).sub ((isHomogeneous_C_mul_X j 1))
    · simpa using isHomogeneous_X R 1)
  rw [one_mul] at h
  unfold mvPolynomialDvdAeval
  exact h

lemma mvPolynomialInductionOnEq_2 {S : Type} [CommRing S] (f : R →+* S) (j : R) (G : MvPolynomial (Fin 2) R) :
    map f (mvPolynomialDvdAeval j G) = mvPolynomialDvdAeval (f j) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [polynomialIdentity_15]
  | add p q hp hq => simp [addIdentity_500, hp, hq]
  | mul_X p n hp =>
    rw [mulIdentity_251, map_mul, hp, map_mul, mulIdentity_251, map_X]
    fin_cases n <;> simp [polynomialIdentity_22, algebraMapEqEq]

lemma polynomialIdentityAlgebraMapEqEq (j : R) : mvPolynomialDvdAeval (-j) (mvPolynomialDvdAeval j (X 0)) = X 0 := by
  rw [polynomialIdentity_22]
  simp [mvPolynomialDvdAeval, algebraMap_eq]

lemma gIdentity_15 (j : R) (G : MvPolynomial (Fin 2) R) : mvPolynomialDvdAeval (-j) (mvPolynomialDvdAeval j G) = G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [polynomialIdentity_15]
  | add p q hp hq => simp [addIdentity_500, hp, hq]
  | mul_X p n hp =>
    rw [mulIdentity_251, mulIdentity_251, hp]
    fin_cases n
    · show p * mvPolynomialDvdAeval (-j) (mvPolynomialDvdAeval j (X 0)) = p * X 0
      rw [polynomialIdentityAlgebraMapEqEq]
    · simp [algebraMapEqEq]

end MvPolynomialIsHomogeneousCondition_17

open MvPolynomialIsHomogeneousCondition_17 in
theorem arithmeticInProof_47 : Arithmetic.BinaryForms.MvPolynomialIsHomogeneousCondition_17 := by
  intro R _ j G
  exact ⟨mvPolynomialIsHomogeneous_11 j G, rangeCoeffIdentity_13 j G, rangeCoeffIdentity_12 j G,
    fun S _ f => mvPolynomialInductionOnEq_2 f j G, gIdentity_15 j G⟩

end Arithmetic.BinaryForms
