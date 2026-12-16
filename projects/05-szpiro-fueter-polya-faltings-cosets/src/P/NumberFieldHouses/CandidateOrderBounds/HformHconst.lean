module
public import P.NumberFieldHouses.CandidateOrderBounds.MaxCandidateOrder

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.modularFormCard

namespace NumberFieldPrimeCondition_27

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : ℕ)

theorem mvPolynomialInductionOnEq_3 (G : MvPolynomial (Fin 2) R) :
    map f (mvPolynomialIteratedPreimage R r G) = mvPolynomialIteratedPreimage S r (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [mvPolynomialIteratedPreimage]
  | add P Q hP hQ => simp only [mvPolynomialIteratedPreimage, map_add] at hP hQ ⊢; rw [hP, hQ]
  | mul_X P n hP =>
    simp only [mvPolynomialIteratedPreimage, map_mul, map_X] at hP ⊢
    rw [hP]
    fin_cases n <;> simp

theorem mvPolynomialIdentity_355 : map f (mvPolynomialInProof_227 R r) = mvPolynomialInProof_227 S r := by
  simp [mvPolynomialInProof_227, map_prod]

theorem mvPolynomialIdentity_598 : map f (mvPolynomialInProof_93 R r) = mvPolynomialInProof_93 S r := by
  simp [mvPolynomialInProof_93, map_prod]

theorem finCasesEq_14 (K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) (j : Fin 5) :
    map f (hNeBoundedDegree R r K' G s₀ n₀ M j) = hNeBoundedDegree S r K' (map f G) (f s₀) (f n₀) (f M) j := by
  fin_cases j <;>
    simp [hNeBoundedDegree, mvPolynomialInductionOnEq_3, mvPolynomialIdentity_355, mvPolynomialIdentity_598]

end NumberFieldPrimeCondition_27

theorem hformHconst_2 : NumberFieldPrimeCondition_27 := by
  intro F _ _ p _ K _ d q r m K' σ G s₀ n₀ M L hform hconst
  funext x
  rw [evalWittVector_4, LocalResolutionData.evalEqZero_4, ← MvPolynomial.eval₂_map, NumberFieldPrimeCondition_27.finCasesEq_14, hform, hconst]
  simp

end Arithmetic.BinaryForms
