import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps SumAssocPolyTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

namespace EvalDerivationCondition

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

abbrev surjectiveIffValuation : (γ ⊕ Fin s) ⊕ Fin r → γ ⊕ ArithmeticFixedDegreeCarrier s r φ :=
  Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b))

theorem addIdentity_362 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p + q) = subst c p + subst c q :=
  map_add _ p q

theorem mulIdentity_366 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p * q) = subst c p * subst c q :=
  map_mul _ p q

theorem mvPolynomialIdentity_31 (c : γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => derivationInProof_2 c x (coordImpl l)) (subst c P) =
      derivationInProof_2 c x (rename surjectiveIffValuation (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, derivationInProof_2]
  | add p q hp hq => simp only [addIdentity_362, map_add, hp, hq]
  | mul_X p v hp =>
    simp only [mulIdentity_366, map_mul, hp]
    congr 1
    rcases v with g | l | l <;> simp [subst, derivationInProof_2, coordImpl, surjectiveIffValuation]

theorem evalEqDerivation_7 (c : γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (j : Fin r)
    (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => derivationInProof_2 c x (coordImpl l)) (pderiv (Sum.inr j) (subst c P)) =
      derivationInProof_2 c x (rename surjectiveIffValuation (pderiv (Sum.inr j)
        (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P))) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [addIdentity_362, map_add, hp, hq]
  | mul_X p v hp =>
    have hX : eval (fun l => derivationInProof_2 c x (coordImpl l)) (pderiv (Sum.inr j) (subst c (X v))) =
        derivationInProof_2 c x (rename surjectiveIffValuation (pderiv (Sum.inr j)
          (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm (X v)))) := by
      rcases v with g | l | l <;> simp [subst, derivationInProof_2, coordImpl, surjectiveIffValuation, pderiv_X, Pi.single_apply]
    simp only [mulIdentity_366, map_mul, pderiv_mul, map_add, hp, hX, mvPolynomialIdentity_31]

end EvalDerivationCondition

open EvalDerivationCondition in
theorem matrixDependentRingHom : EvalDerivationCondition := by
  intro s r φ R _ 𝓛 c x
  simp only [matrixDependent, matrixMvPolynomial_7]
  rw [RingHom.map_det, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact evalEqDerivation_7 c x j (𝓛.ρ i)

end Arithmetic.FixedDegree
