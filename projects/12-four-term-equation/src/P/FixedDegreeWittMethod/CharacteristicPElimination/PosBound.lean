module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharPCondition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

def submoduleInProof_57 {ι κ : Type} (w : ℝ) (r : Pt p κ (MatrixCoeffCarrier K n ι)) : Submodule K (MatrixCoeffCarrier K n ι) :=
  (submoduleDep_2 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def wittVector_30 : WittVector p (MatrixCoeffCarrier K n (α ⊕ β)) := mvPolynomialWittVector p K (fun a => aevalIdentity p _ K (.inl a)) den

def mvPolynomialInProof_89 : Pt p (α ⊕ β) (MatrixCoeffCarrier K n (α ⊕ β)) :=
  Sum.elim 0 fun l => rel p K n den num l * -wittVector_15 n (wittVector_30 p K n den)

def posBound [Finite α] [Finite β] (t : ℕ) : MatrixCoeffCarrier K n (α ⊕ β) →ₗ[K] MatrixCoeffCarrier K n (α ⊕ β) :=
  ∑ I ∈ depInProof_20 p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((wittVector_30 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - depInProof_2 p I)) *
      ev K _ (mvPolynomialInProof_89 p K n den num) (monomial I 1)) ∘ₗ D p K I

end

end Arithmetic.WittVectorMethod.CharPElimination
