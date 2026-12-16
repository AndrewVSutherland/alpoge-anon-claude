import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition4
import P.NumberFieldHouses.CandidateOrderBounds.MaxCandidateOrder

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.modularFormCard Arithmetic.BinaryForms

def elimInl (r : ℕ) : BinaryForms.IhCases r → ArithmeticAllDegreesFormCarrier r :=
  Sum.elim (fun i => Sum.inl ((5 : Fin 10).succAbove i)) Sum.inr

def inlInProof_19 (r : ℕ) : ℕ → ArithmeticAllDegreesFormCarrier r
  | 0 => .inl 7
  | _ + 1 => .inl 0

def submoduleInProof_151 (q s l m κ : ℕ) : ℕ → ℕ
  | 0 => submoduleInProof_77 s l m
  | _ + 1 => submoduleMaxBeta_3 1 q s l m κ 1

def mvPolynomialInProof_67 {R : Type} [CommRing R] {q : ℕ} (g₀ : R) (θ : Fin q → R) : MvPolynomial (Fin 2) R :=
  C g₀ * ∏ v, (X 1 - C (θ v) * X 0)

def PrimeIsUnitCondition : Prop :=
  ∀ q s l m κ r k : ℕ, PrimeInfiniteCondition_2 q s l m κ → 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l →
      cardInProof 1 q r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : WittVectorSubfieldCarrier p) (θ : Fin q → WittVectorSubfieldCarrier p) (s₀ n₀ M : WittVectorSubfieldCarrier p),
        IsUnit g₀ →
      Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
      ∀ τ : ArithmeticAllDegreesFormCarrier r → ℝ, (∀ x, 0 ≤ τ x) →
      ∃ E : ℕ, grpOver p (fun _ : ArithmeticAllDegreesFormCarrier r => m + 1) (ResidueGeometry.PrimeFieldClosure p) (X (.inl 0) ^ E) ∈
        submoduleSubfield_6 p (m + 1) k (mvPolynomialInProof_33 r (submoduleMaxBeta_2 q m) (mvPolynomialInProof_67 g₀ θ) s₀ n₀ M) (inlInProof_19 r)
          (submoduleInProof_151 q s l m κ) τ (inlInProof_4 1 q r s l m κ (τ ∘ elimInl r)) 2

end Arithmetic.AllDegreesForm.BinaryForms
