module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.FilterCondition
open MvPolynomial

variable {ι B : Type} [Fintype ι]

def univFilter_21 [DecidableEq B] (β : ι → B) (b : B) (m : ι →₀ ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => β i = b), m i

def mvPolynomialInProof_438 [Fintype B] [DecidableEq B] {R : Type} [CommSemiring R] (β : ι → B) (o : B → ι) (D : B → ℕ)
    (P : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ m ∈ P.support, MvPolynomial.monomial (m + ∑ b, (D b - univFilter_21 β b m) • Finsupp.single (o b) 1) (P.coeff m)

def MvPolynomialSupportCondition_6 : Prop :=
  ∀ (ι B R K : Type) [Fintype ι] [Fintype B] [DecidableEq B] [CommRing R] [Field K] [Algebra R K]
    (β : ι → B) (o : B → ι) (D : B → ℕ) (P : MvPolynomial ι R), (∀ b, β (o b) = b) →
    (∀ m ∈ P.support, ∀ b, univFilter_21 β b m ≤ D b) →
    (∀ y : ι → K, (∀ b, y (o b) ≠ 0) → aeval y (mvPolynomialInProof_438 β o D P) =
      (∏ b, y (o b) ^ D b) * aeval (fun i => y i / y (o (β i))) P) ∧
    (∀ (κ : B → K) (y : ι → K), aeval (fun i => κ (β i) * y i) (mvPolynomialInProof_438 β o D P) =
      (∏ b, κ b ^ D b) * aeval y (mvPolynomialInProof_438 β o D P)) ∧
    (mvPolynomialInProof_438 β o D P).IsHomogeneous (∑ b, D b)

end Arithmetic.AbelianHeights.Dual.FilterCondition
