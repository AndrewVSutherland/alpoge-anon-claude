module
public import P.NumberFieldHouses.WeightedWittVectors.MvPolynomialMvPolynomialCondition

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

def CardPrimeCondition_6 : Prop := PrimeCharPCondition_15 → PrimeSubmoduleCondition_2 → MvPolynomialIsHomogeneousCondition_16 →
  ∀ q s l m κ d r k : ℕ, 1 ≤ d → 1 ≤ q → 2 ≤ r → cardInProof d q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (L : LocalResolutionData p (ResidueGeometry.PrimeFieldClosure p) d q)
    (h : Fin d → MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ) → ∀ j < d,
    grpOver p (arithmeticInProof_34 d r m) _ (mvPolynomialInProof_43 (ResidueGeometry.PrimeFieldClosure p) d r (submoduleMaxBeta q s l m) (submoduleMaxBeta_3 d q s l m κ) h δ (j + 1)) ∈
      (Submodule.span (ResidueGeometry.PrimeFieldClosure p)
          {(∏ i, grpOver p (arithmeticInProof_34 d r m) (ResidueGeometry.PrimeFieldClosure p) (X (IhCases.polynomialMvPolynomial_4, i))) ^ submoduleMaxBeta_3 d q s l m κ (j + 1)} ⊔
        submoduleInProof_128 p (ResidueGeometry.PrimeFieldClosure p) d r m k (L.evalEqZero_4 r (submoduleMaxBeta_2 q m)) ⊔
        Submodule.span (ResidueGeometry.PrimeFieldClosure p)
          {grpOver p (arithmeticInProof_34 d r m) _ (mvPolynomialInProof_43 (ResidueGeometry.PrimeFieldClosure p) d r (submoduleMaxBeta q s l m) (submoduleMaxBeta_3 d q s l m κ) h δ j)}) *
      submoduleDep p (arithmeticInProof_34 d r m) _ 1 ((cardInProof d q r s l m κ / 2 : ℕ) : ℝ)

def PrimeMvPolynomialCondition_38 : Prop :=
  ∀ (q s l m κ d r : ℕ), 1 ≤ d → 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ), (∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ) →
    ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) → ∀ j, 1 ≤ j → j ≤ d →
      grpOver p (arithmeticInProof_34 d r m) K (mvPolynomialInProof_43 K d r (submoduleMaxBeta q s l m) (submoduleMaxBeta_3 d q s l m κ) h δ j) ∈
              submoduleDep p (arithmeticInProof_34 d r m) K 1 (cardInProof d q r s l m κ : ℝ) ∧
        grpOver p (arithmeticInProof_34 d r m) K (mvPolynomialInProof_43 K d r (submoduleMaxBeta q s l m) (submoduleMaxBeta_3 d q s l m κ) h δ j) ∈
          submoduleDep p (arithmeticInProof_34 d r m) K (fun x => τ x.1) (inlInProof_4 d q r s l m κ τ j)

end Arithmetic.BinaryForms.WittVectorWeights
