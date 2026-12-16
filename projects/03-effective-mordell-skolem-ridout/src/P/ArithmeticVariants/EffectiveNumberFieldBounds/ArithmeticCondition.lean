module
public import P.ArithmeticVariants.SharpInequalityAssembly.HeightTransfer

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.AlgebraicClosureTotalDegreePowTheory
open MvPolynomial AbcStatement Arithmetic.V.EffectiveForm
open Fintype (card)

def inlInr_66 {γ ι : Type} : γ ⊕ Option ι → (γ ⊕ Unit) ⊕ ι
  | .inl j => .inl (.inl j)
  | .inr none => .inl (.inr ())
  | .inr (some i) => .inr i

def CharZeroMvPolynomialCondition_14 : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [CharZero F]
  (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ Option ι) ℤ) (c : γ → F), card (Option ι) ≤ M → (∀ i, Bounded g (Y i)) →
  (∃ t : ℕ, t ≤ Arithmetic.PolynomialElimination.arithmeticInProof_13 M g ∧ Arithmetic.PolynomialElimination.AevalElimCondition (fun i => rename inlInr_66 (Y i))
      (algebraMap F (AlgebraicClosure F) ∘ Sum.elim c fun _ => (t : F))) ∨
    ∃ P : Polynomial (MvPolynomial γ ℤ), P.natDegree ≤ Arithmetic.PolynomialElimination.arithmeticInProof_13 M g ∧
      (∀ k, Bounded (Arithmetic.PolynomialElimination.arithmeticInProof_13 M g) (P.coeff k)) ∧ P.map (aeval c).toRingHom ≠ 0 ∧
      ∀ y : Option ι → AlgebraicClosure F, (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) →
        Polynomial.aeval (y none) (P.map (aeval c).toRingHom) = 0

def ArithmeticCondition_480 : Prop := Arithmetic.PolynomialElimination.CharZeroIsAlgClosedCondition_29 → CharZeroMvPolynomialCondition_14

def CharZeroMvPolynomialCondition_69 : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [CharZero F] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F), card ι ≤ M → (∀ i, Bounded g (Y i)) →
  Arithmetic.PolynomialElimination.AevalElimCondition Y (algebraMap F (AlgebraicClosure F) ∘ c) →
  ∃ (y : ι → AlgebraicClosure F) (n : ι → ℕ) (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
    (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) ∧ ∀ l, n l ≤ Arithmetic.PolynomialElimination.arithmeticInProof_13 M g ∧
      (y l = n l ∨ ((P l).natDegree ≤ Arithmetic.PolynomialElimination.arithmeticInProof_13 M g ∧
        (∀ k, Bounded (Arithmetic.PolynomialElimination.arithmeticInProof_13 M g) ((P l).coeff k)) ∧
        (P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom ≠ 0 ∧
        Polynomial.aeval (y l) ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom) = 0))

def ArithmeticVariantsCondition_56 : Prop := CharZeroMvPolynomialCondition_14 → CharZeroMvPolynomialCondition_69

def NumberFieldPolynomialCondition_24 : Prop := ∀ (γ F : Type) [Fintype γ] [Field F] [NumberField F] (B : ℕ)
  (P : Polynomial (MvPolynomial γ ℤ)) (c : γ → F) (α : F), (∀ k, Bounded B (P.coeff k)) → P.map (aeval c).toRingHom ≠ 0 →
  (P.map (aeval c).toRingHom).eval α = 0 → ht α ≤ (B + 1) * (1 + ∑ j, ht (c j))

def ArithmeticCondition_570 : Prop := CharZeroMvPolynomialCondition_69 → NumberFieldPolynomialCondition_24 → Arithmetic.PolynomialElimination.EtaleCoordinatesDerivationCondition_2

end Arithmetic.Variants.Toolkit.ParameterDependence.AlgebraicClosureTotalDegreePowTheory
