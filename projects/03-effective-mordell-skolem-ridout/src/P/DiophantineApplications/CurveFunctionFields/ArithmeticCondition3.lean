module
public import P.DiophantineApplications.CurveFunctionFields.Smooth2
public import P.DiophantineApplications.CurveFunctionFields.ArithmeticCondition
public import P.DiophantineApplications.CurveFunctionFields.PlaneModel

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Polynomial IntermediateField Arithmetic.V
open Corollaries.Curves (IsCurveFunctionField)

def CharZeroDerivationCondition_37 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (D : Derivation k K K) (t : K), D t = 1 → ∀ (A : Type) [Fintype A] (s : A → K), (∀ a, RelIndexCondition k t (s a)) →
    ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → ∃ u ∈ V, u⁻¹ ∈ V ∧ D u ≠ 0 ∧
      (∀ a, s a / D u ∈ V) ∧ ∀ a b, (s a * D (s b) - s b * D (s a)) / D u ^ 3 ∈ V

def ValuationSubringAlgebraMapCondition_16 : Prop := ∀ (k K U : Type) [Field k] [Field K] [Algebra k K] (Y : U → Finset K),
  (∀ u, ∀ y ∈ Y u, y ≠ 0) → (∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → ∃ u, ∀ y ∈ Y u, y ∈ V) →
    ∃ Ξ : Finset U, ∀ φ : Ξ → K, (∀ u : Ξ, φ u ∈ Y u.1) →
      ∃ P : MvPolynomial Ξ k, MvPolynomial.constantCoeff P = 0 ∧ MvPolynomial.aeval (fun u : Ξ => (φ u)⁻¹) P = 1

def ArithmeticCondition_591 : Prop := CharZeroDerivationCondition_37 → ValuationSubringAlgebraMapCondition_16 → UniformlyEncardCondition

def ArithmeticCondition_575 : Prop := CharZeroTranscendentalCondition_11 → CharZeroTranscendentalCondition_7 → CharZeroTranscendentalCondition_4 → IdealMvPolynomialCondition_26 → CharZeroDerivationCondition_37

end Arithmetic.CurveFunctionFields
