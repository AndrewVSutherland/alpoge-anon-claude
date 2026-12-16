import Mathlib
set_option autoImplicit false

noncomputable section
namespace MatrixDetCondition_4
open MvPolynomial Filter

abbrev valuationSubringInProof (K : Type) [Field K] := MvPolynomial (Fin 2) K
abbrev valuationSubringArithmeticAction (K : Type) [Field K] := valuationSubringInProof K ≃ₐ[K] valuationSubringInProof K
section
variable {K : Type} [Field K]
def arithmeticActionImpl (f : valuationSubringArithmeticAction K) (x : Fin 2 → K) : Fin 2 → K := fun i => eval x (f (X i))
def asIdealEqP (f : valuationSubringArithmeticAction K) : ℕ := max (f (X 0)).totalDegree (f (X 1)).totalDegree
def PeriodicPtsArithmeticActionCondition (f : valuationSubringArithmeticAction K) : Prop := ¬ ∃ c, ∀ n : ℕ, asIdealEqP (f ^ n) ≤ c
def PderivGtCondition (f : valuationSubringArithmeticAction K) : Set (Fin 2 → K) := Function.periodicPts (arithmeticActionImpl f)
def AevalMatrixCondition (P : valuationSubringInProof K) : Set (Fin 2 → K) := {x | eval x P = 0}
def FixedPointsArithmeticActionCondition (f : valuationSubringArithmeticAction K) (C : Set (Fin 2 → K)) : Prop :=
  ∃ (σ : valuationSubringArithmeticAction K) (l : ℕ), 0 < l ∧ σ * σ = 1 ∧ σ * f ^ l * σ = (f ^ l)⁻¹ ∧ Function.fixedPoints (arithmeticActionImpl σ) = C
def CommuteIsHomogeneousCondition (f g : valuationSubringArithmeticAction K) : Prop := ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ f ^ m = g ^ n
def FormsNcardCondition (f g : valuationSubringArithmeticAction K) (S : Set (Fin 2 → K)) : Prop :=
  ∃ T : Finset (valuationSubringInProof K), (∀ P ∈ T, Irreducible P ∧ FixedPointsArithmeticActionCondition f (AevalMatrixCondition P) ∧ FixedPointsArithmeticActionCondition g (AevalMatrixCondition P)) ∧ (S \ ⋃ P ∈ T, AevalMatrixCondition P).Finite
end

def DimConditionCondition_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (f : valuationSubringArithmeticAction K), PeriodicPtsArithmeticActionCondition f →
  ∀ P : valuationSubringInProof K, Irreducible P → ((PderivGtCondition f ∩ AevalMatrixCondition P).Infinite ↔ FixedPointsArithmeticActionCondition f (AevalMatrixCondition P))
def CharZeroIsAlgClosedCondition_97 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (f g : valuationSubringArithmeticAction K), PeriodicPtsArithmeticActionCondition f → PeriodicPtsArithmeticActionCondition g →
  (¬ CommuteIsHomogeneousCondition f g ↔ FormsNcardCondition f g (PderivGtCondition f ∩ PderivGtCondition g))

abbrev AlgebraicClosureCarrier : Type := AlgebraicClosure ℚ
def heightImpl (x : Fin 2 → AlgebraicClosureCarrier) : ℝ := ∑ i, NumberField.absLogHeight₁ (x i)
def small (f : valuationSubringArithmeticAction AlgebraicClosureCarrier) (ε : ℝ) : Set (Fin 2 → AlgebraicClosureCarrier) :=
  {x | ∃ᶠ n : ℕ in atTop, heightImpl (arithmeticActionImpl (f ^ n) x) + heightImpl (arithmeticActionImpl (f ^ n)⁻¹ x) ≤ ε * asIdealEqP (f ^ n)}
def DimConditionCondition : Prop := ∀ f : valuationSubringArithmeticAction AlgebraicClosureCarrier, PeriodicPtsArithmeticActionCondition f → ∀ P : valuationSubringInProof AlgebraicClosureCarrier, Irreducible P → ¬ FixedPointsArithmeticActionCondition f (AevalMatrixCondition P) →
  ∃ ε > 0, (small f ε ∩ AevalMatrixCondition P).Finite
def SmallCondition : Prop := ∀ f g : valuationSubringArithmeticAction AlgebraicClosureCarrier, PeriodicPtsArithmeticActionCondition f → PeriodicPtsArithmeticActionCondition g → ¬ CommuteIsHomogeneousCondition f g → ∃ ε > 0, FormsNcardCondition f g (small f ε ∩ small g ε)

end MatrixDetCondition_4
