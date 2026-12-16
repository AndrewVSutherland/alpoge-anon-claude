import P.ShafarevichVarieties.GeneralTypeCase.Regular

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open MvPolynomial IntermediateField DynamicalSetting GT

def BGtPrimePrimeSetoidData (p : ∀ (k Ω R : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R], Prop) : Prop :=
  ∀ (k Ω R : Type) [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R], p k Ω R
def NumberFieldHeightOneSpectrum (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] : Prop := ∀ a : R, IsAlgebraic Ω a → a ∈ (⊥ : IntermediateField Ω R)
def PadicAlgClCondition {Ω R L I : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] (ι : I → R →ₐ[Ω] L) : Prop :=
  ⨆ i, (ι i).fieldRange = ⊤ ∧ Algebra.trdeg Ω L = Fintype.card I * Algebra.trdeg Ω R

def GeneralTypeIntermediateField : Prop := BGtPrimePrimeSetoidData fun k Ω R _ _ _ _ _ _ => NumberFieldHeightOneSpectrum Ω R → GeneralType Ω R →
  ∃ n₀, ∀ n ≥ n₀, ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] (ι : Fin n → R →ₐ[Ω] L), PadicAlgClCondition ι →
    ∃ W : IntermediateField k L, GeneralType k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def GeneralTypeIntermediateField_2 : Prop := BGtPrimePrimeSetoidData fun k Ω R _ _ _ _ _ _ => GeneralType k Ω → GeneralType Ω R → GeneralType k R
def IntermediateFieldTrdegCondition : Prop := BGtPrimePrimeSetoidData fun k Ω R _ _ _ _ _ _ => (⊤ : IntermediateField k R).FG → Algebra.trdeg k Ω = 1 →
  ∀ (O : ValuationSubring R) (S : Type) [Field S] [Algebra k S] (φ : O →+* S), Function.Surjective φ → IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k R c, h⟩ = algebraMap k S c) → (∃ t : Ω, algebraMap Ω R t ∉ O) →
    Algebra.trdeg k S = Algebra.trdeg Ω R → GeneralType k S → GeneralType Ω R

section
variable {N : ℕ}
def CutOutInWeightImpl (δ : ℕ) (X : Set (Fin N → AlgebraicClosureCarrier)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) AlgebraicClosureCarrier), (∀ A ∈ T, A.totalDegree ≤ δ) ∧ X = {x | ∀ A ∈ T, eval x A = 0}
def DominatesImpl (δ : ℕ) (X : Set (Fin N → AlgebraicClosureCarrier)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra AlgebraicClosureCarrier L) (ξ : Fin N → L) (a : Fin δ → MvPolynomial (Fin N) AlgebraicClosureCarrier) (b : MvPolynomial (Fin N) AlgebraicClosureCarrier)
    (W : IntermediateField AlgebraicClosureCarrier L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ δ) ∧ b.totalDegree ≤ δ ∧
    W = adjoin AlgebraicClosureCarrier (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ GeneralType AlgebraicClosureCarrier W
def pointsImpl (K : IntermediateField ℚ AlgebraicClosureCarrier) (X : Set (Fin N → AlgebraicClosureCarrier)) : Set (Fin N → AlgebraicClosureCarrier) := {x ∈ X | ∀ i, x i ∈ K}
end
def UniformlyImpl (p : ∀ {N : ℕ}, ℕ → ℕ → IntermediateField ℚ AlgebraicClosureCarrier → Set (Fin N → AlgebraicClosureCarrier) → Prop) : Prop :=
  ∀ N δ d : ℕ, ∃ B, ∀ K : IntermediateField ℚ AlgebraicClosureCarrier, Module.rank ℚ K ≤ d → ∀ X : Set (Fin N → AlgebraicClosureCarrier), CutOutInWeightImpl δ X → p δ B K X

def UniformImpl : Prop := UniformlyImpl fun δ B K X => DominatesImpl δ X →
  ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ pointsImpl K X, eval x P = 0
def UniformlyEncardCondition : Prop := ∀ μ : ℕ → ℕ, UniformlyImpl fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ pointsImpl K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, Irred X Z ∧ ∃ e ≤ B, CutOutInWeightImpl e Z ∧ ¬ DominatesImpl (μ e) Z
def CountImpl : Prop := UniformlyImpl fun {N} _ B K X => (∀ (L : Type) [Field L] [Algebra AlgebraicClosureCarrier L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → GeneralType AlgebraicClosureCarrier (adjoin AlgebraicClosureCarrier (Set.range ξ))) → (pointsImpl K X).encard ≤ B
def NumberFieldPolynomialCondition_8 : Prop := ∀ δ d : ℕ, ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (q : Polynomial K), Module.finrank ℚ K ≤ d →
  Squarefree q → q.natDegree ∈ Set.Icc 5 δ → {p : K × K | p.2 ^ 2 = q.eval p.1}.encard ≤ B

def SubComapBoundInfLeDepData : Prop := GeneralTypeIntermediateField ∧ GeneralTypeIntermediateField_2 ∧ IntermediateFieldTrdegCondition
def QuantitativeImpl : Prop := SubComapBoundInfLeDepData ∧ UniformImpl ∧ UniformlyEncardCondition ∧ CountImpl ∧ NumberFieldPolynomialCondition_8

end UniformBounds
