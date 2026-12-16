import P.TranscendenceValuations.TrdegIntermediateFields.Quantitative

set_option autoImplicit false
noncomputable section
namespace UniformBounds.GeneralPosition
open MvPolynomial IntermediateField DynamicalSetting GT

section
variable {k : Type} [Field k] {N : ℕ}
def CutOutInWeight (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ δ) ∧ X = {x | ∀ A ∈ T, eval x A = 0}
def Dominates (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (a : Fin δ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (W : IntermediateField k L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ δ) ∧ b.totalDegree ≤ δ ∧
    W = adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ GeneralType k W
def points (K : Set k) (X : Set (Fin N → k)) : Set (Fin N → k) := {x ∈ X | ∀ i, x i ∈ K}
end
def UniformlyImpl (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N δ d : ℕ), ∃ B, ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ d → ∀ X : Set (Fin N → k), CutOutInWeight δ X → p δ B (K : Set k) X

def UniformImpl : Prop := UniformlyImpl fun δ B K X => Dominates δ X →
  ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ points K X, eval x P = 0
def UniformlyEncardCondition : Prop := ∀ μ : ℕ → ℕ, UniformlyImpl fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, Irred X Z ∧ ∃ e ≤ B, CutOutInWeight e Z ∧ ¬ Dominates (μ e) Z
def CountImpl : Prop := UniformlyImpl fun {k _ N} _ B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → GeneralType k (adjoin k (Set.range ξ))) → (points K X).encard ≤ B
def MvPolynomialIdealCondition_2 : Prop := ∀ (ι ν : Type) [Fintype ι] [Fintype ν] (T : Set (MvPolynomial (ι ⊕ ν) ℚ)) (𝔭 : Ideal (MvPolynomial ι ℚ)), 𝔭.IsPrime →
  ∃ s ∉ 𝔭, ∃ g : Prop, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (c : ι → k), (∀ P ∈ 𝔭, aeval c P = 0) → aeval c s ≠ 0 →
    ∀ (L : Type) [Field L] [Algebra k L] (ξ : ν → L), (∀ P : MvPolynomial ν k, aeval ξ P = 0 ↔ ∀ x, (∀ A ∈ T, aeval (Sum.elim c x) A = 0) → eval x P = 0) →
      (GeneralType k (adjoin k (Set.range ξ)) ↔ g)

def QuantitativeImpl : Prop := UniformImpl ∧ UniformlyEncardCondition ∧ CountImpl

end UniformBounds.GeneralPosition
