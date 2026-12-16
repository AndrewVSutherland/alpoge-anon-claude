import P.TranscendenceValuations.CurvePlaces.CutOutInWeight

set_option autoImplicit false
noncomputable section
namespace UniformPoints
open MvPolynomial IntermediateField DynamicalSetting GT
open UniformBounds.GeneralPosition (CutOutInWeight points)

def GenElimCondition (σ : ℕ) (k K : Type) [Field k] [Field K] [Algebra k K] : Prop :=
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ m ≤ σ ∧ g ≠ 0 ∧ Regular D m g ∧ ∀ i, Regular D m (g * z i)
section
variable {k : Type} [Field k] {N : ℕ}
def DominatesImpl (σ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (W : IntermediateField k L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ σ) ∧ b.totalDegree ≤ σ ∧
    W = adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ GenElimCondition σ k W
def ValFrameCondition (B : ℕ) (K : Set k) (X : Set (Fin N → k)) : Prop :=
  ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ points K X, eval x P = 0
end
def UniformlyImpl (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ → ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ → ∀ X : Set (Fin N → k), CutOutInWeight σ X → p σ (G σ) (K : Set k) X

def UniformImpl : Prop := UniformlyImpl fun σ B K X => DominatesImpl σ X → ValFrameCondition B K X
def SmoothImpl : Prop := UniformlyImpl fun {k _ N} _ B K X => ∀ (F : MvPolynomial (Fin N) k) (δ : ℕ), 3 ≤ N → N < δ → F.IsHomogeneous δ →
  (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → X = {x | eval x F = 0} → ValFrameCondition B K X
def UniformlyEncardCondition : Prop := ∀ μ : ℕ → ℕ, Computable μ → UniformlyImpl fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, Irred X Z ∧ ∃ e ≤ B, CutOutInWeight e Z ∧ ¬ DominatesImpl (μ e) Z
def CountImpl : Prop := UniformlyImpl fun {k _ N} σ B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → GenElimCondition σ k (adjoin k (Set.range ξ))) → (points K X).encard ≤ B

def QuantitativeImpl : Prop := UniformImpl ∧ SmoothImpl ∧ UniformlyEncardCondition ∧ CountImpl
end UniformPoints
