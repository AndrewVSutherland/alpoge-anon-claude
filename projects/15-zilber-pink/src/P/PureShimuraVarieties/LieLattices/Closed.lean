import Mathlib

noncomputable section
namespace SiegelModularVarieties
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev Pt (g : ℕ) := Matrix (Fin g) (Fin g) ℂ
abbrev matrixSymplecticGroup (g : ℕ) (R : Type) := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R
abbrev submoduleAddSubmonoid (g : ℕ) := symplecticGroup (Fin g) ℤ

variable {g : ℕ}

def pNeEval (g : ℕ) : Set (Pt g) := {τ | τ.IsSymm ∧ (τ.map im).PosDef}

def den (γ : matrixSymplecticGroup g ℤ) (τ : Pt g) : Pt g :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂

def arithmeticActionImpl (γ : matrixSymplecticGroup g ℤ) (τ : Pt g) : Pt g :=
  ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) * (den γ τ)⁻¹

structure IsFormImpl (Γ : Subgroup (submoduleAddSubmonoid g)) (k : ℕ) (f : Pt g → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ pNeEval g}
  inv : ∀ γ ∈ Γ, ∀ τ ∈ pNeEval g, f (arithmeticActionImpl γ.1 τ) = (den γ.1 τ).det ^ k * f τ
  bdd : ∀ (γ : submoduleAddSubmonoid g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ pNeEval g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef →
      ‖f (arithmeticActionImpl γ.1 τ)‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k

def formsImpl (Γ : Subgroup (submoduleAddSubmonoid g)) : Set (Pt g → ℂ) := {f | ∃ k, IsFormImpl Γ k f}

section
variable (𝓕 : Set (Pt g → ℂ)) (Γ : Subgroup (submoduleAddSubmonoid g))

def ClosedImpl (W : Set (Pt g)) : Prop := ∃ T ⊆ 𝓕, W = {τ ∈ pNeEval g | ∀ f ∈ T, f τ = 0}

def ClosedCondition (W : Set (Pt g)) : Prop :=
  ClosedImpl 𝓕 W ∧ W.Nonempty ∧ ∀ A B, ClosedImpl 𝓕 A → ClosedImpl 𝓕 B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

def monotoneInProof_2 (W : Set (Pt g)) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set (Pt g), StrictMono c ∧ ∀ i, ClosedCondition 𝓕 (c i) ∧ c i ⊆ W}

def dim (W : Set (Pt g)) : ℕ := sSup (monotoneInProof_2 𝓕 W)

def OfRealFromRowsCondition (τ : Pt g) (J : matrixSymplecticGroup g ℝ) : Prop :=
  J.map ofReal * fromRows τ (1 : Pt g) = I • fromRows τ (1 : Pt g)

def submoduleInProof_81 (U : Set (matrixSymplecticGroup g ℚ)) : Submodule ℝ (matrixSymplecticGroup g ℝ) :=
  Submodule.span ℝ ((fun A : matrixSymplecticGroup g ℚ => A.map (Rat.cast : ℚ → ℝ)) '' U)

def existsSurjectiveMapRingHom (𝔥 : LieSubalgebra ℚ (matrixSymplecticGroup g ℚ)) : Set (Pt g) :=
  {τ ∈ pNeEval g | ∃ J ∈ submoduleInProof_81 (𝔥 : Set (matrixSymplecticGroup g ℚ)), OfRealFromRowsCondition τ J}

def ArithmeticActionCondition (S : Set (Pt g)) : Prop :=
  ∃ 𝔥, (existsSurjectiveMapRingHom 𝔥).Nonempty ∧ S = {τ | ∃ γ ∈ Γ, ∃ τ' ∈ existsSurjectiveMapRingHom 𝔥, τ = arithmeticActionImpl γ.1 τ'}

def polynomialMvPolynomial_2 (W : Set (Pt g)) : ℤ :=
  (sInf {n | ∃ S, ArithmeticActionCondition Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} : ℕ) - (dim 𝓕 W : ℤ)

def ClosedConditionCondition (V W : Set (Pt g)) : Prop :=
  ClosedCondition 𝓕 W ∧ W ⊆ V ∧
    ∀ W', ClosedCondition 𝓕 W' → W ⊂ W' → W' ⊆ V → polynomialMvPolynomial_2 𝓕 Γ W < polynomialMvPolynomial_2 𝓕 Γ W'

def MaximalClosedConditionCondition (S V W : Set (Pt g)) : Prop :=
  ∃ T, ArithmeticActionCondition Γ T ∧ T ⊆ S ∧ Maximal (fun Y => ClosedCondition 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim 𝓕 V + dim 𝓕 T < dim 𝓕 W + dim 𝓕 S

def ClosedConditionCondition_2 : Prop := ∀ V, ClosedCondition 𝓕 V → {W | ClosedConditionCondition 𝓕 Γ V W}.Finite

def ClosedConditionCondition_3 : Prop :=
  ∀ S V, ArithmeticActionCondition Γ S → ClosedCondition 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set (Pt g)), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, MaximalClosedConditionCondition 𝓕 Γ S V Q) ∧ ∀ W, MaximalClosedConditionCondition 𝓕 Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def ClosedConditionArithmeticAction : Prop :=
  (∀ τ ∈ pNeEval g, ClosedCondition 𝓕 {τ' | ∃ γ ∈ Γ, τ' = arithmeticActionImpl γ.1 τ}) ∧
  (∀ S, ArithmeticActionCondition Γ S → ClosedCondition 𝓕 S) ∧
  IsGreatest (monotoneInProof_2 𝓕 (pNeEval g)) (g * (g + 1) / 2) ∧
  ∀ W, ClosedCondition 𝓕 W → ∃ S, IsLeast {S | ArithmeticActionCondition Γ S ∧ W ⊆ S} S

end

def ToBlocksCondition (Γ : Subgroup (submoduleAddSubmonoid g)) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ γ : submoduleAddSubmonoid g, (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

def SubgroupFormsCondition : Prop :=
  ∀ (g : ℕ) (Γ : Subgroup (submoduleAddSubmonoid g)), ToBlocksCondition Γ →
    ClosedConditionArithmeticAction (formsImpl Γ) Γ ∧ ClosedConditionCondition_2 (formsImpl Γ) Γ ∧ ClosedConditionCondition_3 (formsImpl Γ) Γ

def SubgroupFormsCondition_2 : Prop :=
  ∀ (g : ℕ) (Γ : Subgroup (submoduleAddSubmonoid g)), ToBlocksCondition Γ → ClosedConditionArithmeticAction (formsImpl Γ) Γ ∧
    ∀ V, ClosedCondition (formsImpl Γ) V → dim (formsImpl Γ) V = 1 → {W | ClosedConditionCondition (formsImpl Γ) Γ V W}.Finite

end SiegelModularVarieties
