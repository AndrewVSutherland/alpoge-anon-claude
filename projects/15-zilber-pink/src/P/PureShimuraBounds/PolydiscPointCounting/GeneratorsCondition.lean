import P.PureShimuraBounds.PolydiscPointCounting.RelativeForm

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds
open PureShimura

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def NcardCutOutInWeightCondition (C : ℕ) (𝒲 : Set (Set (Fin n → ℝ))) : Prop :=
  𝒲.Finite ∧ 𝒲.ncard ≤ C ∧ ∀ W ∈ 𝒲, ∃ Z, CutOutInWeight L J₀ Γ C Z ∧ Comp L J₀ Γ W Z

def CutOutInWeightMaximalCondition (C : ℕ → ℕ) : Prop := ∀ δ V, CutOutInWeight L J₀ Γ δ V →
  NcardCutOutInWeightCondition L J₀ Γ (C δ) {Q | Maximal (fun S => Special L J₀ Γ S ∧ S ⊆ V) Q} ∧
  ∀ S, Subvariety L J₀ Γ V → IsLeast {S | Special L J₀ Γ S ∧ V ⊆ S} S →
    (∃ 𝒲, NcardCutOutInWeightCondition L J₀ Γ (C δ) 𝒲 ∧ (∀ W ∈ 𝒲, W ⊂ V) ∧ ∀ T, Special L J₀ Γ T →
      dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ ⋃₀ 𝒲) ∧
    (dim L J₀ Γ V = 1 → ∃ F : Finset (Fin n → ℝ), F.card ≤ C δ ∧ ∀ T, Special L J₀ Γ T →
      dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S → ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, arithmeticAction γ J ∈ F)

def GeneratorsCondition : Prop := ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  J₀ ∈ pts L → MatrixDerivationCondition L s → Index L J₀ Γ s → CutOutInWeightMaximalCondition L J₀ Γ fun δ => ack 22 (δ + s + 1)

end PureShimuraBounds
