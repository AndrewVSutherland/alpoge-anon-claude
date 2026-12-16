import P.PureShimuraVarieties.LieLattices.LieLattice

set_option autoImplicit false
noncomputable section
namespace PureShimura

def CardDimCondition : Prop :=
  ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ pts L → DimCondition L J₀ Γ →
    WellDefined L J₀ Γ ∧ ∀ V, Subvariety L J₀ Γ V → {Q | Maximal (fun S => Special L J₀ Γ S ∧ S ⊆ V) Q}.Finite ∧
      ∀ S, Special L J₀ Γ S → S ⊆ V → ∃ Q, Maximal (fun S => Special L J₀ Γ S ∧ S ⊆ V) Q ∧ S ⊆ Q

end PureShimura
