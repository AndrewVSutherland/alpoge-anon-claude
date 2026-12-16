import P.PureShimuraBounds.ModelsAndOptimalHeights.OptimalHeights

set_option autoImplicit false
namespace PureShimuraBounds
open PureShimura

def AnyModelBoundsWithEqns : Prop := ForAllData fun {n} L J₀ M s => ∀ Γ, Index L J₀ Γ s → ∀ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ) ζ,
  ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) s ζ → ∃ ξ, ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) (ackermannBound s) ξ ∧
    ModelBound L J₀ θ Γ ξ (towerBound n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s)) ∧ SubMembershipArithmeticAction_4 L J₀ θ M (fun ω => ackermannBound (ω + ackermannBound s)) ∧
      OptimalHeights L J₀ θ Γ fun b => ackermannBound^[12] (b + s)

end PureShimuraBounds
