import P.PureShimuraBounds.ModelsAndOptimalHeights.HyperbolicUniformPointsCondition

set_option autoImplicit false
namespace PureShimuraBounds
open PureShimura

def ForAllDataFrameCondition_4 : Prop := ForAllData fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ) ζ, ModelInProof L J₀ θ M s ζ →
  NumberFieldFinrankCondition_5 L J₀ θ M ζ (towerBound n (ackermannBound s)) (ackermannBound s) ∧ SubmoduleSpanCondition_10 L J₀ θ M (fun ω => ackermannBound (ω + s)) ∧ ClosedFormsCondition_2 L J₀ θ M fun b => ackermannBound^[12] (b + s)

end PureShimuraBounds
