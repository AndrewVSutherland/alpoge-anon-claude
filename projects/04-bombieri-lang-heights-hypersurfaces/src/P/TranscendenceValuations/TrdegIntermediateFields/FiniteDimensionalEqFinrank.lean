import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.TrdegIntermediateFields.Tower

set_option autoImplicit false
namespace UniformPoints.AdjoinXAddOneMulTheory.C
open DynamicalSetting (AlgebraicClosureCarrier)

theorem finiteDimensionalEqFinrank : UniformPoints.C.SubmoduleLamCondition := by
  intro F K S β σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ tb f g N x Ψ ι τ Θ a b u m w lam W ac hValueNeZero_37 ⟨o, top, q, X, ch, evalEqFderiv⟩ hb subringInProof_18
  letI : Algebra AlgebraicClosureCarrier K := ((algebraMap F K).comp (algebraMap AlgebraicClosureCarrier F)).toAlgebra
  haveI : IsScalarTower AlgebraicClosureCarrier F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower AlgebraicClosureCarrier K S := IsScalarTower.of_algebraMap_eq fun t =>
    (IsScalarTower.algebraMap_apply AlgebraicClosureCarrier F S t).trans (IsScalarTower.algebraMap_apply F K S _)
  exact rangeEqIdeal ac.one.1 ac.mul tb f g ac.ext ac.one.2.1 ac.one.2.2 hValueNeZero_37 o top (fun _ => rfl) ch evalEqFderiv hb subringInProof_18.2

end UniformPoints.AdjoinXAddOneMulTheory.C
