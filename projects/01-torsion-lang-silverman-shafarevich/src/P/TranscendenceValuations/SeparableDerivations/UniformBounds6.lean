import P.TranscendenceValuations.SeparableDerivations.PsiIsTranscendenceBasis
import P.TranscendenceValuations.SeparableDerivations.DEqAdd

set_option autoImplicit false
namespace UniformBounds.IsAlgebraicFieldHomCongrTheory
open DynamicalSetting (AlgebraicClosureCarrier)

theorem uniformBounds_38 : UniformBounds.SubmoduleLamCondition_5 := by
  intro F K S β σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ tb f g M x Ψ a X l e h δ lam W ρ w c c₀ differentiableOnIdentity sub top ch J0Impl submoduleInProof_24 subringInProof_18 hρ γ hγ v hvImpl
  letI : Algebra AlgebraicClosureCarrier K := ((algebraMap F K).comp (algebraMap AlgebraicClosureCarrier F)).toAlgebra
  haveI : IsScalarTower AlgebraicClosureCarrier F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower AlgebraicClosureCarrier K S := IsScalarTower.of_algebraMap_eq fun t =>
    (IsScalarTower.algebraMap_apply AlgebraicClosureCarrier F S t).trans (IsScalarTower.algebraMap_apply F K S _)
  obtain rfl := ch.mon.1
  exact subalgebraInProof_3.algebraMapMemLam tb f g (fun _ m => Submodule.subset_span m) differentiableOnIdentity.one.1 differentiableOnIdentity.mul differentiableOnIdentity.wr differentiableOnIdentity.ext sub top ch.ne.1 ch.ne.2 ch.mem.1 ch.mem.2 ch.mon.2 J0Impl submoduleInProof_24 subringInProof_18.2 hρ γ hγ v hvImpl

end UniformBounds.IsAlgebraicFieldHomCongrTheory
