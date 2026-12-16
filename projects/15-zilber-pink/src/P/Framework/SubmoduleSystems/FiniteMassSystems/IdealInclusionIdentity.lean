module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.AppUltrafilter
public import P.Framework.SubmoduleSystems.FiniteMassSystems.FiniteMassSubmoduleSystemLaxHom

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework.UltrafilterLeNhdsLimTheory
universe u
open FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → FiniteMassSubmoduleSystem.{u} R}
  {N N' : FiniteMassSubmoduleSystem.{u} R}
  (U : UltrafilterSubmoduleSystemProduct 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem idealInclusionIdentity_33 (U' : UltrafilterSubmoduleSystemProduct 𝒰 M' N') {φ : ∀ i, (M i).toSubmoduleSystem.Hom (M' i).toSubmoduleSystem}
    (h : ∀ᶠ i in (𝒰 : Filter I), SubAppCondition (φ i)) (S : ∀ i, (M i).Sub ι) :
    rank (U'.idealInclusion fun i => (φ i).app ι (S i)) = rank (U.idealInclusion S) := by
  rw [U'.idealInclusionIdentity_3, U.idealInclusionIdentity_3]
  exact tendstoGtIdentity (h.mono fun i hi => hi ι (S i))

theorem idealInclusionBound_5 (U' : UltrafilterSubmoduleSystemProduct 𝒰 M' N') {φ : ∀ i, (M i).toSubmoduleSystem.Hom (M' i).toSubmoduleSystem}
    (h : ∀ᶠ i in (𝒰 : Filter I), SubAppCondition (φ i)) {S T : ∀ i, (M i).Sub ι} (l : U.idealInclusion S ≤ U.idealInclusion T) :
    U'.idealInclusion (fun i => (φ i).app ι (S i)) ≤ U'.idealInclusion fun i => (φ i).app ι (T i) := by
  rw [← inf_eq_left]
  refine eq_of_le_of_not_lt inf_le_left fun hlt => (strictMono_rank hlt).ne ?_
  rw [← U'.idealInclusionIdentity_2, idealInclusionIdentity_33 U U' h, ← inf_eq_left.2 l, ← U.idealInclusionIdentity_2, ← idealInclusionIdentity_33 U U' h]
  congr 2
  exact funext fun i => (((φ i).app ι).map_inf' _ _).symm

theorem idealInclusionIdentity_19 (U' : UltrafilterSubmoduleSystemProduct 𝒰 M' N') {φ : ∀ i, (M i).toSubmoduleSystem.Hom (M' i).toSubmoduleSystem}
    (h : ∀ᶠ i in (𝒰 : Filter I), SubAppCondition (φ i)) {S T : ∀ i, (M i).Sub ι} (e : U.idealInclusion S = U.idealInclusion T) :
    U'.idealInclusion (fun i => (φ i).app ι (S i)) = U'.idealInclusion fun i => (φ i).app ι (T i) :=
  le_antisymm (idealInclusionBound_5 U U' h e.le) (idealInclusionBound_5 U U' h e.ge)

end ArithmeticProofFramework.UltrafilterLeNhdsLimTheory
