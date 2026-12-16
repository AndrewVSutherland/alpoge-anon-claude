module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.AppUltrafilter
public import P.Framework.SubmoduleSystems.FiniteMassSystems.LipschitzWith
public import P.Framework.SubmoduleSystems.FiniteMassSystems.MvPolynomialIffHyperfilter
import P.Framework.SubmoduleSystems.FiniteMassSystems.IdealInclusionIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → FiniteMassSubmoduleSystem.{u} R}
  {N N' : FiniteMassSubmoduleSystem.{u} R}
  (U : UltrafilterSubmoduleSystemProduct 𝒰 M N)
open RadialMetricAction
abbrev mvPolynomialIffHyperfilter (x : ∀ i, (M i).F) : N.F := (U.subInProof_35 Unit).mvPolynomialIffHyperfilter x
private def subInProof_86 (U' : UltrafilterSubmoduleSystemProduct 𝒰 M' N') (φ : ∀ i, (M i).toSubmoduleSystem.Hom (M' i).toSubmoduleSystem) (ι : Type)
    [Fintype ι] (A : N.Sub ι) : N'.Sub ι :=
  U'.idealInclusion fun i => (φ i).app ι ((U.surjectiveComap A).choose i)
private theorem idealInclusionIdentity_37 (U' : UltrafilterSubmoduleSystemProduct 𝒰 M' N') {φ : ∀ i, (M i).toSubmoduleSystem.Hom (M' i).toSubmoduleSystem}
    (h : ∀ᶠ i in (𝒰 : Filter I), SubAppCondition (φ i)) {ι : Type} [Fintype ι] (S : ∀ i, (M i).Sub ι) :
    U.subInProof_86 U' φ ι (U.idealInclusion S) = U'.idealInclusion fun i => (φ i).app ι (S i) :=
  UltrafilterLeNhdsLimTheory.idealInclusionIdentity_19 U U' h (U.surjectiveComap _).choose_spec
private def subschemeMapOfComap (U' : UltrafilterSubmoduleSystemProduct 𝒰 M' N') {φ : ∀ i, (M i).toSubmoduleSystem.Hom (M' i).toSubmoduleSystem}
    (h : ∀ᶠ i in (𝒰 : Filter I), SubAppCondition (φ i)) : N.toSubmoduleSystem.Hom N'.toSubmoduleSystem where
  app ι _ :=
    { toFun := U.subInProof_86 U' φ ι
      map_sup' := U.surjectiveComap.forall₂.2 fun S T => by
        simp [← U.idealInclusionIdentity, U.idealInclusionIdentity_37 U' h, ← U'.idealInclusionIdentity, Pi.sup_def]
      map_inf' := U.surjectiveComap.forall₂.2 fun S T => by
        simp [← U.idealInclusionIdentity_2, U.idealInclusionIdentity_37 U' h, ← U'.idealInclusionIdentity_2, Pi.inf_def]
      map_top' := by simp [← U.idealInclusionEqTop, U.idealInclusionIdentity_37 U' h, ← U'.idealInclusionEqTop, Pi.top_def]
      map_bot' := by simp [← U.clsEqBot, U.idealInclusionIdentity_37 U' h, ← U'.clsEqBot, Pi.bot_def] }
  app_map t := U.surjectiveComap.forall.2 fun S => by
    simp [← U.idealInclusionIdentity_4, U.idealInclusionIdentity_37 U' h, ← U'.idealInclusionIdentity_4, (φ _).app_map]
  app_comap t := U.surjectiveComap.forall.2 fun S => by
    simp [← U.idealInclusionIdentity_6, U.idealInclusionIdentity_37 U' h, ← U'.idealInclusionIdentity_6, (φ _).app_comap]
theorem toRingHomEqAlgebraMap (U' : UltrafilterSubmoduleSystemProduct 𝒰 M' N') (φ : ∀ i, (M i).toSubmoduleSystem.Hom (M' i).toSubmoduleSystem)
    (h : ∀ᶠ i in (𝒰 : Filter I), SubAppCondition (φ i)) : ∃ Φ : N.toSubmoduleSystem.Hom N'.toSubmoduleSystem, SubAppCondition Φ ∧
      ∀ ι [Fintype ι] S, Φ.app ι (U.idealInclusion S) = U'.idealInclusion fun i => (φ i).app ι (S i) := by
  refine ⟨U.subschemeMapOfComap U' h, fun ι _ => U.surjectiveComap.forall.2 fun S => ?_,
    fun _ _ => U.idealInclusionIdentity_37 U' h⟩
  simpa [subschemeMapOfComap, U.idealInclusionIdentity_37 U' h, U.idealInclusionIdentity_3, U'.idealInclusionIdentity_3] using
    tendstoGtIdentity (h.mono fun i hi => hi ι (S i))
private theorem appEqIdealInclusion_3 {G : Type} [Group G] (φ : G → ∀ i, (M i).toSubmoduleSystem.Hom (M i).toSubmoduleSystem)
    (hk : ∀ g i, SubAppCondition (φ g i)) (h1 : ∀ i ι [Fintype ι] A, (φ 1 i).app ι A = A)
    (hm : ∀ g g' i ι [Fintype ι] A, (φ (g * g') i).app ι A = (φ g i).app ι ((φ g' i).app ι A)) :
    ∃ b : ClosedAppSubAppData G N, ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.idealInclusion S) = U.idealInclusion fun i => (φ g i).app ι (S i) := by
  choose Φ hHouseIdentity_2 hΦ using fun g => U.toRingHomEqAlgebraMap U (φ g) (.of_forall (hk g))
  exact ⟨{ hom := Φ, logLeNatAbs := hHouseIdentity_2
           one := fun ι _ => U.surjectiveComap.forall.2 fun S => by simp [hΦ, h1]
           mul := fun g g' ι _ => U.surjectiveComap.forall.2 fun S => by simp [hΦ, hm] }, hΦ⟩
theorem subEqApp {G : I → Type} [∀ i, Group (G i)] (a : ∀ i, ClosedAppSubAppData (G i) (M i)) :
    ∃ b : ClosedAppSubAppData (∀ i, G i) N, ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.idealInclusion S) = U.idealInclusion fun i => ((a i).hom (g i)).app ι (S i) :=
  U.appEqIdealInclusion_3 (G := ∀ i, G i) (fun g i => (a i).hom (g i)) (fun g i => (a i).coneStep (g i))
    (fun i ι _ A => (a i).one ι A) (fun g g' i ι _ A => (a i).mul (g i) (g' i) ι A)
theorem appEqIdealInclusion {G : Type} [Group G] (a : ∀ i, ClosedAppSubAppData G (M i)) : ∃ b : ClosedAppSubAppData G N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.idealInclusion S) = U.idealInclusion fun i => ((a i).hom g).app ι (S i) :=
  U.appEqIdealInclusion_3 (G := G) (fun g i => (a i).hom g) (fun g i => (a i).coneStep g)
    (fun i ι _ A => (a i).one ι A) (fun g g' i ι _ A => (a i).mul g g' ι A)
theorem clsIdentity_2 (U' : UltrafilterSubmoduleSystemProduct 𝒰 M' N') (d : ∀ i, LaxHom (M i) (M' i)) : ∃ D : LaxHom N N',
    ∀ ι [Fintype ι] S, D.app ι (U.idealInclusion S) = U'.idealInclusion fun i => (d i).app ι (S i) := by
  choose F hF _ using fun ι (_ : Fintype ι) => (U.subInProof_35 ι).injectiveEqIsPushout (U'.subInProof_35 ι)
    (fun i => (d i).app ι) 1 (.of_forall fun i => ⟨(d i).app ι |>.monotone, fun A B _ => by
      simp [subCardEq, LaxHom.rank_app]⟩)
  simp only [clsEqIdealInclusion] at hF
  refine ⟨⟨F, fun ι _ => U.surjectiveComap.forall.2 fun S => ?_, fun ι _ => ?_,
    fun t => U.surjectiveComap.forall.2 fun S => ?_, fun t => U.surjectiveComap.forall.2 fun S => ?_,
    U.surjectiveComap.forall.2 fun S => U.surjectiveComap.forall.2 fun T => ?_⟩, hF⟩
  · simp [hF ι _, U.idealInclusionIdentity_3, U'.idealInclusionIdentity_3, LaxHom.rank_app]
  · simp [← U.idealInclusionEqTop, hF, ← U'.idealInclusionEqTop, Pi.top_def, LaxHom.app_top]
  · simpa [hF, ← U.idealInclusionIdentity_4, ← U'.idealInclusionIdentity_4] using U'.monotoneIdealInclusion fun i => (d i).map_le t (S i)
  · simpa [hF, ← U.idealInclusionIdentity_6, ← U'.idealInclusionIdentity_6] using U'.monotoneIdealInclusion fun i => (d i).le_comap t (S i)
  · simp [← U.idealInclusionIdentity_12, hF, ← U'.idealInclusionIdentity_12, LaxHom.app_directSum]
theorem idealInclusionIdentity_31 {M₀ : FiniteMassSubmoduleSystem.{u} R} (d : ∀ i, LaxHom M₀ (M i)) (ι : Type) [Fintype ι]
    (A : M₀.Sub ι) :
    rank (U.idealInclusion fun i => (d i).app ι A) = rank A := by simp [U.idealInclusionIdentity_3, LaxHom.rank_app]
def valueNonnegPolynomialLe {M₀ : FiniteMassSubmoduleSystem.{u} R} (d : ∀ i, LaxHom M₀ (M i)) : LaxHom M₀ N where
  app ι _ := ⟨fun A => U.idealInclusion fun i => (d i).app ι A,
    fun _ _ h => U.monotoneIdealInclusion fun i => ((d i).app ι).mono h⟩
  rank_app := U.idealInclusionIdentity_31 d
  app_top ι _ := (congrArg U.idealInclusion (funext fun i => (d i).app_top ι)).trans U.idealInclusionEqTop
  map_le t A := (U.idealInclusionIdentity_4 t _).symm.trans_le (U.monotoneIdealInclusion fun i => (d i).map_le t A)
  le_comap t B := (U.monotoneIdealInclusion fun i => (d i).le_comap t B).trans_eq (U.idealInclusionIdentity_6 t _)
  app_directSum A B := (congrArg U.idealInclusion (funext fun i => (d i).app_directSum A B)).trans (U.idealInclusionIdentity_12 _ _)
theorem idealInclusionIdentity_8 {M₀ : FiniteMassSubmoduleSystem.{u} R} (d : ∀ i, LaxHom M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.valueNonnegPolynomialLe d).app ι A = U.idealInclusion fun i => (d i).app ι A := rfl
theorem ofForallGt {M₀ : FiniteMassSubmoduleSystem.{u} R} (d : ∀ i, LaxHom M₀ (M i)) (x : M₀.F) :
    L2Filtration.FilterDistCondition 𝒰 fun i => (d i).mapFiltration x :=
  L2Filtration.FilterDistCondition.boxLimIdentity (Filter.Eventually.of_forall fun i => (d i).matrixEq_2 x)
theorem appGt {M₀ : FiniteMassSubmoduleSystem.{u} R} (d : ∀ i, LaxHom M₀ (M i)) (x : M₀.F) :
    (U.valueNonnegPolynomialLe d).mapFiltration x = U.mvPolynomialIffHyperfilter fun i => (d i).mapFiltration x :=
  (U.subInProof_35 Unit).limFilterGt _ _ _ _ _ _ (fun _ => (U.clsEqIdealInclusion _).symm) x
theorem idealInclusionSubmoduleSystem {M₀ : FiniteMassSubmoduleSystem.{u} R} (d : ∀ i, LaxHom M₀ (M i)) {G : Type} [Group G] {a₀ : ClosedAppSubAppData G M₀}
    {a : ∀ i, ClosedAppSubAppData G (M i)} (h : ∀ i, (d i).SubAppCondition_2 a₀ (a i)) {b : ClosedAppSubAppData G N}
    (hb : ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.idealInclusion S) = U.idealInclusion fun i => ((a i).hom g).app ι (S i)) :
    (U.valueNonnegPolynomialLe d).SubAppCondition_2 a₀ b := fun g ι _ A =>
  (congrArg U.idealInclusion (funext fun i => h i g ι A)).trans (hb g ι _).symm
def submoduleSystemSub_16 {M₀ : FiniteMassSubmoduleSystem.{u} R} (φ : ∀ i, M₀.toSubmoduleSystem.Hom (M i).toSubmoduleSystem) : M₀.toSubmoduleSystem.Hom N.toSubmoduleSystem :=
  U.hom.comp (SubmoduleSystem.Hom.productSubmodules_2 φ)
theorem appEqIdealInclusion_2 {M₀ : FiniteMassSubmoduleSystem.{u} R} (φ : ∀ i, M₀.toSubmoduleSystem.Hom (M i).toSubmoduleSystem) (ι : Type) [Fintype ι]
    (A : M₀.Sub ι) :
    (U.submoduleSystemSub_16 φ).app ι A = U.idealInclusion fun i => (φ i).app ι A := rfl
theorem monoIdealInclusion {M₀ : FiniteMassSubmoduleSystem.{u} R} {φ : ∀ i, M₀.toSubmoduleSystem.Hom (M i).toSubmoduleSystem}
    (h : ∀ᶠ i in (𝒰 : Filter I), SubAppCondition (φ i)) : SubAppCondition (U.submoduleSystemSub_16 φ) := fun ι _ A => by
  rw [appEqIdealInclusion_2, U.idealInclusionIdentity_3, tendstoGtIdentity (g := fun _ => rank A) (h.mono fun i hi => hi ι A), tendstoGtEqC]
theorem limIdentity_10 (U' : UltrafilterSubmoduleSystemProduct 𝒰 M' N') (d : ∀ i, LaxHom (M i) (M' i)) {D : LaxHom N N'}
    (hD : ∀ ι [Fintype ι] S, D.app ι (U.idealInclusion S) = U'.idealInclusion fun i => (d i).app ι (S i)) {x : ∀ i, (M i).F}
    (hx : L2Filtration.FilterDistCondition 𝒰 x) : D.mapFiltration (U.mvPolynomialIffHyperfilter x) = U'.mvPolynomialIffHyperfilter fun i => (d i).mapFiltration (x i) :=
  (U.subInProof_35 Unit).clsGt (U'.subInProof_35 Unit) _ _ _ _ _ _ (fun a => by simpa using hD Unit a) hx
theorem srcEqLim {G : Type} [Group G] {b : ClosedAppSubAppData G N} {g : G} {φ : ∀ i, (M i).toSubmoduleSystem.Hom (M i).toSubmoduleSystem}
    (h : ∀ i, SubAppCondition (φ i))
    (hb : ∀ S, (b.hom g).app Unit (U.idealInclusion S) = U.idealInclusion fun i => (φ i).app Unit (S i))
    {x : ∀ i, (M i).F} (hx : L2Filtration.FilterDistCondition 𝒰 x) :
    b.linearMapIff g (U.mvPolynomialIffHyperfilter x) = U.mvPolynomialIffHyperfilter fun i => mapFiltration (φ i) (h i Unit) (x i) :=
  (U.subInProof_35 Unit).clsGt (U.subInProof_35 Unit) _ _ _ _ (b.logLeNatAbs g Unit) ((b.hom g).app Unit).map_top'
    (fun a => by simpa using hb a) hx
end FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct

end ArithmeticProofFramework
