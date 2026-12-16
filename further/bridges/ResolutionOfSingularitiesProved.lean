import Statements.ResolutionOfSingularities
import R.BlowupsOfSchemes.EmbeddedResolution.HironakaTheorem

namespace ResolutionOfSingularitiesProof

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem IsLocallyGeneratedByNonZeroDivisor_agree :
    @ResolutionOfSingularities.IsLocallyGeneratedByNonZeroDivisor.{u} =
      @FunctorialResolution.IsLocallyGeneratedByNonZeroDivisor.{u} := rfl

theorem IsBlowupAlongIdealSheaf_agree :
    @ResolutionOfSingularities.IsBlowupAlongIdealSheaf.{u} = @FunctorialResolution.IsBlowupAlongIdealSheaf.{u} := rfl

/-- The copied structure `SequenceOfBlowups` and the project's: the two conversions, mutually inverse. -/
def toRoot {X : Scheme.{u}} (s : ResolutionOfSingularities.SequenceOfBlowups X) :
    FunctorialResolution.SequenceOfBlowups X where
  length := s.length
  towerImpl := s.towerImpl
  isoZero := s.isoZero
  center := s.center
  isBlowup := s.isBlowup

def ofRoot {X : Scheme.{u}} (s : FunctorialResolution.SequenceOfBlowups X) :
    ResolutionOfSingularities.SequenceOfBlowups X where
  length := s.length
  towerImpl := s.towerImpl
  isoZero := s.isoZero
  center := s.center
  isBlowup := s.isBlowup

theorem inverse {X : Scheme.{u}} :
    (∀ s : ResolutionOfSingularities.SequenceOfBlowups X, ofRoot (toRoot s) = s) ∧
      ∀ s : FunctorialResolution.SequenceOfBlowups X, toRoot (ofRoot s) = s :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem schemeAt_agree {X : Scheme.{u}} (s : ResolutionOfSingularities.SequenceOfBlowups X) (i : ℕ) :
    s.schemeAt i = (toRoot s).schemeAt i := rfl

theorem transitionMapImpl_agree {X : Scheme.{u}} (s : ResolutionOfSingularities.SequenceOfBlowups X) {i i' : ℕ}
    (h : i ≤ i') : s.transitionMapImpl h = (toRoot s).transitionMapImpl h := rfl

theorem transitionMapSucc_agree {X : Scheme.{u}} (s : ResolutionOfSingularities.SequenceOfBlowups X) (i : ℕ) :
    s.transitionMapSucc i = (toRoot s).transitionMapSucc i := rfl

theorem objSpec_agree {X : Scheme.{u}} (s : ResolutionOfSingularities.SequenceOfBlowups X) (i : ℕ) :
    s.objSpec i = (toRoot s).objSpec i := rfl

theorem top_agree {X : Scheme.{u}} (s : ResolutionOfSingularities.SequenceOfBlowups X) :
    s.top = (toRoot s).top := rfl

theorem lastMap_agree {X : Scheme.{u}} (s : ResolutionOfSingularities.SequenceOfBlowups X) :
    s.lastMap = (toRoot s).lastMap := rfl

theorem pullbackTransitionMap_agree {X : Scheme.{u}} (s : ResolutionOfSingularities.SequenceOfBlowups X)
    {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ} (h : i ≤ i') :
    s.pullbackTransitionMap φ h = (toRoot s).pullbackTransitionMap φ h := rfl

theorem CentersLieOver_agree {X : Scheme.{u}} (s : ResolutionOfSingularities.SequenceOfBlowups X) (S : Set X) :
    s.CentersLieOver S ↔ (toRoot s).CentersLieOver S := Iff.rfl

theorem smoothLocusComplement_agree :
    @ResolutionOfSingularities.smoothLocusComplement.{u} = @FunctorialResolution.smoothLocusComplement.{u} := rfl

theorem reducedInverseImage_agree :
    @ResolutionOfSingularities.reducedInverseImage.{u} = @FunctorialResolution.reducedInverseImage.{u} := rfl

theorem IsRegularParameterSystem_agree :
    @ResolutionOfSingularities.IsRegularParameterSystem.{u} = @FunctorialResolution.IsRegularParameterSystem.{u} := rfl

theorem IsStrictNormalCrossingsDivisor_agree :
    @ResolutionOfSingularities.IsStrictNormalCrossingsDivisor.{u} =
      @FunctorialResolution.IsStrictNormalCrossingsDivisor.{u} := rfl

theorem IsPullbackBlowupSequence_agree {X X' : Scheme.{u}} (φ : X' ⟶ X)
    (s' : ResolutionOfSingularities.SequenceOfBlowups X') (s : ResolutionOfSingularities.SequenceOfBlowups X) :
    ResolutionOfSingularities.IsPullbackBlowupSequence φ s' s ↔
      FunctorialResolution.IsPullbackBlowupSequence φ (toRoot s') (toRoot s) := Iff.rfl

theorem specMapAlgebraMap_agree :
    @ResolutionOfSingularities.specMapAlgebraMap.{u} = @FunctorialResolution.specMapAlgebraMap.{u} := rfl

theorem baseChangeImpl_agree :
    @ResolutionOfSingularities.baseChangeImpl.{u} = @FunctorialResolution.baseChangeImpl.{u} := rfl

theorem baseChangeProjection_agree :
    @ResolutionOfSingularities.baseChangeProjection.{u} = @FunctorialResolution.baseChangeProjection.{u} := rfl

theorem baseChangeToSpec_agree :
    @ResolutionOfSingularities.baseChangeToSpec.{u} = @FunctorialResolution.baseChangeToSpec.{u} := rfl

/-- Resolution rules: the conversions induced by `toRoot` and `ofRoot`. -/
def ruleToRoot (R : ResolutionOfSingularities.ResolutionRule.{u}) : FunctorialResolution.ResolutionRule.{u} :=
  fun k _ _ X f _ _ _ => toRoot (R k X f)

def ruleOfRoot (R : FunctorialResolution.ResolutionRule.{u}) : ResolutionOfSingularities.ResolutionRule.{u} :=
  fun k _ _ X f _ _ _ => ofRoot (R k X f)

theorem IsStrongResolutionRule_agree (R : ResolutionOfSingularities.ResolutionRule.{u}) :
    ResolutionOfSingularities.IsStrongResolutionRule R ↔ FunctorialResolution.IsStrongResolutionRule (ruleToRoot R) :=
  Iff.rfl

theorem IsCompatibleWithSmoothMorphisms_agree (R : ResolutionOfSingularities.ResolutionRule.{u}) :
    ResolutionOfSingularities.IsCompatibleWithSmoothMorphisms R ↔
      FunctorialResolution.IsCompatibleWithSmoothMorphisms (ruleToRoot R) := Iff.rfl

theorem IsCompatibleWithFieldExtension_agree (R : ResolutionOfSingularities.ResolutionRule.{u}) :
    ResolutionOfSingularities.IsCompatibleWithFieldExtension R ↔
      FunctorialResolution.IsCompatibleWithFieldExtension (ruleToRoot R) := Iff.rfl

theorem StrongResolutionOfSingularitiesCharZero_iff :
    ResolutionOfSingularities.StrongResolutionOfSingularitiesCharZero.{u} ↔
      FunctorialResolution.StrongResolutionOfSingularitiesCharZero.{u} :=
  ⟨fun ⟨R, h⟩ => ⟨ruleToRoot R, h⟩, fun ⟨R, h⟩ => ⟨ruleOfRoot R, h⟩⟩

theorem theoremProved : ResolutionOfSingularities.Statement :=
  StrongResolutionOfSingularitiesCharZero_iff.2 FunctorialResolution.strongResolutionOfSingularitiesCharZero

end ResolutionOfSingularitiesProof
