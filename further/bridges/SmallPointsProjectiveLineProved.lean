import Statements.SmallPointsProjectiveLine
import P.ArithmeticDynamics.UniformPreperiodicity.ProjectiveLine

namespace SmallPointsProjectiveLineProof

/-! The copied structure `ProjectiveLineEndomorphism` and the project's correspond field by field. -/

def toInternal {K : Type} [Field K] {de : ℕ} (f : SmallPointsProjectiveLine.ProjectiveLineEndomorphism K de) :
    ProjectiveLineDynamics.ProjectiveLineEndomorphism K de :=
  ⟨f.F, f.G, f.isHomogeneous_F, f.isHomogeneous_G, f.no_common_zero⟩

def ofInternal {K : Type} [Field K] {de : ℕ} (f : ProjectiveLineDynamics.ProjectiveLineEndomorphism K de) :
    SmallPointsProjectiveLine.ProjectiveLineEndomorphism K de :=
  ⟨f.F, f.G, f.isHomogeneous_F, f.isHomogeneous_G, f.no_common_zero⟩

theorem ofInternal_toInternal {K : Type} [Field K] {de : ℕ}
    (f : SmallPointsProjectiveLine.ProjectiveLineEndomorphism K de) : ofInternal (toInternal f) = f := rfl

theorem toInternal_ofInternal {K : Type} [Field K] {de : ℕ}
    (f : ProjectiveLineDynamics.ProjectiveLineEndomorphism K de) : toInternal (ofInternal f) = f := rfl

theorem arithmeticActionImpl_agree {K : Type} [Field K] {de : ℕ}
    (f : SmallPointsProjectiveLine.ProjectiveLineEndomorphism K de) :
    f.arithmeticActionImpl = (toInternal f).arithmeticActionImpl := rfl

theorem homogeneousCoords_agree :
    @SmallPointsProjectiveLine.homogeneousCoords = @ProjectiveLineDynamics.homogeneousCoords := rfl

theorem linearForm_agree : @SmallPointsProjectiveLine.linearForm = @ProjectiveLineDynamics.linearForm := rfl

theorem conjugateForms_agree : @SmallPointsProjectiveLine.conjugateForms = @ProjectiveLineDynamics.conjugateForms := rfl

theorem formCoeffs_agree : @SmallPointsProjectiveLine.formCoeffs = @ProjectiveLineDynamics.formCoeffs := rfl

theorem formsHeight_agree : @SmallPointsProjectiveLine.formsHeight = @ProjectiveLineDynamics.formsHeight := rfl

theorem canonicalHeight_agree {K : Type} [Field K] {de : ℕ} [NumberField K]
    (f : SmallPointsProjectiveLine.ProjectiveLineEndomorphism K de) :
    SmallPointsProjectiveLine.canonicalHeight f = ProjectiveLineDynamics.canonicalHeight (toInternal f) := rfl

theorem size_agree {K : Type} [Field K] {de : ℕ} [NumberField K]
    (f : SmallPointsProjectiveLine.ProjectiveLineEndomorphism K de) :
    SmallPointsProjectiveLine.size f = ProjectiveLineDynamics.size (toInternal f) := rfl

theorem const_agree : @SmallPointsProjectiveLine.const = @ProjectiveLineBounds.const := rfl

theorem SmallPointsPolyBound_agree : SmallPointsProjectiveLine.SmallPointsPolyBound ↔ ProjectiveLineBounds.SmallPointsPolyBound :=
  ⟨fun h de two K _ _ f T hT => h de two K (ofInternal f) T hT,
    fun h de two K _ _ f T hT => h de two K (toInternal f) T hT⟩

theorem theoremProved : SmallPointsProjectiveLine.Statement :=
  SmallPointsPolyBound_agree.mpr ProjectiveLineBounds.smallPointsPolyBound

end SmallPointsProjectiveLineProof
