import Statements.HeightGapProjectiveLine
import P.ArithmeticDynamics.UniformPreperiodicity.ProjectiveLine

namespace HeightGapProjectiveLineProof

/-! The copied structure `ProjectiveLineEndomorphism` and the project's correspond field by field. -/

def toInternal {K : Type} [Field K] {de : ℕ} (f : HeightGapProjectiveLine.ProjectiveLineEndomorphism K de) :
    ProjectiveLineDynamics.ProjectiveLineEndomorphism K de :=
  ⟨f.F, f.G, f.isHomogeneous_F, f.isHomogeneous_G, f.no_common_zero⟩

def ofInternal {K : Type} [Field K] {de : ℕ} (f : ProjectiveLineDynamics.ProjectiveLineEndomorphism K de) :
    HeightGapProjectiveLine.ProjectiveLineEndomorphism K de :=
  ⟨f.F, f.G, f.isHomogeneous_F, f.isHomogeneous_G, f.no_common_zero⟩

theorem ofInternal_toInternal {K : Type} [Field K] {de : ℕ}
    (f : HeightGapProjectiveLine.ProjectiveLineEndomorphism K de) : ofInternal (toInternal f) = f := rfl

theorem toInternal_ofInternal {K : Type} [Field K] {de : ℕ}
    (f : ProjectiveLineDynamics.ProjectiveLineEndomorphism K de) : toInternal (ofInternal f) = f := rfl

theorem arithmeticActionImpl_agree {K : Type} [Field K] {de : ℕ}
    (f : HeightGapProjectiveLine.ProjectiveLineEndomorphism K de) :
    f.arithmeticActionImpl = (toInternal f).arithmeticActionImpl := rfl

theorem homogeneousCoords_agree :
    @HeightGapProjectiveLine.homogeneousCoords = @ProjectiveLineDynamics.homogeneousCoords := rfl

theorem linearForm_agree : @HeightGapProjectiveLine.linearForm = @ProjectiveLineDynamics.linearForm := rfl

theorem conjugateForms_agree : @HeightGapProjectiveLine.conjugateForms = @ProjectiveLineDynamics.conjugateForms := rfl

theorem formCoeffs_agree : @HeightGapProjectiveLine.formCoeffs = @ProjectiveLineDynamics.formCoeffs := rfl

theorem formsHeight_agree : @HeightGapProjectiveLine.formsHeight = @ProjectiveLineDynamics.formsHeight := rfl

theorem canonicalHeight_agree {K : Type} [Field K] {de : ℕ} [NumberField K]
    (f : HeightGapProjectiveLine.ProjectiveLineEndomorphism K de) :
    HeightGapProjectiveLine.canonicalHeight f = ProjectiveLineDynamics.canonicalHeight (toInternal f) := rfl

theorem size_agree {K : Type} [Field K] {de : ℕ} [NumberField K]
    (f : HeightGapProjectiveLine.ProjectiveLineEndomorphism K de) :
    HeightGapProjectiveLine.size f = ProjectiveLineDynamics.size (toInternal f) := rfl

theorem IsPreperiodicPt_agree {K : Type} [Field K] {de : ℕ}
    (f : HeightGapProjectiveLine.ProjectiveLineEndomorphism K de) :
    HeightGapProjectiveLine.IsPreperiodicPt f = ProjectiveLineDynamics.IsPreperiodicPt (toInternal f) := rfl

theorem const_agree : @HeightGapProjectiveLine.const = @ProjectiveLineBounds.const := rfl

theorem HeightGapPolyBound_agree : HeightGapProjectiveLine.HeightGapPolyBound ↔ ProjectiveLineBounds.HeightGapPolyBound :=
  ⟨fun h de two K _ _ f x hx => h de two K (ofInternal f) x hx,
    fun h de two K _ _ f x hx => h de two K (toInternal f) x hx⟩

theorem theoremProved : HeightGapProjectiveLine.Statement :=
  HeightGapPolyBound_agree.mpr ProjectiveLineBounds.heightGapPolyBound

end HeightGapProjectiveLineProof
