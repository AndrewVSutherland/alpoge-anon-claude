import Statements.PreperiodicPointsProjectiveLine
import P.ArithmeticDynamics.UniformPreperiodicity.ProjectiveLine

namespace PreperiodicPointsProjectiveLineProof

/-! The copied structure `ProjectiveLineEndomorphism` and the project's correspond field by field. -/

def toInternal {K : Type} [Field K] {de : ℕ} (f : PreperiodicPointsProjectiveLine.ProjectiveLineEndomorphism K de) :
    ProjectiveLineDynamics.ProjectiveLineEndomorphism K de :=
  ⟨f.F, f.G, f.isHomogeneous_F, f.isHomogeneous_G, f.no_common_zero⟩

def ofInternal {K : Type} [Field K] {de : ℕ} (f : ProjectiveLineDynamics.ProjectiveLineEndomorphism K de) :
    PreperiodicPointsProjectiveLine.ProjectiveLineEndomorphism K de :=
  ⟨f.F, f.G, f.isHomogeneous_F, f.isHomogeneous_G, f.no_common_zero⟩

theorem ofInternal_toInternal {K : Type} [Field K] {de : ℕ}
    (f : PreperiodicPointsProjectiveLine.ProjectiveLineEndomorphism K de) : ofInternal (toInternal f) = f := rfl

theorem toInternal_ofInternal {K : Type} [Field K] {de : ℕ}
    (f : ProjectiveLineDynamics.ProjectiveLineEndomorphism K de) : toInternal (ofInternal f) = f := rfl

theorem arithmeticActionImpl_agree {K : Type} [Field K] {de : ℕ}
    (f : PreperiodicPointsProjectiveLine.ProjectiveLineEndomorphism K de) :
    f.arithmeticActionImpl = (toInternal f).arithmeticActionImpl := rfl

theorem homogeneousCoords_agree :
    @PreperiodicPointsProjectiveLine.homogeneousCoords = @ProjectiveLineDynamics.homogeneousCoords := rfl

theorem IsPreperiodicPt_agree {K : Type} [Field K] {de : ℕ}
    (f : PreperiodicPointsProjectiveLine.ProjectiveLineEndomorphism K de) :
    PreperiodicPointsProjectiveLine.IsPreperiodicPt f = ProjectiveLineDynamics.IsPreperiodicPt (toInternal f) := rfl

theorem const_agree : @PreperiodicPointsProjectiveLine.const = @ProjectiveLineBounds.const := rfl

theorem PreperiodicPolyBound_agree : PreperiodicPointsProjectiveLine.PreperiodicPolyBound ↔ ProjectiveLineBounds.PreperiodicPolyBound :=
  ⟨fun h de two K _ _ f T hT => h de two K (ofInternal f) T hT,
    fun h de two K _ _ f T hT => h de two K (toInternal f) T hT⟩

theorem theoremProved : PreperiodicPointsProjectiveLine.Statement :=
  PreperiodicPolyBound_agree.mpr ProjectiveLineBounds.preperiodicPolyBound

end PreperiodicPointsProjectiveLineProof
