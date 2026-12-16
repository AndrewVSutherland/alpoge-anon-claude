import Statements.UniformPreperiodicPoints
import P.ArithmeticDynamics.UniformPreperiodicity.ProjectiveSpace

namespace UniformPreperiodicPointsProof

/-! The copied structure `ProjectiveEndomorphism` and the project's correspond field by field. -/

def toInternal {K : Type} [Field K] {N δ : ℕ} (f : UniformPreperiodicPoints.ProjectiveEndomorphism K N δ) :
    DynamicalSmallPoints.ProjectiveEndomorphism K N δ :=
  ⟨f.F, f.hom, f.no_common_zero⟩

def ofInternal {K : Type} [Field K] {N δ : ℕ} (f : DynamicalSmallPoints.ProjectiveEndomorphism K N δ) :
    UniformPreperiodicPoints.ProjectiveEndomorphism K N δ :=
  ⟨f.F, f.hom, f.no_common_zero⟩

theorem ofInternal_toInternal {K : Type} [Field K] {N δ : ℕ}
    (f : UniformPreperiodicPoints.ProjectiveEndomorphism K N δ) : ofInternal (toInternal f) = f := rfl

theorem toInternal_ofInternal {K : Type} [Field K] {N δ : ℕ}
    (f : DynamicalSmallPoints.ProjectiveEndomorphism K N δ) : toInternal (ofInternal f) = f := rfl

theorem arithmeticActionImpl_agree {K : Type} [Field K] {N δ : ℕ}
    (f : UniformPreperiodicPoints.ProjectiveEndomorphism K N δ) :
    f.arithmeticActionImpl = (toInternal f).arithmeticActionImpl := rfl

theorem IsPreperiodicPt_agree {K : Type} [Field K] {N δ : ℕ}
    (f : UniformPreperiodicPoints.ProjectiveEndomorphism K N δ) : f.IsPreperiodicPt = (toInternal f).IsPreperiodicPt := rfl

theorem Uniform_agree : UniformPreperiodicPoints.Uniform ↔ SmallPointsDescent.Uniform :=
  ⟨fun h N δ two K _ _ f => h N δ two K (ofInternal f), fun h N δ two K _ _ f => h N δ two K (toInternal f)⟩

theorem theoremProved : UniformPreperiodicPoints.Statement := Uniform_agree.mpr SmallPointsDescent.uniform

end UniformPreperiodicPointsProof
