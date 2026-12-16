import Statements.PreperiodicFromSmallPoints
import P.TranscendenceValuations.AckermannDegreeBounds.AckMonoRightAck

namespace PreperiodicFromSmallPointsProof

/-! The copied structure `ProjectiveEndomorphism` and the project's correspond field by field. -/

def toInternal {K : Type} [Field K] {N δ : ℕ} (f : PreperiodicFromSmallPoints.ProjectiveEndomorphism K N δ) :
    DynamicalSmallPoints.ProjectiveEndomorphism K N δ :=
  ⟨f.F, f.hom, f.no_common_zero⟩

def ofInternal {K : Type} [Field K] {N δ : ℕ} (f : DynamicalSmallPoints.ProjectiveEndomorphism K N δ) :
    PreperiodicFromSmallPoints.ProjectiveEndomorphism K N δ :=
  ⟨f.F, f.hom, f.no_common_zero⟩

theorem ofInternal_toInternal {K : Type} [Field K] {N δ : ℕ}
    (f : PreperiodicFromSmallPoints.ProjectiveEndomorphism K N δ) : ofInternal (toInternal f) = f := rfl

theorem toInternal_ofInternal {K : Type} [Field K] {N δ : ℕ}
    (f : DynamicalSmallPoints.ProjectiveEndomorphism K N δ) : toInternal (ofInternal f) = f := rfl

theorem arithmeticActionImpl_agree {K : Type} [Field K] {N δ : ℕ}
    (f : PreperiodicFromSmallPoints.ProjectiveEndomorphism K N δ) :
    f.arithmeticActionImpl = (toInternal f).arithmeticActionImpl := rfl

theorem IsPreperiodicPt_agree {K : Type} [Field K] {N δ : ℕ}
    (f : PreperiodicFromSmallPoints.ProjectiveEndomorphism K N δ) : f.IsPreperiodicPt = (toInternal f).IsPreperiodicPt := rfl

theorem canon_agree {K : Type} [Field K] [NumberField K] {N δ : ℕ}
    (f : PreperiodicFromSmallPoints.ProjectiveEndomorphism K N δ) : f.canon = (toInternal f).canon := rfl

theorem Uniform_agree : PreperiodicFromSmallPoints.Uniform ↔ SmallPointsDescent.Uniform :=
  ⟨fun h N δ two K _ _ f => h N δ two K (ofInternal f), fun h N δ two K _ _ f => h N δ two K (toInternal f)⟩

theorem Small_agree : PreperiodicFromSmallPoints.Small ↔ SmallPointsDescent.Small :=
  ⟨fun h N δ two K _ _ f => h N δ two K (ofInternal f), fun h N δ two K _ _ f => h N δ two K (toInternal f)⟩

theorem theoremProved : PreperiodicFromSmallPoints.Statement := fun h =>
  Uniform_agree.mpr (SmallPointsDescent.Z.uniform (Small_agree.mp h))

end PreperiodicFromSmallPointsProof
