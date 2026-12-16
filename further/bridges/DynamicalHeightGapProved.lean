import Statements.DynamicalHeightGap
import P.ArithmeticDynamics.UniformPreperiodicity.ProjectiveSpace

namespace DynamicalHeightGapProof

/-! The copied structure `ProjectiveEndomorphism` and the project's correspond field by field. -/

def toInternal {K : Type} [Field K] {N δ : ℕ} (f : DynamicalHeightGap.ProjectiveEndomorphism K N δ) :
    DynamicalSmallPoints.ProjectiveEndomorphism K N δ :=
  ⟨f.F, f.hom, f.no_common_zero⟩

def ofInternal {K : Type} [Field K] {N δ : ℕ} (f : DynamicalSmallPoints.ProjectiveEndomorphism K N δ) :
    DynamicalHeightGap.ProjectiveEndomorphism K N δ :=
  ⟨f.F, f.hom, f.no_common_zero⟩

theorem ofInternal_toInternal {K : Type} [Field K] {N δ : ℕ}
    (f : DynamicalHeightGap.ProjectiveEndomorphism K N δ) : ofInternal (toInternal f) = f := rfl

theorem toInternal_ofInternal {K : Type} [Field K] {N δ : ℕ}
    (f : DynamicalSmallPoints.ProjectiveEndomorphism K N δ) : toInternal (ofInternal f) = f := rfl

theorem arithmeticActionImpl_agree {K : Type} [Field K] {N δ : ℕ}
    (f : DynamicalHeightGap.ProjectiveEndomorphism K N δ) :
    f.arithmeticActionImpl = (toInternal f).arithmeticActionImpl := rfl

theorem IsPreperiodicPt_agree {K : Type} [Field K] {N δ : ℕ}
    (f : DynamicalHeightGap.ProjectiveEndomorphism K N δ) : f.IsPreperiodicPt = (toInternal f).IsPreperiodicPt := rfl

theorem canon_agree {K : Type} [Field K] [NumberField K] {N δ : ℕ}
    (f : DynamicalHeightGap.ProjectiveEndomorphism K N δ) : f.canon = (toInternal f).canon := rfl

theorem HeightGap_agree : DynamicalHeightGap.HeightGap ↔ SmallPointsDescent.HeightGap :=
  ⟨fun h N δ two K _ _ f => h N δ two K (ofInternal f), fun h N δ two K _ _ f => h N δ two K (toInternal f)⟩

theorem theoremProved : DynamicalHeightGap.Statement := HeightGap_agree.mpr SmallPointsDescent.heightGap

end DynamicalHeightGapProof
