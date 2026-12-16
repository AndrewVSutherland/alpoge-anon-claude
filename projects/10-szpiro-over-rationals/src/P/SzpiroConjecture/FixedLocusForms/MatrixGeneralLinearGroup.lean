module
public import P.SzpiroConjecture.FixedLocusForms.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
noncomputable def matrixGeneralLinearGroup_4 (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, (p : ℝ)] (by simp [Matrix.det_fin_two, NeZero.ne])

theorem matrixIdentity_361 (p : ℕ) [NeZero p] :
    ((matrixGeneralLinearGroup_4 p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, (p : ℝ)] :=
  rfl

end Corollaries
