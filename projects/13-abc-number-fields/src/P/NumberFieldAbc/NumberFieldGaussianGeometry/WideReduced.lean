import P.NumberFieldAbc.NumberFieldGaussianGeometry.ExistsBasisFinrank
import P.NumberFieldAbc.NumberFieldGaussianGeometry.ExistsBasisFinrank2

namespace Arithmetic.AllDegreesForm
open Module

theorem wideReduced : NumberFieldBasisCondition_6 := by
  intro wide reduced F _ _
  rcases Nat.lt_or_ge (finrank ℚ F) 2 with h | h
  · exact existsBasisFinrank_2 (by have := Module.finrank_pos (R := ℚ) (M := F); omega)
  · exact existsBasisFinrank wide reduced h

end Arithmetic.AllDegreesForm
