import P.NumberFieldHouses.RestrictionOfScalars.AllDegreesFormBoundedDegree
import P.EllipticGaloisImages.WithoutComplexMultiplication.LiftIdentity
import P.EllipticGaloisImages.WithoutComplexMultiplication.TwoPosPowLePowRight

namespace LargeGaloisImage

theorem abcStatementUniform {a e b : ℕ} (h : GaloisImages.ExplicitBoundsImpl (AbcStatement.tower 2 a) (2 ^ e)) (h₁ : 9 ≤ e) (h₂ : e ≤ a)
    (h₃ : a + e + 36 ≤ b) : GaloisImages.UniformImpl (2 ^ 2 ^ b) := mono (liftIdentity_5 _ _ h) (logBound_5 h₁ h₂ h₃)

theorem uniform : GaloisImages.UniformImpl (2 ^ 2 ^ 2 ^ 20) :=
  abcStatementUniform (logHeightLeCount (Arithmetic.AllDegreesForm.BoundedDegree.AddCommElimTheory.inequalityFixedDegree 10)) (by norm_num) (by norm_num) (by norm_num)

end LargeGaloisImage
