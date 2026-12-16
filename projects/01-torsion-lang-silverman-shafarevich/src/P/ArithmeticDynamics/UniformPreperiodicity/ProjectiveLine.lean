import P.ArithmeticVariants.ExplicitTowerBounds.TowerCondition
import P.TranscendenceValuations.ProjectiveEndomorphisms.LeTransDivLeDivOfNonnegLeft

set_option autoImplicit false

namespace ProjectiveLineBounds
open Arithmetic.PointsImpl

theorem powGt_10 : MvPolynomialCardCondition_8 fun g => 2 ^ 2 ^ 2 ^ (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1 := by
  have three : ∀ x, AbcStatement.tower 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
  have h := hcardHv Arithmetic.AllDegreesForm.UniformVojtaSteps.valueNonnegUnfold _ towerCondition
  simp only [three] at h
  exact h

theorem smallPointsPolyBound : SmallPointsPolyBound := monoLeMulOfPosLeft powGt_10

theorem preperiodicPolyBound : PreperiodicPolyBound := ltTwoPowSelf powGt_10

theorem ellipticTorsionPolyBound : EllipticTorsionPolyBound := mulLeMulRight powGt_10

theorem heightGapPolyBound : HeightGapPolyBound := leTransDivLeDivOfNonnegLeft powGt_10

end ProjectiveLineBounds
