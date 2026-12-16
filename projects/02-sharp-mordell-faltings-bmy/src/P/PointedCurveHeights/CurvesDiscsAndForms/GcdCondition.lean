import P.PointedCurveHeights.CurvesDiscsAndForms.FilterCommonBGt
import P.PointedCurveHeights.SharpnessExamples.GcdCondition
import P.PointedCurveHeights.CurvesDiscsAndForms.GenusConditionFramePre
import P.PointedCurveHeights.CurvesDiscsAndForms.PairHeightDiagonal
import P.PointedCurveHeights.CurvesDiscsAndForms.Pos
import P.PointedCurveHeights.CurvesDiscsAndForms.HeightConjectureIffRoot
import P.PointedCurveHeights.CurvesDiscsAndForms.HeightLeFinitePlace
import P.PointedCurveHeights.RootDifferenceHeights.Top
import P.PointedCurveHeights.FamilyHeightBounds.BranchTop
import P.PointedCurveHeights.CurvesDiscsAndForms.IdealNeZero

namespace Arithmetic.SmoothCurve
open MilnorWood

def HyperbolicUniformPointsCondition : Prop := ∀ s : ℕ,
  (∀ n ≤ s, LineHeightWith n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (nestedBound 24 s)) ∧ ∀ g, 0 < g →
    (g ≤ s → DiscHeightAt g s (1 / (s + 1)) (nestedBound 22 s) ∧
      HeightWith g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (nestedBound 22 s + 4 * s)) ∧ ∀ n, g + n ≤ s →
    PairHeightAt g n s (1 / (s + 1)) (nestedBound 23 s) ∧ PoleHeightAt g n s (1 / (s + 1)) (nestedBound 23 s + 4 * s)

def ArithmeticSmoothCurveCondition_13 : Prop := ∀ s g : ℕ, 0 < g →
  (g ≤ s → CanonicalHeightWith g 0 s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (nestedBound 22 s + 4 * s)) ∧
    ∀ n, g + n ≤ s → CanonicalHeightWith g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (nestedBound 23 s + 4 * s)

def GcdCondition_6 : Prop := ∀ c < (1 : ℝ), ∀ c' B,
  (∀ n : ℕ, 0 < n → ¬ CanonicalHeightWith (2 * n + 1 - n.gcd 4) 0 1 c c' B) ∧
    ∀ g r : ℕ, 2 ≤ g → 2 ≤ r → ¬ CanonicalHeightWith g 0 r c' c B

theorem arithmeticSmoothCurveEq : effectiveFormJump_6 = nestedBound 24 := by
  rw [effectiveFormJump_6, nestedBound]

theorem posExistsNatOneDivLt (T : EffectiveCaseTorsionCondition) (U : TopFilterValuesRatFuncDimensionData) : HyperbolicUniformPointsCondition := fun s =>
  ⟨fun n le => goodLogBound_4 T U CoversAndRothBounds.univIdentity_4 (by positivity)
      (arithmeticSmoothCurveEq ▸ (filterCommonBGt.2 s n le).2.1),
    fun g pos => ⟨fun le => ⟨goodLogBound_3 T U pos (pointHeightDiagonal.2 s g pos le),
        goodLogBound T U pos ((SharpnessExamples.addIff_11 _ _ _ _).1 (evalReflect s g pos le))⟩,
      fun n le => ⟨goodLogBound_2 T U pos (pairHeightDiagonal.2 s g n pos le).2,
        injGood T U pos (posInProof_3 s g n pos le)⟩⟩⟩

theorem separableCondition_4 (T : EffectiveCaseTorsionCondition) (U : TopFilterValuesRatFuncDimensionData) : SeparableCondition ∧ CosSinDistCondition :=
  ⟨separableCondition_2 T U CoversAndRothBounds.univIdentity_4 MilnorWood.elimInProof_3.1 MilnorWood.elimInProof_3.2.1,
    computableCurves T Field.LaurentSeriesOrderTheory.pNeNatDegree_2 SharpnessExamples.gcdCondition_4⟩

theorem sumMemSubmodule_3 (T : EffectiveCaseTorsionCondition) (U : TopFilterValuesRatFuncDimensionData) (V : BranchData_2) : ArithmeticSmoothCurveCondition_13 ∧ GcdCondition_6 :=
  ⟨fun s g pos => ⟨fun le => (V.branchInProof_17 _ _ _ _ _).1.2 (((posExistsNatOneDivLt T U s).2 g pos).1 le).2,
      fun n le => ((V.branchInProof_17 _ _ _ 0 _).2 n).2 (((posExistsNatOneDivLt T U s).2 g pos).2 n le).2⟩,
    fun c hc c' B => ⟨fun n pos h => (separableCondition_4 T U).2.1 n pos c hc c' B ((V.branchInProof_17 _ _ _ _ _).1.1 h),
      fun g r hg hr h => (separableCondition_4 T U).2.2 g r hg hr c hc c' B ((V.branchInProof_17 _ _ _ _ _).1.1 h)⟩⟩

theorem posRedGrpProper (T : EffectiveCaseTorsionCondition) (U : TopFilterValuesRatFuncDimensionData) : IntermediateFieldAlgebraicClosure ∧ NumberFieldPairCondition_8 :=
  ⟨posRed T Field.LaurentSeriesOrderTheory.pNeNatDegree_2 grpProper_2 MilnorWood.heightConjectureIffRoot_2,
    posIdealMembership T U Field.LaurentSeriesOrderTheory.pNeNatDegree_2 genusConditionFramePre MilnorWood.heightConjectureIffRoot_2⟩

end Arithmetic.SmoothCurve
