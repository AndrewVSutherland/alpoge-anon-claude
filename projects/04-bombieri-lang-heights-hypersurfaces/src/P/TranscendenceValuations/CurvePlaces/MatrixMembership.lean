import P.TranscendenceValuations.CurvePlaces.PointsUniformCondition
import P.TranscendenceValuations.CurvePlaces.MinimalPrimesVanishingIdeal
import P.TranscendenceValuations.CurvePlaces.MinimalPrimesVanishingIdeal2
set_option autoImplicit false

namespace UniformPoints.EqUpdateIffUncountableTheory.Y
open UniformPoints.W UniformPoints.IsAlgebraicAdjoinSimpleLeIffTheory.W

theorem addBoundAckBound (s : ℕ) : Bd 7 300 s (g0Impl s) := by
  have u : Bd 7 189 s (BoundedComplexity.U 9 s) := addBound_29 9 s
  have d : Bd 7 190 s (BoundedComplexity.U 9 s * BoundedComplexity.U 9 s) := .mul u u
  have a : Bd 7 193 s (2 * (BoundedComplexity.U 9 s * BoundedComplexity.U 9 s + 1) ^ s) := .mul .ackBound (.pow (.succImpl d) .subInProof_2)
  have b : Bd 7 193 s (s * (BoundedComplexity.U 9 s * BoundedComplexity.U 9 s)) := (Bd.mul .subInProof_2 d).mono
  have c : Bd 7 194 s (2 * s) := .mul .ackBound .subInProof_2
  exact (Bd.eNNRealIdentity (addBound_29 1 _) (.succImpl (.add (.add a b) c))).mono
theorem powBoundInProof_1696 (s : ℕ) : cartanMatrixIdentity s ≤ ackIterateSuccApply 7 (100 ^ 3) s := by
  have a : Bd 7 900 s (BoundedComplexity.U 10 (g0Impl s)) := (Bd.eNNRealIdentity (addBound_29 10 _) (addBoundAckBound s)).mono
  have b : Bd 7 900 s (BoundedComplexity.U 9 (g0Impl s)) := (Bd.eNNRealIdentity (addBound_29 9 _) (addBoundAckBound s)).mono
  have c : Bd 7 901 s (BoundedComplexity.U 27 (g0Impl s)) := (Bd.eNNRealIdentity (addBound_29 27 _) (addBoundAckBound s)).mono
  exact (Bd.eNNRealIdentity (addBound_29 1 _) (.succImpl (.add c (.mul a b)))).mono

theorem matrixMembership (mNePolynomial : BoundedComplexity.MvPolynomialTotalDegreeCondition_3) (coeffEqSign : BoundedComplexity.SubringEqvCondition) (minimalPrimesInProof : BoundedComplexity.UncountableLogDetCondition) : UniformPoints.Y.FinrankValuationConditionCondition :=
  ⟨cartanMatrixIdentity, powBoundInProof_1696, fun _ _ _ _ _ _ _ _ _ _ S κ c h _ hq => rangeEqIdeal mNePolynomial coeffEqSign minimalPrimesInProof S κ c h hq⟩
end UniformPoints.EqUpdateIffUncountableTheory.Y
