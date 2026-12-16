import P.TranscendenceValuations.CurvePlaces.PointsUniformCondition
import P.TranscendenceValuations.CurvePlaces.Count
import P.TranscendenceValuations.CurvePlaces.DownForallMemRange
set_option autoImplicit false
namespace UniformPoints.ValuationLeOneIffPowLePowLeftTheory.Y
open UniformPoints.W
theorem idealSpan_4 (evalEqFderiv : UniformPoints.Y.SubringCharZeroCondition) (valuationSubringGtMax : UniformPoints.Y.SubmoduleCutOutInWeightCondition) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) : UniformPoints.Y.PointsUniformCondition := fun va wp => by
  obtain ⟨C, c, hC⟩ := evalEqFderiv va wp
  obtain ⟨D, d, hD⟩ := valuationSubringGtMax
  have key : UniformPoints.PointBounds.Uniformly fun B K X => ∃ a b, a * b + a + b ≤ B ∧ submonoidEnd_2 a b (UniformBounds.GeneralPosition.points K X) X := fun k _ _ _ σ N l t i K r X x => by
    have m := Nat.mul_le_mul_right σ l
    have s : Bd 21 2 σ (σ * σ + σ) := .add (.mul .subInProof_2 .subInProof_2) .subInProof_2
    have a := Bd.eNNRealIdentity (c _) s
    have b := Bd.eNNRealIdentity (d _) (Bd.add a s.mono)
    exact ⟨_, _, (Bd.add (j := 1000200) (.add (.mul a.mono b.mono) a.mono) b.mono).trans (algebraMapMemEval (by omega) (by omega)), push (fun _ _ _ _ _ _ j g => UniformBounds.EssFiniteTypeIffFgTopIffTheory.valuationLeFinrank sub j g) K r x
      (fun Y y => hC _ k _ (by omega) t i Y (cutOutInWeight_3 y (by omega))) fun Z z f => (hD _ k _ (by omega) Z (cutOutInWeight_3 z (by omega))).2 N (by omega) f⟩
  refine ⟨fun k _ _ _ σ N l t i K r X x g => ?_, fun k _ _ _ σ N l t i K r X x => ?_, fun k _ _ _ σ N l t i K r X x g => ?_⟩ <;> obtain ⟨a, b, e, h⟩ := key k σ N l t i K r X x
  · exact (totalDegreeEqZero h g).imp fun _ p => ⟨p.1.trans (le_trans (by omega) e), p.2⟩
  · exact h.imp fun _ p => ⟨p.1.trans (Nat.cast_le.2 (le_trans (by omega) e)), p.2.1, fun Z z => ⟨(p.2.2 Z z).1, cutOutInWeight_3 (p.2.2 Z z).2.1 (le_trans (by omega) e), (p.2.2 Z z).2.2⟩⟩
  · exact (countImpl h g).trans (Nat.cast_le.2 (le_trans (by omega) e))
end UniformPoints.ValuationLeOneIffPowLePowLeftTheory.Y
