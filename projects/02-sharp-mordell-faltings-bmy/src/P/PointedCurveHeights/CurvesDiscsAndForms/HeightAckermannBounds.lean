import P.PointedCurveHeights.RootDifferenceHeights.HeightOneSpectrumNatGenerator
import P.PointedCurveHeights.CurvesDiscsAndForms.MaxLeIoi
import P.PointedCurveHeights.DiscFormComparison.Filter
import P.PointedCurveHeights.PointedCurveNormalForms.FramePre
import P.PointedCurveHeights.CurvesDiscsAndForms.Genus
import P.PointedCurveHeights.CurvesDiscsAndForms.JumpAckDescends
import P.PointedCurveHeights.DiscFormComparison.FactorialConditionMonicCondition
import P.PointedCurveHeights.CurvesDiscsAndForms.IdealNeZero
import P.PointedCurveHeights.FamilyHeightBounds.SubmoduleSubfield

namespace Arithmetic.SmoothCurve
open MilnorWood

def HeightAckermannBounds : Prop := ∀ s : ℕ,
  (∀ n ≤ s, LineHeightWith n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5))) ∧ ∀ g, 0 < g →
    (g ≤ s → DiscHeightAt g s (1 / (s + 1)) (ack 19 (s + 5)) ∧
      HeightWith g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)) ∧ ∀ n, g + n ≤ s →
    PairHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5)) ∧ PoleHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

def CanonicalAckermannBounds : Prop := ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  CanonicalHeightWith g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

def DivisorAckermannBounds : Prop := ∀ s n : ℕ,
  (2 ≤ n → n ≤ s → DivisorFormsAt 0 n s (1 / (s + 1)) (ack 16 (s + 5) + 4 * s)) ∧
    ∀ g, 0 < g → g + n ≤ s → DivisorFormsAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

theorem ackCondition_13 (line : AckCondition) (point : GenusImpl.AckCondition_4) (pair : AckCondition_5) :
    HeightAckermannBounds := fun s =>
  ⟨fun n le => goodLogBound_4 curveFunctionFieldFacts topFilter_3 CoversAndRothBounds.univIdentity_4 (by positivity) (line s n le).2.1,
    fun g pos => ⟨fun le => ⟨goodLogBound_3 curveFunctionFieldFacts topFilter_3 pos (point s g pos le),
        goodLogBound curveFunctionFieldFacts topFilter_3 pos ((SharpnessExamples.addIff_11 _ _ _ _).1
          (DiscFormComparison.filterInProof_2.top GenusImpl.NormalForms.framePre g s _ _ pos (point s g pos le)))⟩,
      fun n le => ⟨goodLogBound_2 curveFunctionFieldFacts topFilter_3 pos (pair s g n pos le).2,
        injGood curveFunctionFieldFacts topFilter_3 pos (MarkedCurves.ValuationSubringSubfieldDerivation.factorialConditionMonicCondition.1 g n s _ _ pos (pair s g n pos le).1)⟩⟩⟩

theorem heightAckermannBounds : HeightAckermannBounds := ackCondition_13 MilnorWood.maxLeIoi genusInProof_7 jumpAckDescends

theorem canonicalAckermannBounds : CanonicalAckermannBounds := fun s g n pos le =>
  ((submoduleSubfieldTop.branchInProof_17 _ _ _ 0 _).2 n).2 (((heightAckermannBounds s).2 g pos).2 n le).2

theorem divisorAckermannBounds : DivisorAckermannBounds := fun s n =>
  ⟨fun two le => (submoduleSubfield_26 n two).1 s _ _ ((heightAckermannBounds s).1 n le),
    fun g pos le => submoduleSubfield_17 g n s _ _ pos (((heightAckermannBounds s).2 g pos).2 n le).1⟩

end Arithmetic.SmoothCurve
