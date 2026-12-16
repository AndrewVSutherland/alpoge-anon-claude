import P.MilnorWoodMethod.BranchedCoverFunctions.MeasurableEqDeriv
import P.MilnorWoodMethod.BranchedCoverFunctions.IndicatorEqElim

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

theorem halfPosHalfLeSelf : ArithmeticCondition_357 := by
  intro sh _ X _ C k β e σ r hC h g hg
  have hρ : 0 < r / 2 := half_pos h.1
  have hρr : r / 2 ≤ r := half_le_self h.1.le
  have key := fun i => MeasurableSetTsumEqZeroTheory.measurableEqDeriv (f := elimInProof_11 (β i) (e i))
    (h := fun s => (g (σ i s) : ℝ≥0∞)) (AddSubgroupRealCondition.isOpenInProof_5 (e i) (r / 2))
    (fun s hs => (AddSubgroupRealCondition.differentiableAtInProof_5 _ _ hs.1).differentiableWithinAt)
    (fun s hs => AddSubgroupRealCondition.derivNeZero_3 _ (h.2.2.1 i).1 hs.1)
    (ENNReal.continuous_coe.comp_continuousOn (hg.comp ((h.2.2.1 i).2.2.1.mono (AddSubgroupRealCondition.transLeSubset _ hρr))
      fun s hs => ((h.2.2.1 i).2.2.2 s (AddSubgroupRealCondition.transLeSubset _ hρr hs)).1))
  have hm := (AddSubgroupRealCondition.isOpenInProof_6 C.Δ (r / 2)).measurableSet
  rw [MeasurableSetTsumEqZeroTheory.sumIdentity_196, ← lintegral_add_compl _ hm, ← lintegral_indicator hm, ENNReal.add_lt_top,
    and_iff_left (MeasurableSetTsumEqZeroTheory.sumLtTop sh hC hρ hg),
    lintegral_congr (MeasurableSetTsumEqZeroTheory.indicatorEqElim h hρ hρr fun x => g x),
    lintegral_finsetSum _ fun i _ => (key i).1, ENNReal.sum_lt_top]
  simp only [Finset.mem_univ, forall_const, fun i => (key i).2]

end Arithmetic.MilnorWood.BranchedCoverAnalysis
