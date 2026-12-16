import P.CurvesOverFunctionFields.LocalNodalReduction.Ground
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.LocalImpl

open Module
open scoped NNReal Classical

theorem subSelfMapZero : GroundRedConditionCondition_5 := by
  intro G L Ω F _ _ _ _ _ _ t hB X b
  refine ⟨fun w z h => ?_, fun S V hV i => ?_⟩
  · have hz : X.D z ≠ 0 := by
      obtain ⟨D, hD⟩ := G.aevalEqAlgebraMap.frameCondition Ω F z fun e he => by
        have := (h e).2
        rw [he, sub_self, map_zero] at this
        exact absurd (this ▸ le_max_left _ _) (by simp)
      intro h0
      rw [G.aevalEqAlgebraMap.derivationCondition Ω F X.D D X.x X.hD] at hD
      simp [h0] at hD
    refine ⟨hz, fun f => ?_⟩
    rw [div_eq_inv_mul]
    exact (G.algebraicIndependentIdentity L Ω F t hB b w z h).2.1 (((X.D z)⁻¹ • X.D).restrictScalars ℤ) (fun c => by simp) (by simp [hz]) f
  · have analyticAtEqEval : ∀ f, V.v i f ≤ 1 → (∀ c, V.red i f ≠ algebraMap L (S.K i) c) → ContinuousOnPtsCondition b.1 (V.v i) f := by
      intro f hf hn c
      refine ⟨hV.ext i c, ?_⟩
      rcases le_or_gt (b.1 c) 1 with hc | hc
      · obtain ⟨l, hl⟩ := (G.spanRange_3.mean L Ω t hB).residue b c hc
        have hc' : V.v i (algebraMap Ω F c) ≤ 1 := by rwa [hV.ext]
        rw [max_eq_left hc, hV.redIff (hV.subLeOne hf hc'), hV.redIdentity hf hc',
          hV.redEqAlgebraMap (b.algebraMapLeOne_2 l) hl]
        exact sub_ne_zero.2 (hn l)
      · rw [max_eq_right hc.le, Valuation.map_sub_eq_of_lt_right, hV.ext]
        rw [hV.ext]
        exact hf.trans_lt hc
    have first := analyticAtEqEval _ (hV.frame i).1 fun c h => by
      have := (S.X i).hD
      rw [← (hV.frame i).2, h] at this
      simp at this
    exact ⟨first, (G.algebraicIndependentIdentity L Ω F t hB b _ _ first).1, analyticAtEqEval⟩

end Arithmetic.FunctionFieldCurves.LocalImpl
