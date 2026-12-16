import P.CurvesOverFunctionFields.HeightDuality.SuccNsmulSupLeIff
import P.CurvesOverFunctionFields.HeightDuality.SpanRangeMean

noncomputable section

namespace Arithmetic.ModuliHeights.HeightDuality

open FunctionFieldCurves IntermediateField Module Set
open scoped NNReal Classical

theorem meanAevalIdentity : LiftConditionLiftCondition_4 := by
  rintro ad F M _ _ _ _ ⟨L, Ω, _, _, _, t, i, hb, hi, rfl⟩
  have hM := ad.mean L Ω t hb
  have hs := fun A : Finset M => (ArithmeticActionCondition.SupSupDistribLeftZeroDefTheory.aevalIdentity_17 hM i A).1
  refine ⟨fun A B S h => ?_, fun A B ⟨f, pairIdentity, hf⟩ => ?_⟩
  · refine Eq.trans (congrArg eNNRealLeBall (funext fun b => ?_)) (hM.vInProof.add _ _ (hs A) (hs B))
    exact congrFun h (b.1.comap i)
  · have h0 := (map_ne_zero i).2 pairIdentity
    obtain ⟨h1, h2⟩ := hM.product _ h0
    refine (hM.vInProof.mono hM.both (hs A) (hM.map₂ (· + ·) _ _ (by simp) (hs B) h1) fun b => ?_).trans
      ((hM.vInProof.add _ _ (hs B) h1).trans (by rw [h2, add_zero, ht])).le
    have h3 := hf (b.1.comap i) fun c hc => by
      obtain ⟨l, hl⟩ := hi c
      rw [Valuation.comap_apply, hl]
      exact b.2.1 l fun e => hc (by simpa [e] using hl)
    have h4 : Real.log (b.1 (i f)) ≤ isAlgClosedIsLocalRing id B (b.1.comap i) - isAlgClosedIsLocalRing id A (b.1.comap i) :=
      (Real.log_le_iff_le_exp (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 h0)))).2 h3
    change isAlgClosedIsLocalRing id A (b.1.comap i) ≤ isAlgClosedIsLocalRing id B (b.1.comap i) + -Real.log (b.1 (i f))
    linarith

end Arithmetic.ModuliHeights.HeightDuality
