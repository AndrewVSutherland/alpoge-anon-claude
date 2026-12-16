import P.CurvesOverFunctionFields.SemistableReduction.Subring
import P.CurvesOverFunctionFields.SemistableReduction.AlgebraMapIff
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct
import P.CurvesOverFunctionFields.SemistableReduction.PowIff

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem mulIdentityInd : ValuationConditionCondition_35 := by
  intro hP hG hK hD hB L Ω F _ _ _ _ _ _ b S V hb hV f a hf ha
  have k := hK L Ω F b S V hb hV
  have mulIdentity_5 := hP L Ω b hb
  have g : ∀ i, ContinuousOnPtsCondition b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  have gp := fun i => hG L Ω F b hb _ f (g i)
  have f1 := fun i => (k.algebraicIndependentIdentity i f).1 (g i)
  obtain ⟨d, e, e1, ind, co, algebraicIndependentNeZero, hEqInProof_40⟩ := hB L Ω F b S V hb hV f hf
  have ne : ∀ q, genIdentity b q = 1 → q ≠ 0 := fun q h h0 => by simp [(mulIdentity_5.zero q).2 h0] at h
  obtain ⟨p, q, q1Impl, h⟩ := co (Fin d) fun j => a * e j
  have p1 := fun j l => ((h j).2 l).trans (univSupIff.2 fun i => hV.mulLeOne (ha i) (e1 i j))
  choose p' hp using fun j l => mulIdentity_5.red _ (p1 j l)
  obtain ⟨q', hq⟩ := mulIdentity_5.red q q1Impl.le
  have q0 : q' ≠ 0 := fun h0 => ((mulIdentity_5.size _ _ hq).2.1 h0).ne q1Impl
  have tr := (gp S.pos.some).2.1
  obtain ⟨P₀, Q₀, u1, primrecGtUnpair⟩ := hD Ω Unit (fun _ => F) (fun _ => f) (fun _ => a) d (fun j _ => e j)
    (Matrix.of fun l j => p j l) q (fun _ => tr) (fun p h => ind p (h ())) (fun u => by
      obtain ⟨p, q, q1Impl, h⟩ := co Unit u
      exact ⟨p (), q, ne q q1Impl, fun _ => (h ()).1⟩) (ne q q1Impl) fun j _ => by rw [mul_assoc, (h j).1]; rfl
  obtain ⟨P, Q, d1, d2⟩ := hD L S.ι S.K (fun i => V.red i f) (fun i => V.red i a) d (fun j i => V.red i (e j))
    (Matrix.of fun l j => p' j l) q' (fun i => transcendentalInProof_4 (f1 i).2) algebraicIndependentNeZero hEqInProof_40 q0 fun j i => by
      have h1 : ∀ l, V.v i (aeval f (p j l)) ≤ 1 := fun l => ((gp i).1 _).trans_le (p1 j l)
      have := congrArg (V.red i) (h j).1
      rw [hV.polynomialIdentityIdentity _ _ _ (((gp i).1 q).trans q1Impl).le (hV.mulLeOne (ha i) (e1 i j)), hV.polynomialIdentityIdentity _ _ _ (ha i) (e1 i j),
        k.poly i f _ _ (f1 i).1 hq, k.sum _ _ _ _ fun l _ => hV.mulLeOne (h1 l) (e1 i l), ← mul_assoc] at this
      exact this.trans (Finset.sum_congr rfl fun l _ => by
        rw [hV.polynomialIdentityIdentity _ _ _ (h1 l) (e1 i l), k.poly i f _ _ (f1 i).1 (hp j l)]; rfl)
  have finrankEqSubmodule : ∀ n : ℕ, InlConditionLamCondition b (q ^ n) (q' ^ n) := fun n => by
    induction n with
    | zero => simpa using mulIdentity_5.lift 1
    | succ n ih => rw [pow_succ, pow_succ]; exact mulIdentity_5.polynomialIdentityIdentity _ _ _ _ ih hq
  refine ⟨_, _, _, _, P, Q, mulIdentity_5.polynomialIdentityEqDet d (Matrix.of fun l j => p j l) _ fun l j => hp j l, finrankEqSubmodule d, pow_ne_zero _ q0, ?_,
    d1, d2⟩
  simp only [Finset.univ_unique, Finset.prod_singleton] at u1
  refine mul_right_cancel₀ (b := aeval f (Q₀ default)) (fun h0 => tr ⟨_, (primrecGtUnpair _).1, h0⟩) ?_
  rw [← map_mul, u1, map_mul, ← (primrecGtUnpair _).2]
  ring

end Arithmetic.FunctionFieldCurves.NodalReduction
