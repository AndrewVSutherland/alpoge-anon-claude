import P.CurvesOverFunctionFields.SemistableReduction.Subring
import P.CurvesOverFunctionFields.SemistableReduction.AlgebraMapIff
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct
import P.CurvesOverFunctionFields.SemistableReduction.PowIff

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem logBoundSim : ArithmeticCondition_196 := by
  intro hC hG hK pderivInProof_11 L Ω F _ _ _ _ _ _ b S V hb hV f l hf
  have k := hK L Ω F b S V hb hV
  have ch := pderivInProof_11 L Ω F b S V hb hV f hf
  have sh : ∀ w, ContinuousOnPtsCondition b w (f - coeffEqSupport Ω l) ↔ ContinuousOnPtsCondition b w f := fun w =>
    ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.2.2 1 _ (by simp) (hb.logBound_5 l), fun h => by
      simpa [sub_eq_add_neg] using ((hG L Ω F b hb w _).2 h).2.2.2 1 _ (by simp) (hb.logBound_5 (-l))⟩
  have hf' : GroundBasisCondition b V.v (f - coeffEqSupport Ω l)⁻¹ := fun w => by
    rw [← hf w, ← sh]
    exact ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.1, fun h => ((hG L Ω F b hb w _).2 h).2.1⟩
  have ch' := pderivInProof_11 L Ω F b S V hb hV _ hf'
  have u1 : ∀ i, V.v i (f - coeffEqSupport Ω l) = 1 := fun i => ((hG L Ω F b hb _ _).2 ((sh _).2 (ch.algebraicIndependentIdentity i))).1
  have r1 : ∀ i, V.red i (f - coeffEqSupport Ω l) = V.red i f - algebraMap L _ l := fun i => by
    rw [hV.redIdentity (ch.self.2 i) (by rw [hV.ext]; exact hb.logBound_5 l), hV.polynomialIdentityEqAlgebraMap]
  have tendstoGtAtTop : ∀ i, V.red i f - algebraMap L _ l ≠ 0 := fun i => sub_ne_zero.2 (((k.algebraicIndependentIdentity i f).1 (ch.algebraicIndependentIdentity i)).2 l)
  have p1 : ∀ β, V.CoeffEvalCondition (f - coeffEqSupport Ω l)⁻¹ β ↔ ¬(V.CoeffEvalCondition f β ∧ V.ev β f = l) := fun β => by
    unfold ValuationRedRedData.CoeffEvalCondition ValuationRedRedData.ev
    rw [hV.redIdentity_2 (u1 _), r1, ← algebraMapIff_3 hC, ← notInvNeZeroOrderIdentity hC _ (tendstoGtAtTop _), not_not]
  refine ⟨hf', fun β => ⟨p1 β, ?_⟩, fun β β' h hl => ?_⟩
  · unfold ValuationRedRedData.CoeffEvalCondition ValuationRedRedData.ev
    rw [← algebraMapIff_3 hC, map_zero, sub_zero, hV.redIdentity_2 (u1 _), r1, ← notInvNeZeroOrderIdentity hC _ (inv_ne_zero (tendstoGtAtTop _)), inv_inv,
      algebraMapIff_20 hC]
  · have hl' : V.ev β' f ≠ l := h.2.2 f ch.self ▸ hl
    refine ⟨(p1 β).2 fun hh => hl hh.2, (p1 β').2 fun hh => hl' hh.2, fun a ha => ?_⟩
    obtain ⟨n, hn⟩ := existsPlace_2 hC (sub_ne_zero.2 (ch.tNeAlgebraMap _)) ha.1
    have hp : ∀ i, V.v i ((f - coeffEqSupport Ω l) ^ n) ≤ 1 := fun i => by simp [u1]
    have e : ∀ γ, V.CoeffEvalCondition f γ → V.ev γ f ≠ l → V.ev γ (a * (f - coeffEqSupport Ω l) ^ n) = V.ev γ a * (V.ev γ f - l) ^ n :=
      fun γ h1 h2 => by
        have h3 := (algebraMapIff_20 hC γ.2 _ l).2 h1
        unfold ValuationRedRedData.ev
        rw [hV.polynomialIdentityIdentity _ _ _ (ha.2 _) (hp _), hV.redIdentity_4 (u1 _).le, r1, γ.2.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc
          hC.ratFunc_2 (ch'.reg a ha γ ((p1 γ).2 fun hh => h2 hh.2)) (γ.2.powMem hC h3 n), γ.2.valuationEqUnder hC h3,
          γ.2.valuationBound_11 hC h1 (γ.2.algebraMapInProof_4 hC.ratFunc l), γ.2.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]
    have := h.2.2 _ ⟨fun x hx => hn x ((algebraMapIff_20 hC x f _).2 hx), fun i => hV.mulLeOne (ha.2 i) (hp i)⟩
    rw [e β h.1 hl, e β' h.2.1 hl', h.2.2 f ch.self] at this
    exact mul_right_cancel₀ (pow_ne_zero _ (sub_ne_zero.2 hl')) this

end Arithmetic.FunctionFieldCurves.NodalReduction
