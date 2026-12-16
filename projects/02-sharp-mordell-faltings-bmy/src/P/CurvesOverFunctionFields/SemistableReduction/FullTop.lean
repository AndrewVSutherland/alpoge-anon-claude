import P.CurvesOverFunctionFields.SemistableReduction.Subring
import P.CurvesOverFunctionFields.SemistableReduction.AlgebraMapIff
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct
import P.CurvesOverFunctionFields.SemistableReduction.PowIff

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem fullTop_2 : ArithmeticCondition_126 := by
  intro hC hK pderivInProof_11 hS hO hB hL L Ω F _ _ _ _ _ _ b S V hb hV f β hn hβ
  have k := hK L Ω F b S V hb hV
  have ch := pderivInProof_11 L Ω F b S V hb hV f hn.full
  have existsCastSubmatrix := (hO L Ω F b S V hb hV f hn).2.2
  have go : V.ArithmeticOrderCarrier Ω f β (S.topInProof β) := (existsCastSubmatrix β _ hβ).2 (Or.inr rfl)
  have slope : ∀ a, a ≠ 0 → ∑ᶠ (x) (_ : V.submoduleResidueField b f β x), x.valuationIdentity a =
      V.idealInProof Ω β a + if β ∈ S.rangeBound then V.idealInProof Ω (S.topInProof β) a else 0 := fun a ha => by
    rw [hS L Ω F b S V hb hV f β a hn.full hβ ha, sumIdentity_37 _ _ {β, S.topInProof β} fun γ h _ => by
      simpa using (existsCastSubmatrix β γ hβ).1 h, Finset.filter_true_of_mem fun γ h => (existsCastSubmatrix β γ hβ).2 (by simpa using h)]
    split_ifs with h
    · exact Finset.sum_pair (S.rangeBoundIffOnePoint.1 h).symm
    · simp [S.rangeBoundIffTop.1 h]
  have unit : ∀ s ∈ V.A Ω f, ∀ γ, V.CoeffEvalCondition f γ → V.ev γ s = 1 →
      s ≠ 0 ∧ V.v γ.1 s = 1 ∧ V.v γ.1 s⁻¹ ≤ 1 ∧ V.CoeffEvalCondition s⁻¹ γ := fun s hs γ hγ h =>
    addDistinct hC hV ⟨hs.2 _, ch.reg s hs γ hγ⟩ fun hh => one_ne_zero (h.symm.trans ((aevalIff_9 hC).1 hh).2.2)
  refine ⟨by_contra fun h => ?_, fun a ha => ?_, fun y hy => ?_, slope⟩
  · have pos : ∀ γ, V.CoeffEvalCondition f γ → 1 ≤ V.idealInProof Ω γ (f - coeffEqSupport Ω (V.ev γ f)) := fun γ hγ => by
      have h1 : V.v γ.1 (f - coeffEqSupport Ω (V.ev γ f)) = 1 := (ch.algebraicIndependentIdentity _ _).2.trans (max_eq_left (hb.logBound_5 _))
      rw [k.qEqIdeal γ _ 1 (by rwa [one_smul]), one_smul]
      exact (γ.2.valuationIdentityIff ((hV.redIff h1.le).1 h1)).1 (logBound_187 hC hb hV ⟨ch.self.2 _, hγ⟩).2
    have h1 := slope _ (sub_ne_zero.2 (ch.tNeAlgebraMap (algebraMap L Ω (V.ev β f))))
    rw [sumIdentity_37 _ _ ∅ fun x hx _ => absurd ⟨x, hx⟩ h, Finset.filter_empty, Finset.sum_empty] at h1
    have h2 := pos β hβ
    have h3 := pos _ go.2.1
    rw [← go.2.2 f ch.self] at h3
    simp only [coeffEqSupport] at h2 h3
    split_ifs at h1 <;> omega
  · obtain ⟨s, hs, s1, hsa⟩ := hL L Ω F b S V hb hV f β hn hβ a ha
    have u := unit s hs β hβ s1
    have aevalMemSubmodule : V.CoeffEvalCondition a β := by
      simpa [u.1] using (polynomialIdentity_5 hC hV ⟨u.2.2.1, u.2.2.2⟩ ⟨hsa.2 _, ch.reg _ hsa β hβ⟩).2
    refine ⟨aevalMemSubmodule, fun x hx => ?_⟩
    have e1 : V.ev β (s * a) = V.ev β a := by
      unfold ValuationRedRedData.ev at s1 ⊢
      rw [hV.polynomialIdentityIdentity _ _ _ (hs.2 _) ha.2.1,
        β.2.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (ch.reg s hs β hβ) aevalMemSubmodule, s1, one_mul]
    have h1 := hx.2.2 s hs
    have h2 := hx.2.2 _ hsa
    rw [e1, x.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (hs.1 x hx.2.1) (ha.1 x hx)] at h2
    have h3 := hb.eRealLeDeg h2
    rw [s1] at h1
    rw [map_mul, (hb.iffMapAddEqOfLtRightAlgebraMap h1).2 one_ne_zero, one_mul] at h3
    have h4 : b ((x.val s - algebraMap L Ω 1) * x.val a) < 1 := by
      rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 h3
    convert b.map_sub_lt h2 h4 using 2
    rw [map_one]; ring
  · obtain ⟨s, hs, a, ha, s1, -, r1, r2⟩ := hB L Ω F b S V hb hV f β y hn hβ hy
    have u := unit s hs β hβ s1
    have u' := unit s hs _ go.2.1 (go.2.2 s hs ▸ s1)
    refine ⟨a / s, ⟨fun x hx => ?_, by simpa [u.2.1] using ha.2 _, by simpa [u'.2.1] using ha.2 _⟩, ?_, fun h => ?_⟩
    · have h1 := (x.valuationIdentityIff_2 hC u.1 (hs.1 x hx.2.1)).1 fun h => by simpa [h, s1] using hx.2.2 s hs
      simpa [div_eq_mul_inv] using x.algebraMapInProof_3 hC.unfoldVAdd (ha.1 x hx.2.1) (x.inrOrderIdentity hC u.1 h1)
    · rw [hV.redIdentity_3 (ha.2 _) u.2.1, r1, mul_div_cancel_right₀ _ ((hV.redIff (hs.2 _)).1 u.2.1)]
    · rw [hV.redIdentity_3 (ha.2 _) u'.2.1, r2 h, Algebra.smul_def,
        mul_div_cancel_right₀ _ ((hV.redIff (hs.2 _)).1 u'.2.1)]

end Arithmetic.FunctionFieldCurves.NodalReduction
