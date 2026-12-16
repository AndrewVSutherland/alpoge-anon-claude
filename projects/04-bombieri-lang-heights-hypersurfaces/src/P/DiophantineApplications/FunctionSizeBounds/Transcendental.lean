module

public import P.DiophantineApplications.CurveDerivativeSizes.ArithmeticConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Polynomial Corollaries.Curves

namespace ArithmeticConditionCondition_104

theorem smoothInProof_18 {F K' : Type} [Field F] [Field K'] [Algebra F K'] {ι : Type} (tableInProof_18 : MatrixIsSymmHermiteHermiteData F K')
    (e : ι ≃ tableInProof_18.CardCarrier) (f : ι → K') (hf : ∀ a, f a = tableInProof_18.s (e a)) (hreg : ∀ a, RelIndexCondition F tableInProof_18.t (f a)) :
    tableInProof_18.SmoothImpl := by
  intro a'
  have h := hreg (e.symm a')
  rwa [hf, Equiv.apply_symm_apply] at h

end ArithmeticConditionCondition_104

open ArithmeticConditionCondition_104 in
theorem transcendentalInProof_27 : ArithmeticConditionCondition_104 := by
  intro hRed hGInProof_20 hGInProof_16 spanInProof_20 submonoidCondition_6 stepsInProof k K _ _ _ _ G t y hK hG
  obtain ⟨𝓑, hcoverHstep_2, memUnivPi⟩ := hGInProof_16 k K hK t hG.transcendental
  obtain ⟨Γ₁, Γ', hSubMembershipBound⟩ := hRed k K G t y 𝓑 hG hcoverHstep_2
  obtain ⟨Γ₂, smulRe⟩ := hGInProof_20 submonoidCondition_6 stepsInProof k K G t y 𝓑 hK hG hcoverHstep_2 memUnivPi Γ'
  classical
  refine ⟨Γ₁ ∪ Γ₂, fun F _ _ z hz K' _ _ t' y' hG' => ?_⟩
  have hz₁ : TendstoHeightPushCondition z Γ₁ := ⟨fun g hg => hz.1 g (Finset.mem_union_left _ hg), hz.2⟩
  have hz₂ : TendstoHeightPushCondition z Γ₂ := ⟨fun g hg => hz.1 g (Finset.mem_union_right _ hg), hz.2⟩
  obtain ⟨w, hw, hoverImpl, hwt, hwy, hreg⟩ := smulRe F z hz₂ K' t' y' hG'
  obtain ⟨tableInProof_18, e, hHGHover, hs⟩ := hSubMembershipBound F z hz₁ K' t' y' hG' w hw hoverImpl hwt hwy
  have hsmImpl : tableInProof_18.SmoothImpl :=
    smoothInProof_18 tableInProof_18 e (fun a => w.val (𝓑.s a)) hs (fun a => hHGHover ▸ hreg a)
  rw [((spanInProof_20 F K' tableInProof_18).2.2.2.1 hsmImpl), ((spanInProof_20 k K 𝓑).2.2.2.1 memUnivPi), Fintype.card_congr e]

end Arithmetic.CurveFunctionFields
