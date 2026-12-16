module
public import P.BombieriLangHeights.ExplicitHeights.Regular

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

theorem linearIndependentIdentity : MaxCandidateOrderCondition := by
  intro hcardToFinset transfer sections transferSections_2 regular pivotPivotCard impArithmeticGt lang transferSections count eNNReal_13
  refine ⟨fun ⟨h₀, hc, hGGIndepHspanHsize⟩ => ?_, fun ⟨h₀, hc, hGGIndepHspanHsize⟩ => ?_⟩
  · have tendstoGtCoeff := arithmeticInProof_93 hGGIndepHspanHsize
    have ce := h₀.liftInProof_3 0 fun _ h => hcardToFinset _ _ h
    have wittVector_6 := h₀.liftInProof_3 0 fun _ h =>
      transfer _ _ h (tendstoGtCoeff.at h₀ 0).existsLift.1 (tendstoGtCoeff.at h₀ 0).existsLift.2.2.2.2.2.2.1
    have coeffEqSign := h₀.liftInProof_3 1 fun _ h =>
      pivotPivotCard _ _ h (tendstoGtCoeff.at h₀ 1).existsLift.1 (ce.at h₀ 1) (wittVector_6.at h₀ 1)
    have existsAnalyticAtMulPos := h₀.liftInProof_3 2 fun _ h =>
      (impArithmeticGt _ _ h (tendstoGtCoeff.at h₀ 2).existsLift.1 (tendstoGtCoeff.at h₀ 2).existsLift.2.2.2.2.2.2.2.1 (coeffEqSign.at h₀ 2)).1
        (tendstoGtCoeff.at h₀ 2).vojtaConstArithmetic
    have hs := h₀.liftInProof_3 0 fun _ h => sections _ _ h (tendstoGtCoeff.at h₀ 0).existsLift.1
      (tendstoGtCoeff.at h₀ 0).existsLift.2.2.2.2.2.2.2.1 (tendstoGtCoeff.at h₀ 0).encardInProof
    have la := h₀.liftInProof_3 3 fun _ h => (lang _ _ h (hs.at h₀ 3)).1 (existsAnalyticAtMulPos.at h₀ 3)
    have fromBlocksIdentity := h₀.liftInProof_3 4 fun _ h => transferSections regular _ _ h (la.at h₀ 4)
    have pc := h₀.liftInProof_3 0 fun _ h => count _ _ h
    have lc := h₀.liftInProof_3 5 fun _ h =>
      eNNReal_13 _ _ h (pc.at h₀ 5) (la.at h₀ 5) (fromBlocksIdentity.at h₀ 5)
    have top : ∀ b, (jump ackInProof)^[99 ^ 0] b ≤ jumpVojtaConst b := fun b => by
      rw [pow_zero, Function.iterate_one]; exact le_rfl
    exact ⟨transferSections_2 _ hc, (existsAnalyticAtMulPos.next h₀) _ top, (la.next h₀) _ top, (fromBlocksIdentity.next h₀) _ top,
      (lc.next h₀) _ top⟩
  · have tendstoGtCoeff := arithmeticInProof_93 hGGIndepHspanHsize
    have coeffEqSign := h₀.liftInProof_3 0 fun _ h =>
      pivotPivotCard _ _ h (tendstoGtCoeff.at h₀ 0).weak.existsLift.1 (tendstoGtCoeff.at h₀ 0).hcardToFinset (tendstoGtCoeff.at h₀ 0).transfer
    have existsAnalyticAtMulPos := h₀.liftInProof_3 1 fun _ h => (impArithmeticGt _ _ h (tendstoGtCoeff.at h₀ 1).weak.existsLift.1
      (tendstoGtCoeff.at h₀ 1).weak.existsLift.2.2.2.2.2.2.2.1 (coeffEqSign.at h₀ 1)).2 (tendstoGtCoeff.at h₀ 1).vojtaConstArithmetic
    have hs := h₀.liftInProof_3 0 fun _ h => sections _ _ h (tendstoGtCoeff.at h₀ 0).weak.existsLift.1
      (tendstoGtCoeff.at h₀ 0).weak.existsLift.2.2.2.2.2.2.2.1 (tendstoGtCoeff.at h₀ 0).weak.encardInProof
    have la := h₀.liftInProof_3 2 fun _ h => (lang _ _ h (hs.at h₀ 2)).2 (existsAnalyticAtMulPos.at h₀ 2)
    have top : ∀ b, (jump jumpAck)^[99 ^ 0] b ≤ effectiveFormJump_3 b := fun b => by
      rw [pow_zero, Function.iterate_one]; exact le_rfl
    exact ⟨transferSections_2 _ hc, (existsAnalyticAtMulPos.next h₀) _ top, (la.next h₀) _ top⟩

end Arithmetic.ExplicitHeights
