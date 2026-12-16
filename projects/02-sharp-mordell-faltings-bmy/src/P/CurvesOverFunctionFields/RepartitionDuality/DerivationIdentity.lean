import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

theorem derivationIdentity (hFE : FrameCondition_3) {k F : Type} [Field k] [Field F] [Algebra k F] [hK : IrreducibleSubmoduleCondition k F] :
    Nonempty (Frame k F) := by
  obtain ⟨x, hx, -⟩ := hK.heightOneSpectrumEqAsIdeal
  have hnc : ∀ c : k, x ≠ algebraMap k F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hFE k F x hnc
  exact ⟨⟨x, D, hD⟩⟩

theorem EqnLocallyOpensToBaseData.finsuppEqMul {k F : Type} [Field k] [Field F] [Algebra k F] (P : PlaceImpl k F) (n : ℤ) :
    EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single P n : EqnLocallyOpensToBaseData k F) = n := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP
  exact Finsupp.sum_single_index rfl

theorem derivationIdentity_71 : FinrankConditionPlaceCondition_2 := by
  intro hCardLeR algebraMapInProof_152 hDN hLF hBallMembership hI hDD hZImpl hM hFE hIP
  have cardCondition_62 : GenusFinrankCondition := by
    intro k F _ _ _ _ E hE
    obtain ⟨Φ⟩ := derivationIdentity hFE (k := k) (F := F)
    have h := hCardLeR k F Φ E
    have isAlgebraicInProof_149 : (Φ.K - E).asIdealEqP < 0 := by
      rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, algebraMapInProof_152 k F Φ]; omega
    rw [hDN k F _ isAlgebraicInProof_149, finrank_bot] at h
    push_cast at h
    omega
  refine ⟨cardCondition_62, ?_, ?_⟩
  · intro k F _ _ _ _ E P hE
    have h1 := cardCondition_62 k F E (by omega)
    have h2 := cardCondition_62 k F (E - Finsupp.single P 1) (by rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, EqnLocallyOpensToBaseData.finsuppEqMul]; omega)
    rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, EqnLocallyOpensToBaseData.finsuppEqMul] at h2
    omega
  · intro k F _ _ _ _ E hE
    have := hIP k F
    obtain ⟨P⟩ : Nonempty (PlaceImpl k F) := inferInstance
    set A : EqnLocallyOpensToBaseData k F := E - (E.asIdealEqP + 1) • Finsupp.single P 1 with hA
    have hAevalEqMulLeMulRight : A.asIdealEqP = -1 := by
      rw [hA, EqnLocallyOpensToBaseData.aevalLeTotalDegree, EqnLocallyOpensToBaseData.minpolyLeNatDegree, EqnLocallyOpensToBaseData.finsuppEqMul]; ring
    have hMulLeExp_5 : A ≤ E := by
      intro Q
      rw [hA, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      have : 0 ≤ (Finsupp.single P (1 : ℤ)) Q := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      nlinarith
    have h := hBallMembership k F A E hMulLeExp_5
    rw [hDN k F A (by omega), finrank_bot, EqnLocallyOpensToBaseData.aevalLeTotalDegree, hAevalEqMulLeMulRight] at h
    push_cast at h
    omega

end Arithmetic.FunctionFieldCurves
