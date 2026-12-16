import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem chainsHcusp : InterConditionCondition := by
  intro cl hm hR L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ h1 hd n μ hn hμ
  obtain ⟨hl, hch⟩ := hm.chains L Ω F t ht hg X b S M hM hB β hβ
  obtain ⟨hvalImpl, hcusp, hgen, -⟩ := hm.skel L S
  have elimNode : β ∈ S.rangeBound := (Finset.mem_filter.1 hβ).1
  have honeImpl : ∀ P : PlaceImpl L (S.K β.1), ⟨β.1, P⟩ ∈ S.rangeBound → P = β.2 := by
    intro P hP
    have hvImpl : S.val β.1 = 1 := by
      have := hvalImpl β.1
      rw [hd, h1] at this
      omega
    have := Finset.card_le_one.1 hvImpl.le ⟨β.1, P⟩ (Finset.mem_filter.2 ⟨hP, rfl⟩) β (Finset.mem_filter.2 ⟨elimNode, rfl⟩)
    exact eq_of_heq (Sigma.mk.inj (this.trans (Sigma.eta β).symm)).2
  refine ⟨n • (S.X β.1).K + Finsupp.single β.2 (n + ⌊logLeNatAbs μ / M.differentialEqAevalAeval β⌋), ?_, fun q hq hvImpl hle => ?_⟩
  · rw [mLeAdd, mulIdentity_59, finsuppEqMul, cl.ratFunc_7, h1]
    push_cast
    have := (le_div_iff₀ hl).1 (Int.floor_le (logLeNatAbs μ / M.differentialEqAevalAeval β))
    linarith
  · obtain ⟨hreg, -, hc⟩ := hch n hn q hq hvImpl
    have red := (hR L Ω F t ht hg X b S M hM).2 n β.1
    have hNeInProof : M.ratFuncEqTop X n q β.1 ≠ 0 := (red.2.2.1 q hvImpl.le).2 hvImpl
    have hpos : sSupInProof X n b.1 q ≠ 0 := fun h0 => by
      have := (red.2.2.2.1 hn).2 q hq
      rw [hvImpl, h0] at this
      simp at this
    have h2 := valueNonneg_5 hle
    rw [mulBoundInProof_5 hμ hpos] at h2
    rw [cl.placeCondition]
    intro P
    by_cases hP : P = β.2
    · subst hP
      right
      have h3 : -β.2.valuationIdentity (M.ratFuncEqTop X n q β.1 * S.gen β ^ n) ≤ ⌊logLeNatAbs μ / M.differentialEqAevalAeval β⌋ := by
        rw [Int.le_floor, le_div_iff₀ hl]
        push_cast
        linarith
      rw [cl.unfoldVAdd _ _ _ _ _ hNeInProof (zpow_ne_zero _ (hgen β).1), PlaceImpl.valuationIdentityIdentity _ cl.unfoldVAdd (hgen β).1, (hgen β).2,
        hcusp, if_pos elimNode] at h3
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same]
      linarith
    · have := hreg P fun h => hP (honeImpl P h)
      simpa [Finsupp.single_apply, Ne.symm hP] using this

end Arithmetic.FunctionFieldCurves.SlopeInequality
