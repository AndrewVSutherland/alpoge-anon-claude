import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem hclosureGen : ArithmeticConditionCondition_51 := by
  intro hC hSt hK extInProof_4 hMem_2 hclosureImpl hFLeM_2 k F _ _ _ _ X hg Q hclosureInProof_2 Δ hΔ
  have gen : ∀ (o : PlaceImpl k F) (m : ℤ) (i : ℕ), m ≤ 4 * genusImpl k F - 4 →
      ∀ s ∈ box (pImpl k (.single o m)) (pImpl k (.single o m)) ⊓ valuationBound_4 X.D i, s ≠ 0 → Δ.valuationIdentity (Q.ι s) = i →
        Q.LeadInlCarrier Δ 12 12 i := by
    intro o m i hm s hs hs0 hordImpl P'
    rcases Q.maximalIdealEqLog P' with ⟨P, hP⟩ | groupInProof_3
    · obtain ⟨s', hs', hNeInProof, he⟩ :=
        hclosureImpl k F X hg Q (.single o m) i (by rw [finsuppEqMul]; exact hm) s hs hs0 P' P hP
      obtain ⟨hKP, hnm, -⟩ := (hK k F X hg Q).1 P' P hP
      have hMulIdentity_93 : Δ ≠ P' := fun h => hnm (h ▸ hΔ.1)
      refine ⟨s', hs', hNeInProof, ?_⟩
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_apply, if_neg hMulIdentity_93,
        hKP, smul_eq_mul, neg_zero, add_zero]
      exact he
    · obtain ⟨-, h2, h3⟩ := hFLeM_2 k F X hg Q hclosureInProof_2 Δ hΔ o m i hm s hs hs0 P' groupInProof_3
      have hK0 := ((hK k F X hg Q).2 P' groupInProof_3).1
      by_cases hMulIdentity_93 : P' = Δ
      · obtain ⟨s', hs', hNeInProof, he⟩ := h2
        refine ⟨s', hs', hNeInProof, ?_⟩
        rw [hMulIdentity_93] at he hK0 ⊢
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_eq_same, hK0,
          smul_zero, zero_add, he, hordImpl]
        ring
      · obtain ⟨s', hs', hNeInProof, he⟩ := h3 hMulIdentity_93
        refine ⟨s', hs', hNeInProof, ?_⟩
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_apply,
          if_neg (Ne.symm hMulIdentity_93), hK0, smul_zero, neg_zero, add_zero, he]
  obtain ⟨o⟩ : Nonempty (PlaceImpl k F) := by
    have := hC.ratFunc_8 k F
    exact inferInstance
  have hOneLeInvIdentity : Q.ι ((1 : F) ⊗ₜ[k] (1 : F)) = 1 := by
    rw [FrameDerivationCondition_2.algebraMapIdentity_38, map_one, map_one, map_one, one_mul]
  have h1 : (1 : F) ∈ pImpl k (.single o 0) := by
    rw [Finsupp.single_zero]
    simpa using algebraMapMembership_4 hC.placeCondition hC.ratFunc (F := F) (1 : k)
  have hne1 : (1 : F) ⊗ₜ[k] (1 : F) ≠ 0 := fun h => by
    have := congrArg Q.ι h
    rw [hOneLeInvIdentity, map_zero] at this
    exact one_ne_zero this
  refine ⟨gen o 0 0 (by omega) _ (Submodule.mem_inf.2 ⟨boxMembership h1 h1, by rw [placeAeval]; trivial⟩) hne1
    (by rw [hOneLeInvIdentity, Δ.valuationIdentityIffExp hC.unfoldVAdd]; rfl), fun j hj => ?_⟩
  obtain ⟨s, hs, hs0⟩ := hSt k F X j (.single o (4 * genusImpl k F - 4)) hj (by rw [finsuppEqMul])
  have hinj := (extInProof_4 k F X hg Q).1
  have hAlgebraMapNeRoot : Q.ι s ≠ 0 := fun h => hs0 (hinj (by rw [h, map_zero]))
  have hvan := ((hMem_2 k F X hg Q Δ hΔ j).1 s).1 (Submodule.mem_inf.1 hs).2
  have hj0 : (j : ℤ) ≤ Δ.valuationIdentity (Q.ι s) := (Δ.valuationIdentityIff hAlgebraMapNeRoot).1 hvan
  obtain ⟨⟨h0, h6Impl⟩, -, -⟩ := hFLeM_2 k F X hg Q hclosureInProof_2 Δ hΔ o (4 * genusImpl k F - 4) j le_rfl s hs hs0 Δ hΔ.1
  have hMulLeAdd : ((Δ.valuationIdentity (Q.ι s)).toNat : ℤ) = Δ.valuationIdentity (Q.ι s) := Int.toNat_of_nonneg h0
  refine ⟨(Δ.valuationIdentity (Q.ι s)).toNat, by omega, by omega, gen o _ _ le_rfl s
    (Submodule.mem_inf.2 ⟨(Submodule.mem_inf.1 hs).1, ((hMem_2 k F X hg Q Δ hΔ _).1 s).2 (Or.inr hMulLeAdd.le)⟩) hs0
    hMulLeAdd.symm⟩

end Arithmetic.FunctionFieldCurves.SlopeInequality
