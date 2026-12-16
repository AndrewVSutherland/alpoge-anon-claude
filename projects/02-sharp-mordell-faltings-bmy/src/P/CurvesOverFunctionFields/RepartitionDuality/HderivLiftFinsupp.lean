import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct
import P.CurvesOverFunctionFields.RepartitionDuality.DerivationIdentity

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

theorem hderivLiftFinsupp : PlaceConditionFrameCondition_3 := by
  intro hCardLeR algebraMapInProof_152 hderivLift hdInProof hI hDD hZImpl hM hFE hA hC hR k F _ _ _ _ P Q hg hPQ
  set E : EqnLocallyOpensToBaseData k F := Finsupp.single Q 1 - Finsupp.single P 1 with hE
  have hFinrankEqBy_6 : E.asIdealEqP = 0 := by rw [hE, EqnLocallyOpensToBaseData.aevalLeTotalDegree, EqnLocallyOpensToBaseData.finsuppEqMul, EqnLocallyOpensToBaseData.finsuppEqMul]; ring
  have hl := hderivLift k F E (by rw [hFinrankEqBy_6, hg]; norm_num)
  rw [hFinrankEqBy_6, hg] at hl
  have hNeInProof : pImpl k E ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hl; norm_num at hl
  obtain ⟨x, hxE, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeInProof
  rw [hI k F] at hxE
  have hgeImpl : ∀ R : PlaceImpl k F, -(E R) ≤ R.valuationIdentity x := fun R => (hxE R).resolve_left hx0
  have hD0 : ∀ R : PlaceImpl k F, (evalLePow k x + E) R = 0 := by
    have hnn : ∀ R, 0 ≤ (evalLePow k x + E) R := by
      intro R; rw [Finsupp.add_apply, valuationIdentityIdentity_4 hZImpl hx0]; have := hgeImpl R; omega
    have hsum : (evalLePow k x + E).asIdealEqP = 0 := by rw [EqnLocallyOpensToBaseData.mLeAdd, hDD k F x hx0, hFinrankEqBy_6]; ring
    intro R
    by_contra hR0Impl
    have hmem : R ∈ (evalLePow k x + E).support := Finsupp.mem_support_iff.mpr hR0Impl
    unfold EqnLocallyOpensToBaseData.asIdealEqP Finsupp.sum at hsum
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun R _ => hnn R)).mp hsum R hmem
    exact hR0Impl this
  have hValuationIdentityIdentity_38 : ∀ R : PlaceImpl k F, R.valuationIdentity x = -(E R) := by
    intro R; have := hD0 R; rw [Finsupp.add_apply, valuationIdentityIdentity_4 hZImpl hx0] at this; omega
  have numInProof_6 : E P = -1 := by
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg hPQ.symm, if_pos rfl]; norm_num
  have hGt_9 : E Q = 1 := by
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_pos rfl, if_neg hPQ]; norm_num
  have hAlgebraMapMembership : ∀ R, R ≠ P → R ≠ Q → E R = 0 := by
    intro R h1 h2
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg (Ne.symm h2),
      if_neg (Ne.symm h1)]; norm_num
  have hxP : P.valuationIdentity x = 1 := by rw [hValuationIdentityIdentity_38, numInProof_6]; norm_num
  have hxQ : Q.valuationIdentity x = -1 := by rw [hValuationIdentityIdentity_38, hGt_9]
  refine ⟨x, hxP, hxQ, fun R h1 h2 => by rw [hValuationIdentityIdentity_38, hAlgebraMapMembership R h1 h2]; norm_num, ?_⟩
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    intro c hc
    have hc0 : c ≠ 0 := by rintro rfl; exact hx0 (by simpa using hc)
    rw [hc, hC k F P c hc0] at hxP
    norm_num at hxP
  obtain ⟨_, valuationWithZero_4⟩ := hdInProof k F x hnc
  have hFinsuppIdentity_13 : evalLePow k x = Finsupp.single P 1 - Finsupp.single Q 1 := by
    ext R
    rw [valuationIdentityIdentity_4 hZImpl hx0, hValuationIdentityIdentity_38, hE]
    simp only [Finsupp.sub_apply]
    ring
  have hpd : (evalLePow k x).sumMax = 1 := by
    rw [hFinsuppIdentity_13]
    unfold EqnLocallyOpensToBaseData.sumMax
    rw [Finsupp.sum_of_support_subset _ (s := {P, Q}) ?_ _ (fun _ _ => by simp)]
    · rw [Finset.sum_pair hPQ]
      simp [Finsupp.single_apply, hPQ, hPQ.symm]
    · intro R hR
      rw [Finsupp.mem_support_iff] at hR
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra h
      push_neg at h
      apply hR
      simp [Finsupp.single_apply, Ne.symm h.1, Ne.symm h.2]
  rw [hpd] at valuationWithZero_4
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp (by exact_mod_cast valuationWithZero_4.symm)

end Arithmetic.FunctionFieldCurves
