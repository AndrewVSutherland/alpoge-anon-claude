import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

private theorem mulIdentity_652 (hZImpl : PlaceValuationIdentityCondition_6) {x : F} (hx : x ≠ 0) :
    (mapRangeMax k x).asIdealEqP = (evalLePow k x).sumMax := by
  have hfin : (Function.support fun P : PlaceImpl k F => max 0 (-(P.valuationIdentity x))).Finite := by
    refine (hZImpl k F x hx).subset fun P hP => ?_
    intro h0
    apply hP
    simp only [h0, neg_zero, max_self]
  have happ : ∀ P : PlaceImpl k F, mapRangeMax k x P = max 0 (-(P.valuationIdentity x)) := fun P =>
    EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ hfin P
  have hsub : (mapRangeMax k x).support ⊆ (evalLePow k x).support := by
    intro P hP
    rw [Finsupp.mem_support_iff] at hP ⊢
    rw [valuationIdentityIdentity_4 hZImpl hx]
    intro h0
    apply hP
    rw [happ, h0, neg_zero, max_self]
  unfold EqnLocallyOpensToBaseData.asIdealEqP EqnLocallyOpensToBaseData.sumMax
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => rfl), Finsupp.sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [happ, valuationIdentityIdentity_4 hZImpl hx]

private theorem finrankBound_109 (hM : PlaceValuationIdentityCondition_2) (hZImpl : PlaceValuationIdentityCondition_6) (hF : FiniteDimensionalCondition)
    (hI : PlaceCondition_2) (A : EqnLocallyOpensToBaseData k F) {z : F} (hz : z ≠ 0) :
    Module.finrank k (pImpl k (A - evalLePow k z)) ≤ Module.finrank k (pImpl k A) := by
  have := hF k F A
  have hmapImpl : ∀ f ∈ pImpl k (A - evalLePow k z), LinearMap.mulLeft k z⁻¹ f ∈ pImpl k A := by
    intro f hf
    rw [hI k F] at hf ⊢
    intro P
    have hf' := hf P
    rw [Finsupp.sub_apply, valuationIdentityIdentity_4 hZImpl hz] at hf'
    have hzi : P.oneLeFinrank (-(P.valuationIdentity z)) z⁻¹ :=
      (P.valuationIdentityIff (inv_ne_zero hz)).mpr (le_of_eq (P.orderIdentity hM hz).symm)
    have h := P.algebraMapInProof_3 hM hzi hf'
    rw [show -P.valuationIdentity z + -(A P - P.valuationIdentity z) = -(A P) by ring] at h
    exact h
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (LinearMap.mulLeft k z⁻¹).restrict hmapImpl) ?_
  intro f g hfg
  apply Subtype.ext
  have h := congrArg Subtype.val hfg
  simp only [LinearMap.coe_restrict_apply, LinearMap.mulLeft_apply] at h
  exact mul_left_cancel₀ (inv_ne_zero hz) h

theorem algebraMapIsAlgebraicAlgebraMap_3 : FinrankConditionPlaceCondition := by
  intro hPL hdInProof hDD hF hS hI hZImpl hM _ _ _ _ k F _ _ _ _
  obtain ⟨x, hxt, -⟩ := IrreducibleSubmoduleCondition.heightOneSpectrumEqAsIdeal (k := k) (F := F)
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    rintro c rfl
    exact hxt (isAlgebraic_algebraMap c)
  have hx0 : x ≠ 0 := by simpa using hnc 0
  obtain ⟨c, hc⟩ := hPL k F x hnc
  obtain ⟨hfd, hpd⟩ := hdInProof k F x hnc
  set n := Module.finrank (IntermediateField.adjoin k {x}) F with hn
  have hnpos : 0 < n := Module.finrank_pos
  have hNatDegreeEqNatDegreeMulLe : (mapRangeMax k x).asIdealEqP = n := by rw [mulIdentity_652 hZImpl hx0, hpd]
  refine ⟨c + 1, fun E => ?_⟩
  set B := mapRangeMax k x
  set A := E ⊔ 0
  have hEAImpl : E ≤ A := le_sup_left
  have hA0Impl : 0 ≤ A := le_sup_right
  set r : ℕ := (c + A.asIdealEqP + 1).toNat
  have hr : c + A.asIdealEqP + 1 ≤ (r : ℤ) * n := by
    have h1 : c + A.asIdealEqP + 1 ≤ (r : ℤ) := Int.self_le_toNat _
    have h2 : (r : ℤ) ≤ (r : ℤ) * n := by
      have : (1 : ℤ) ≤ n := by exact_mod_cast hnpos
      nlinarith [Int.natCast_nonneg r]
    linarith
  have bInProof_3 : ((r : ℤ) • B).asIdealEqP = (r : ℤ) * n := by rw [EqnLocallyOpensToBaseData.minpolyLeNatDegree, hNatDegreeEqNatDegreeMulLe]
  have hsub : (r : ℤ) • B - A ≤ (r : ℤ) • B := sub_le_self _ hA0Impl
  have h2 := hS k F _ _ hsub
  rw [sub_sub_cancel] at h2
  have hpos : 0 < Module.finrank k (pImpl k ((r : ℤ) • B - A)) := by
    have := hc r
    have : (0 : ℤ) < Module.finrank k (pImpl k ((r : ℤ) • B - A)) := by linarith
    exact_mod_cast this
  obtain ⟨z, hIntermediateFieldMembership, hz0Impl⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := pImpl k ((r : ℤ) • B - A))
    (by intro h; rw [h, finrank_bot] at hpos; exact lt_irrefl 0 hpos)
  have hle : A - evalLePow k z ≤ (r : ℤ) • B := by
    intro P
    rw [hI k F] at hIntermediateFieldMembership
    have h := (P.valuationIdentityIff hz0Impl).mp (hIntermediateFieldMembership P)
    rw [Finsupp.sub_apply, valuationIdentityIdentity_4 hZImpl hz0Impl]
    rw [Finsupp.sub_apply] at h
    linarith
  have h3 := hS k F _ _ hle
  have h1 := hS k F _ _ hEAImpl
  have h4 := finrankBound_109 hM hZImpl hF hI A hz0Impl
  rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, EqnLocallyOpensToBaseData.aevalLeTotalDegree, hDD k F z hz0Impl, bInProof_3] at h3
  rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree] at h1
  have := hc r
  have h4Impl : (Module.finrank k (pImpl k (A - evalLePow k z)) : ℤ) ≤ Module.finrank k (pImpl k A) := by
    exact_mod_cast h4
  linarith

end Arithmetic.FunctionFieldCurves
