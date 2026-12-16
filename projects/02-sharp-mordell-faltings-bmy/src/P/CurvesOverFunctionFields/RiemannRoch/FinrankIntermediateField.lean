import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

namespace SmulNonnegSelfLeToNatTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem intermediateFieldIdentity_10 {x : F} :
    IntermediateField.adjoin k {x⁻¹} = IntermediateField.adjoin k {x} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self k x)
  · rw [IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k x⁻¹)

private theorem supportGtMax_4 (hZImpl : PlaceValuationIdentityCondition_6) [IrreducibleSubmoduleCondition k F] {x : F} (hx : x ≠ 0) :
    (Function.support fun P : PlaceImpl k F => max 0 (-P.valuationIdentity x)).Finite :=
  (hZImpl k F x hx).subset fun P hP => by
    simp only [Function.mem_support] at hP
    simp only [Set.mem_ofPred_eq]
    omega

private theorem toFinsetIdentity_4 (hZImpl : PlaceValuationIdentityCondition_6) [IrreducibleSubmoduleCondition k F] {x : F} (hx : x ≠ 0) :
    (evalLePow k x).sumMax = ∑ P ∈ (hZImpl k F x hx).toFinset, max 0 (-P.valuationIdentity x) := by
  unfold EqnLocallyOpensToBaseData.sumMax
  rw [Finsupp.sum_of_support_subset _ (s := (hZImpl k F x hx).toFinset)]
  · exact Finset.sum_congr rfl fun P _ => by rw [valuationIdentityIdentity_4 hZImpl hx]
  · intro P hP
    rw [Finsupp.mem_support_iff, valuationIdentityIdentity_4 hZImpl hx] at hP
    simpa using hP
  · intro _ _
    simp

private theorem toFinsetIdentity_6 (hZImpl : PlaceValuationIdentityCondition_6) [IrreducibleSubmoduleCondition k F] {x : F} (hx : x ≠ 0) :
    (mapRangeMax k x).asIdealEqP = ∑ P ∈ (hZImpl k F x hx).toFinset, max 0 (-P.valuationIdentity x) := by
  have hsupp := supportGtMax_4 (k := k) hZImpl hx
  unfold EqnLocallyOpensToBaseData.asIdealEqP
  rw [Finsupp.sum_of_support_subset _ (s := (hZImpl k F x hx).toFinset)]
  · unfold mapRangeMax
    exact Finset.sum_congr rfl fun P _ => by rw [EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ hsupp]
  · intro P hP
    unfold mapRangeMax at hP
    rw [Finsupp.mem_support_iff, EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ hsupp] at hP
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    omega
  · intro _ _
    rfl

private theorem valueNonneg_335 (hZImpl : PlaceValuationIdentityCondition_6) [IrreducibleSubmoduleCondition k F] {x : F} (hx : x ≠ 0) :
    0 ≤ mapRangeMax k x := by
  have hsupp := supportGtMax_4 (k := k) hZImpl hx
  intro P
  unfold mapRangeMax
  rw [EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ hsupp]
  simp

end SmulNonnegSelfLeToNatTheory

open SmulNonnegSelfLeToNatTheory in
theorem finrankIntermediateField_3 : FinrankConditionCondition_2 := by
  intro hPL disjointSupport _ hBallMembership hNCImpl hZImpl hM k F _ _ _ _ x hx
  obtain ⟨-, hfin⟩ := hNCImpl k F x hx
  refine ⟨hfin, ?_⟩
  have hx0 : x ≠ 0 := by simpa using hx 0
  set n : ℤ := (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)
  set d : ℤ := ∑ P ∈ (hZImpl k F x hx0).toFinset, max 0 (-P.valuationIdentity x) with hd
  rw [toFinsetIdentity_4 hZImpl hx0, ← hd]
  apply le_antisymm
  · have hinv : ∀ c : k, x⁻¹ ≠ algebraMap k F c := by
      intro c hc
      apply hx c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
    have h := disjointSupport k F x⁻¹ (hZImpl k F x hx0).toFinset hinv
    rw [intermediateFieldIdentity_10] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun P _ => ?_)) h
    rw [P.orderIdentity hM hx0]
  · obtain ⟨c, hc⟩ := hPL k F x hx
    set l : ℤ := (Module.finrank k (pImpl k (0 : EqnLocallyOpensToBaseData k F)) : ℤ)
    have hbound : ∀ r : ℕ, (r : ℤ) * n - c ≤ l + r * d := by
      intro r
      have hle : (0 : EqnLocallyOpensToBaseData k F) ≤ (r : ℤ) • mapRangeMax k x :=
        smul_nonneg (by positivity) (valueNonneg_335 hZImpl hx0)
      have h := hBallMembership k F 0 _ hle
      rw [sub_zero, EqnLocallyOpensToBaseData.minpolyLeNatDegree, toFinsetIdentity_6 hZImpl hx0, ← hd] at h
      exact le_trans (hc r) h
    by_contra hlt
    rw [not_le] at hlt
    have h := hbound (c + l).toNat.succ
    push_cast at h
    nlinarith [Int.self_le_toNat (c + l)]

end Arithmetic.FunctionFieldCurves
