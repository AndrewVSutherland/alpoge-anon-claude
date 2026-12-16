import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity
import P.CurvesOverFunctionFields.AdelicNormedSpaces.FinrankBound2

namespace Arithmetic.FunctionFieldCurves.Pair

open Module IntermediateField

theorem finiteOfFinrankPosSubmodule : BirationalLiftConditionCondition_2 := by
  intro hL k F _ _ _ _ E U hU hdegImpl h2
  by_contra hNeInProof
  have : Module.Finite k U := Module.finite_of_finrank_pos (by omega)
  obtain ⟨u₀, hSubmoduleExistsMemNeZeroOfNeBot, minimalPeriodInProof⟩ : ∃ u ∈ U, u ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot fun h => by
    rw [h, finrank_bot] at h2
    omega
  obtain ⟨u₁, hSubmoduleSpan_6, hu₁⟩ : ∃ u₁ ∈ U, u₁ ∉ Submodule.span k {u₀} := by
    by_contra h
    push Not at h
    have hle := Submodule.finrank_mono (show U ≤ Submodule.span k {u₀} from h)
    rw [finrank_span_singleton minimalPeriodInProof] at hle
    omega
  have hQuotIdentity : ∀ u ∈ U, u / u₀ ∈ adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} :=
    fun u hu => subset_adjoin _ _ ⟨u, hu, u₀, hSubmoduleExistsMemNeZeroOfNeBot, rfl⟩
  have hbot : adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} ≠ ⊥ := by
    intro hb
    have h1 := hQuotIdentity u₁ hSubmoduleSpan_6
    rw [hb, mem_bot] at h1
    obtain ⟨c, hc⟩ := h1
    apply hu₁
    have hu : u₁ = c • u₀ := by rw [Algebra.smul_def, hc, div_mul_cancel₀ _ minimalPeriodInProof]
    rw [hu]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u₀)
  set F₀ := adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} with hF₀
  obtain ⟨hInjBound, hfin⟩ := hL.ratFunc_19 k F F₀ hbot
  have he : 2 ≤ finrank F₀ F := by
    have h1 : 0 < finrank F₀ F := Module.finrank_pos
    have h1Impl : finrank F₀ F ≠ 1 := fun h => hNeInProof (finrank_eq_one_iff_eq_top.mp h)
    omega
  set D : EqnLocallyOpensToBaseData k F := E + evalLePow k u₀ with hD
  have hQMembership_2 : ∀ Q, D Q = E Q + Q.valuationIdentity u₀ := fun Q => by
    rw [hD, Finsupp.add_apply, valuationIdentityIdentity_4 hL.ratFunc_4 minimalPeriodInProof]
  have hEle : ∀ u ∈ U, u ≠ 0 → ∀ Q : PlaceImpl k F, -E Q ≤ Q.valuationIdentity u := fun u hu hu0 Q =>
    (Q.valuationIdentityIff hu0).mp ((hL.placeCondition k F E u).mp (hU hu) Q)
  have hLogIdentity_31 : ∀ Q, 0 ≤ D Q := fun Q => by
    rw [hQMembership_2]
    have := hEle u₀ hSubmoduleExistsMemNeZeroOfNeBot minimalPeriodInProof Q
    omega
  have hNatDegreeIdentity_6 : D.asIdealEqP = E.asIdealEqP := by rw [hD, EqnLocallyOpensToBaseData.mLeAdd, hL.arithmeticCondition_2 k F u₀ minimalPeriodInProof, add_zero]
  have hinj : Function.Injective (LinearMap.mulRight k u₀⁻¹ : F →ₗ[k] F) :=
    mul_left_injective₀ (inv_ne_zero minimalPeriodInProof)
  set V := U.map (LinearMap.mulRight k u₀⁻¹) with hV
  have hRankEqBy : finrank k V = finrank k U :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj U)).symm
  have hVMemL : ∀ v ∈ V, v ∈ F₀ := by
    rintro v ⟨u, hu, rfl⟩
    simpa [div_eq_mul_inv] using hQuotIdentity u hu
  have hVD : V ≤ pImpl k D := by
    rintro v ⟨u, hu, rfl⟩
    rw [hL.placeCondition k F]
    intro Q
    by_cases hu0 : u = 0
    · simp only [hu0, LinearMap.mulRight_apply, zero_mul]
      exact Or.inl rfl
    refine Or.inr ?_
    change -(D Q) ≤ Q.valuationIdentity (u * u₀⁻¹)
    rw [hL.unfoldVAdd k F Q _ _ hu0 (inv_ne_zero minimalPeriodInProof), Q.orderIdentity hL.unfoldVAdd minimalPeriodInProof, hQMembership_2]
    have := hEle u hu hu0 Q
    omega
  obtain ⟨E₀, hMulRight_8, hMulRight_10, hMulRight_9⟩ := MulEdivSelfLeLtEdivAddOneMulSelfTheory.asIdealIdentity F₀ hL D hLogIdentity_31
  have hzInProof := MulEdivSelfLeLtEdivAddOneMulSelfTheory.finrankBound_66 F₀ hL D E₀ hMulRight_10 V hVMemL hVD
  have hdim := hL.finrankCondition k F₀ E₀ hMulRight_8
  have hPowEqOneLeTwoPow : (2 : ℤ) * E₀.asIdealEqP ≤ finrank F₀ F * E₀.asIdealEqP :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast he) hMulRight_8
  rw [hRankEqBy] at hzInProof
  have hFinrankIdentity_14 : (finrank k U : ℤ) ≤ finrank k (pImpl k E₀) := by exact_mod_cast hzInProof
  omega

end Arithmetic.FunctionFieldCurves.Pair
