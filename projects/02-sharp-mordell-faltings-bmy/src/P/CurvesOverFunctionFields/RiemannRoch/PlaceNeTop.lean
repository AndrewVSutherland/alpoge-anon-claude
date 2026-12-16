import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

private theorem rEqS {K : Type} [Field K] {R S : ValuationSubring K}
    (hR : IsDiscreteValuationRing R) (hS : S ≠ ⊤) (h : R ≤ S) : R = S := by
  have hbot : ∀ (I : Ideal R) [I.IsPrime], I = ⊥ → R.ofPrime I = ⊤ := by
    rintro I _ rfl
    exact ValuationSubring.ofPrime_bot R
  have hmax : ∀ (I : Ideal R) [I.IsPrime], I = IsLocalRing.maximalIdeal R → R.ofPrime I = R := by
    rintro I _ rfl
    exact ValuationSubring.ofPrime_top R
  have hNeInProof : R.idealOfLE S h ≠ ⊥ := by
    intro h0
    apply hS
    rw [← ValuationSubring.ofPrime_idealOfLE R S h]
    exact hbot _ h0
  have hm : (R.idealOfLE S h).IsMaximal := IsPrime.to_maximal_ideal hNeInProof
  rw [← ValuationSubring.ofPrime_idealOfLE R S h]
  exact (hmax _ (IsLocalRing.eq_maximalIdeal hm)).symm

theorem placeNeTop : LiftDimConditionCondition := by
  intro hD hM hR k F _ _ _ _ P Q hPQ
  have hle : ¬ Q.R ≤ P.R := fun h =>
    hPQ (PlaceImpl.pEqQ (rEqS (hD k F Q) P.ne_top h).symm)
  obtain ⟨b, hBMemRoots, hBNotMemRoots⟩ := SetLike.not_le_iff_exists.mp hle
  have hb0Impl : b ≠ 0 := fun h => hBNotMemRoots (h ▸ P.R.zero_mem)
  have hPb : P.valuationIdentity b < 0 := by
    have h1 : ¬ P.oneLeFinrank 0 b := fun h => hBNotMemRoots ((hR k F P b).mpr h)
    unfold PlaceImpl.oneLeFinrank at h1
    push Not at h1
    exact h1.2
  have hQb : 0 ≤ Q.valuationIdentity b := ((hR k F Q b).mp hBMemRoots).resolve_left hb0Impl
  refine ⟨b⁻¹, inv_ne_zero hb0Impl, ?_, ?_⟩
  · rw [P.orderIdentity hM hb0Impl]
    omega
  · rw [Q.orderIdentity hM hb0Impl]
    omega

end Arithmetic.FunctionFieldCurves
