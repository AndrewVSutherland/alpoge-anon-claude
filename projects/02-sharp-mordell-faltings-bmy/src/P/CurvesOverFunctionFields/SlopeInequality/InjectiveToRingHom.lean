import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem injectiveToRingHom : ArithmeticValuationCondition_16 := by
  intro hc hD k F _ _ _ _ X hg Q
  have hM := hc.unfoldVAdd
  have hA := hc.addValuationWithTop
  have hC := hc.ratFunc
  have hV := hc.ratFunc_2
  have injectiveEval : Function.Injective Q.j := Q.j.toRingHom.injective
  have valueNeZero_11 : ∀ f : F, f ≠ 0 → Q.j f ≠ 0 := fun f hf h => hf (injectiveEval (h.trans (map_zero Q.j).symm))
  have subringLeCard : ∀ P' P, Q.HermiteCondition P' P → Q.Y.K P' = X.K P ∧ ¬Q.AlgebraMapCondition_6 P' ∧
      ∀ f, P.oneLeFinrank 0 f → P'.val (Q.j f) = algebraMap k Q.Φ (P.val f) := by
    intro P' P hab
    have hab' : ∀ f, P'.valuationIdentity (Q.j f) = P.valuationIdentity f := hab
    have hz := P.evalIdentity_6 hc.ratFunc_3
    have hz0Impl := P.aevalIffNeZero hc.ratFunc_3
    have hz' : P'.valuationIdentity (Q.j P.aevalIff_4) = 1 := (hab' _).trans hz
    refine ⟨?_, ?_, ?_⟩
    · rw [hc.ratFunc_9 _ _ Q.Y P' _ hz', Q.frame.2, hab', hc.ratFunc_9 k F X P _ hz]
    · intro hm
      have hm' : ∀ f, P'.oneLeFinrank 0 (Q.j f) := hm
      have h1 := hm' P.aevalIff_4⁻¹
      have h2 : P'.valuationIdentity (Q.j P.aevalIff_4⁻¹) = -1 := by rw [hab', P.orderIdentity hM hz0Impl, hz]
      rcases h1 with h1 | h1
      · exact valueNeZero_11 _ (inv_ne_zero hz0Impl) h1
      · omega
    · intro f hf
      apply P'.aevalEqC hM hA hC hV
      have h1 := P.algebraMapInProof_8 hV hf
      have he : Q.j f - algebraMap Q.Φ Q.G (algebraMap k Q.Φ (P.val f)) =
          Q.j (f - algebraMap k F (P.val f)) := by
        rw [map_sub, AlgHom.commutes, IsScalarTower.algebraMap_apply k Q.Φ Q.G]
      rw [he]
      rcases h1 with h1 | h1
      · left; rw [h1, map_zero]
      · right; rw [hab']; exact h1
  have hValuationIdentityIdentity_45 : ∀ P', Q.AlgebraMapCondition_6 P' → ∀ f, P'.valuationIdentity (Q.j f) = 0 := by
    intro P' hm f
    have hm' : ∀ f, P'.oneLeFinrank 0 (Q.j f) := hm
    by_cases hf : f = 0
    · rw [hf, map_zero, P'.valuationEqWithZero]
    · have h1 := (P'.valuationIdentityIff (valueNeZero_11 f hf)).1 (hm' f)
      have h2 := (P'.valuationIdentityIff (valueNeZero_11 _ (inv_ne_zero hf))).1 (hm' f⁻¹)
      rw [map_inv₀, P'.orderIdentity hM (valueNeZero_11 f hf)] at h2
      omega
  have hByIdentity_737 : ∀ P', Q.AlgebraMapCondition_6 P' → 0 ≤ Q.Y.K P' := by
    intro P' hm
    have hm' : ∀ f, P'.oneLeFinrank 0 (Q.j f) := hm
    have hz := P'.evalIdentity_6 hc.ratFunc_3
    have hDz := Frame.valueNeZero_19 hC hc.frameCondition hc.derivationCondition Q.Y P' hz
    have hx : P'.oneLeFinrank 0 Q.Y.x := by rw [Q.frame.1]; exact hm' X.x
    have h1 := ((hD Q.Φ Q.G Q.Y P' _ hz).2 Q.Y.x hx).1 1
    have h2 : ((Q.Y.D P'.aevalIff_4)⁻¹ • Q.Y.D)^[1] Q.Y.x = (Q.Y.D P'.aevalIff_4)⁻¹ := by
      rw [Function.iterate_one, Derivation.smul_apply, Q.Y.hD, smul_eq_mul, mul_one]
    rw [h2, P'.valuationIdentityIff (inv_ne_zero hDz), P'.orderIdentity hM hDz] at h1
    rw [hc.ratFunc_9 _ _ Q.Y P' _ hz]
    omega
  obtain ⟨up, hupImpl⟩ : ∃ up : PlaceImpl k F → PlaceImpl Q.Φ Q.G, ∀ P, Q.HermiteCondition (up P) P :=
    ⟨fun P => Classical.choose (Q.above P).exists, fun P => Classical.choose_spec (Q.above P).exists⟩
  have liftIdentity_7 : ∀ P P', Q.HermiteCondition P' P → P' = up P := fun P P' h => (Q.above P).unique h (hupImpl P)
  have placeValuationSubringEq : ∀ P' P₁ P₂, Q.HermiteCondition P' P₁ → Q.HermiteCondition P' P₂ → P₁ = P₂ := by
    intro P' P₁ P₂ h₁ h₂
    have h₁' : ∀ f, P'.valuationIdentity (Q.j f) = P₁.valuationIdentity f := h₁
    have h₂' : ∀ f, P'.valuationIdentity (Q.j f) = P₂.valuationIdentity f := h₂
    apply PlaceImpl.pEqQ
    ext f
    rw [hc.placeCondition_2 k F P₁ f, hc.placeCondition_2 k F P₂ f]
    unfold PlaceImpl.oneLeFinrank
    rw [← h₁' f, ← h₂' f]
  have hHab : ∀ P', Q.AlgebraMapCondition_6 P' → Q.Y.K P' = 0 := by
    have hdegImpl : Q.Y.K.asIdealEqP = X.K.asIdealEqP := by
      rw [hc.ratFunc_7 _ _ Q.Y, hc.ratFunc_7 k F X, Q.genusIdentity]
    have hsplit := Finset.sum_filter_add_sum_filter_not Q.Y.K.support (fun P' => ∃ P, Q.HermiteCondition P' P)
      (fun P' => Q.Y.K P')
    have himgImpl : Q.Y.K.support.filter (fun P' => ∃ P, Q.HermiteCondition P' P) = X.K.support.image up := by
      ext P'
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_image]
      constructor
      · rintro ⟨h0, P, hP⟩
        refine ⟨P, ?_, (liftIdentity_7 P P' hP).symm⟩
        rwa [← (subringLeCard P' P hP).1]
      · rintro ⟨P, hP, rfl⟩
        exact ⟨by rwa [(subringLeCard _ P (hupImpl P)).1], P, hupImpl P⟩
    have cardInProof_132 : X.K.asIdealEqP = ∑ P ∈ X.K.support, X.K P := rfl
    have hDistBound_10 : Q.Y.K.asIdealEqP = ∑ P' ∈ Q.Y.K.support, Q.Y.K P' := rfl
    have hsum : ∑ P' ∈ X.K.support.image up, Q.Y.K P' = X.K.asIdealEqP := by
      rw [Finset.sum_image (fun P₁ _ P₂ _ h => placeValuationSubringEq _ P₁ P₂ (hupImpl P₁) (by rw [h]; exact hupImpl P₂)), cardInProof_132]
      exact Finset.sum_congr rfl fun P _ => (subringLeCard _ P (hupImpl P)).1
    have hrestImpl : ∑ P' ∈ Q.Y.K.support.filter (fun P' => ¬∃ P, Q.HermiteCondition P' P), Q.Y.K P' = 0 := by
      rw [himgImpl, hsum] at hsplit
      linarith
    have hnn : ∀ x ∈ Q.Y.K.support.filter (fun P' => ¬∃ P, Q.HermiteCondition P' P), 0 ≤ Q.Y.K x := by
      intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      rcases Q.maximalIdealEqLog x with ⟨P, hP⟩ | h
      · exact absurd ⟨P, hP⟩ hx'
      · exact hByIdentity_737 x h
    intro P' hm
    by_contra hNeInProof
    have hnot : ¬∃ P, Q.HermiteCondition P' P := fun ⟨P, hP⟩ => (subringLeCard P' P hP).2.1 hm
    have hmem : P' ∈ Q.Y.K.support.filter (fun P' => ¬∃ P, Q.HermiteCondition P' P) :=
      Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hNeInProof, hnot⟩
    exact hNeInProof ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hrestImpl P' hmem)
  refine ⟨subringLeCard, fun P' hm => ⟨hHab P' hm, ?_, hValuationIdentityIdentity_45 P' hm, ?_⟩⟩
  · have hm' : ∀ f, P'.oneLeFinrank 0 (Q.j f) := hm
    have hz := P'.evalIdentity_6 hc.ratFunc_3
    have hDz := Frame.valueNeZero_19 hC hc.frameCondition hc.derivationCondition Q.Y P' hz
    have hx : P'.oneLeFinrank 0 Q.Y.x := by rw [Q.frame.1]; exact hm' X.x
    obtain ⟨w, hw⟩ : ∃ w, w = Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x) := ⟨_, rfl⟩
    rw [← hw]
    have hw1 : P'.oneLeFinrank 1 w := hw ▸ P'.algebraMapInProof_8 hV hx
    have hDw : Q.Y.D w = 1 := by rw [hw, map_sub, Q.Y.hD, Derivation.map_algebraMap, sub_zero]
    have hw0 : w ≠ 0 := fun h => by rw [h, map_zero] at hDw; exact zero_ne_one hDw
    have hwo : 1 ≤ P'.valuationIdentity w := (P'.valuationIdentityIff hw0).1 hw1
    have hHouseEqBy : (((Q.Y.D P'.aevalIff_4)⁻¹ • Q.Y.D).restrictScalars ℤ) P'.aevalIff_4 = 1 := by
      show (Q.Y.D P'.aevalIff_4)⁻¹ • Q.Y.D P'.aevalIff_4 = 1
      rw [smul_eq_mul, inv_mul_cancel₀ hDz]
    have haw : (((Q.Y.D P'.aevalIff_4)⁻¹ • Q.Y.D).restrictScalars ℤ) w = (Q.Y.D P'.aevalIff_4)⁻¹ := by
      show (Q.Y.D P'.aevalIff_4)⁻¹ • Q.Y.D w = _
      rw [hDw, smul_eq_mul, mul_one]
    have h3 := (((hD Q.Φ Q.G Q.Y P' _ hz).1 0 _ (derivationRestrictScalars _)).2.2 (by rw [hHouseEqBy]; exact one_ne_zero)
      (by rw [hHouseEqBy, P'.valuationIdentityIffExp hM]) w (by omega)).2
    rw [haw, P'.orderIdentity hM hDz, ← hc.ratFunc_9 _ _ Q.Y P' _ hz, hHab P' hm] at h3
    omega
  · have hm' : ∀ f, P'.oneLeFinrank 0 (Q.j f) := hm
    refine ⟨{ toFun := fun f => P'.val (Q.j f)
              map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_ },
      fun f => rfl⟩
    · show P'.val (Q.j 1) = 1
      rw [map_one, ← map_one (algebraMap Q.Φ Q.G), P'.algebraMapEqC hM hA hC hV]
    · intro a b
      show P'.val (Q.j (a * b)) = P'.val (Q.j a) * P'.val (Q.j b)
      rw [map_mul, P'.algebraMapInProof_2 hM hA hC hV (hm' a) (hm' b)]
    · show P'.val (Q.j 0) = 0
      rw [map_zero, ← map_zero (algebraMap Q.Φ Q.G), P'.algebraMapEqC hM hA hC hV]
    · intro a b
      show P'.val (Q.j (a + b)) = P'.val (Q.j a) + P'.val (Q.j b)
      rw [map_add, P'.addNePadicValRat hM hA hC hV (hm' a) (hm' b)]
    · intro c
      show P'.val (Q.j (algebraMap k F c)) = algebraMap k Q.Φ c
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k Q.Φ Q.G, P'.algebraMapEqC hM hA hC hV]

end Arithmetic.FunctionFieldCurves.SlopeInequality
