import P.CurvesOverFunctionFields.RepartitionDuality.ArithmeticPointsCondition
import P.CurvesOverFunctionFields.RepartitionDuality.AlgebraMapRingEquiv

noncomputable section

namespace Arithmetic.FunctionFieldCurves.PointsImpl

open Module IntermediateField

namespace SupportSmulEqSmulDefTheory

theorem algebraMapEqT_6 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsAlgClosed Ω]
    {t : F} (h : IsAlgebraic Ω t) : ∃ c, algebraMap Ω F c = t := by
  have : Algebra.IsAlgebraic Ω Ω⟮t⟯ := isAlgebraic_adjoin_simple h.isIntegral
  have ht : t ∈ (⊥ : IntermediateField Ω F) :=
    eq_bot_of_isAlgClosed_of_isAlgebraic Ω⟮t⟯ ▸ mem_adjoin_simple_self Ω t
  exact mem_bot.1 ht

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]

theorem genusBound_5 (cl : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) {q₁ q₂ : F} (h₁ : q₁ ∈ pImpl Ω X.K)
    (h₂ : q₂ ∈ pImpl Ω X.K) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    (evalLePow Ω (q₂ / q₁)).sumMax ≤ 2 * (genusImpl Ω F : ℤ) - 2 := by
  classical
  rw [cl.placeCondition] at h₁ h₂
  have hdegImpl : (X.K + evalLePow Ω q₁).asIdealEqP = 2 * (genusImpl Ω F : ℤ) - 2 := by
    rw [EqnLocallyOpensToBaseData.mLeAdd, cl.ratFunc_7 Ω F X, cl.arithmeticCondition_2 Ω F q₁ hq₁, add_zero]
  have ht : q₂ / q₁ ≠ 0 := div_ne_zero hq₂ hq₁
  have hptImpl : ∀ P : PlaceImpl Ω F, max 0 (-(evalLePow Ω (q₂ / q₁) P)) ≤ (X.K + evalLePow Ω q₁) P := fun P => by
    have a₁ := (P.valuationIdentityIff hq₁).1 (h₁ P)
    have a₂ := (P.valuationIdentityIff hq₂).1 (h₂ P)
    rw [Finsupp.add_apply, valuationIdentityIdentity_4 cl.ratFunc_4 hq₁, valuationIdentityIdentity_4 cl.ratFunc_4 ht,
      P.valuationIdentityIdentity_2 cl.unfoldVAdd hq₂ hq₁]
    omega
  rw [← hdegImpl]
  unfold EqnLocallyOpensToBaseData.sumMax EqnLocallyOpensToBaseData.asIdealEqP
  rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left _ fun _ _ => by simp,
    Finsupp.sum_of_support_subset _ Finset.subset_union_right _ fun _ _ => rfl]
  exact Finset.sum_le_sum fun P _ => hptImpl P

end SupportSmulEqSmulDefTheory

theorem formHspan : ExpConditionCondition_4 := by
  intro evalEqPow _ form g hg Ω F _ _ _ _ hG
  have := hG.aevalEqAlgebraMap
  have := hG.aevalEqAlgebraMap.isAlgClosedInProof
  have cl := evalEqPow.aevalEqAlgebraMap
  obtain ⟨-, hspanImpl, -⟩ := form g hg Ω F hG
  obtain ⟨x, hxU, hxc⟩ : ∃ x ∈ existsMvPolynomialAeval_3 Ω F, ∀ c : Ω, x ≠ algebraMap Ω F c := by
    by_contra h
    push Not at h
    obtain ⟨y, hy, -⟩ := hG.aevalEqAlgebraMap.heightOneSpectrumEqAsIdeal
    have hle : Submodule.span Ω (existsMvPolynomialAeval_3 Ω F : Set F) ≤ LinearMap.range (Algebra.linearMap Ω F) :=
      Submodule.span_le.2 fun u hu => by
        obtain ⟨c, hc⟩ := h u hu
        exact ⟨c, hc.symm⟩
    obtain ⟨c, hc⟩ := hle (hspanImpl ▸ Submodule.mem_top : y ∈ Submodule.span Ω (existsMvPolynomialAeval_3 Ω F : Set F))
    exact hy (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := cl.frameCondition Ω F x hxc
  let X : Frame Ω F := ⟨x, D, hD⟩
  have hst := SupportSmulEqSmulDefTheory.algebraMapRingEquiv cl X hxU
  have hrrImpl := cl.saturationInProof Ω F X 0
  rw [sub_zero, show (0 : EqnLocallyOpensToBaseData Ω F).asIdealEqP = 0 from Finsupp.sum_zero_index, hG.genusIdentity] at hrrImpl
  have hdim : 2 ≤ finrank Ω (pImpl Ω X.K) := by omega
  have := cl.ratFunc_5 Ω F X.K
  have hNeInProof : pImpl Ω X.K ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨v, hvImpl, hv0Impl⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeInProof
  obtain ⟨q₁, hLogEqBy_74, hDenominator_3, hByIdentity_91⟩ :=
    SupportSmulEqSmulDefTheory.wMembership_18 hspanImpl hst (W := ⊥) hvImpl (by rwa [Submodule.mem_bot])
  have hCastPosIdentity_4 : q₁ ≠ 0 := by rwa [Submodule.mem_bot] at hByIdentity_91
  obtain ⟨v', hv', hByIdentity_331⟩ : ∃ v ∈ pImpl Ω X.K, v ∉ Submodule.span Ω {q₁} := by
    by_contra h
    push Not at h
    have := (Submodule.finrank_mono h).trans (finrank_span_singleton hCastPosIdentity_4).le
    omega
  obtain ⟨q₂, hLogIdentity_109, hWMembershipHspan_2, hWMembershipHspan⟩ := SupportSmulEqSmulDefTheory.wMembership_18 hspanImpl hst hv' hByIdentity_331
  have hCastPosIdentity_6 : q₂ ≠ 0 := fun h => hWMembershipHspan (h ▸ Submodule.zero_mem _)
  have hnc : ∀ c : Ω, q₂ / q₁ ≠ algebraMap Ω F c := fun c hc => by
    rw [div_eq_iff hCastPosIdentity_4] at hc
    apply hWMembershipHspan
    rw [hc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine ⟨q₂ / q₁, div_mem hLogIdentity_109 hLogEqBy_74, fun halg => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := SupportSmulEqSmulDefTheory.algebraMapEqT_6 halg
    exact hnc c hc.symm
  · have hb := SupportSmulEqSmulDefTheory.genusBound_5 cl X hDenominator_3 hWMembershipHspan_2 hCastPosIdentity_4 hCastPosIdentity_6
    rw [(cl.sumMax Ω F _ hnc).2, hG.genusIdentity] at hb
    omega

end Arithmetic.FunctionFieldCurves.PointsImpl
