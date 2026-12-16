import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem idealMvPolynomial_20 : SpanCondition_3 := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := T.evalEqPow.aevalEqAlgebraMap
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have R := M.ring hC β
  have x1 : M.par β ∈ M.ring hC β := (hM.par β).1
  have y1Impl : M.par (S.topInProof β) ∈ M.ring hC β := by
    have := (hM.par (S.topInProof β)).1
    rwa [M.topIdentity_4] at this
  have ev : ∀ a ∈ M.idealMvPowerSeries β, ∀ a' ∈ M.idealMvPowerSeries β, M.ev β (a + a') = M.ev β a + M.ev β a' ∧
      M.ev β (a * a') = M.ev β a * M.ev β a' := fun a h a' h' => by
    simp only [ValuationRedRedData.ev]
    rw [hM.polynomialIdentityIdentity_2 _ _ _ h.2.1 h'.2.1, hM.polynomialIdentityIdentity _ _ _ h.2.1 h'.2.1]
    exact ⟨PlaceImpl.addNePadicValRat _ hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (hm.value β a h).1 (hm.value β a' h').1,
      PlaceImpl.algebraMapInProof_2 _ hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (hm.value β a h).1 (hm.value β a' h').1⟩
  have e0 : ∀ γ, M.ev γ (M.par γ) = 0 := fun γ =>
    (PlaceImpl.iffAlgebraMap _ hC (hm.value γ _ (hM.par γ).1).1).mpr (.inr (hM.par γ).2.1.ge)
  refine ⟨fun a => ?_, ⟨0, (M.ring hC β).zero_mem, 0, (M.ring hC β).zero_mem, by simp⟩, ?_, ?_, ?_, fun c hc a ha => ?_,
    ev, fun hn a h a' h' => ?_⟩
  · simp only [ParTopCondition, M.topIdentity_4, S.hTopIdentity]
    constructor <;> rintro ⟨u, hu, v, hvImpl, rfl⟩ <;> exact ⟨v, hvImpl, u, hu, add_comm _ _⟩
  · rintro _ _ ⟨u, hu, v, hvImpl, rfl⟩ ⟨u', hu', v', hv', rfl⟩
    exact ⟨u + u', (M.ring hC β).add_mem hu hu', v + v', (M.ring hC β).add_mem hvImpl hv', by ring⟩
  · rintro a ha _ ⟨u, hu, v, hvImpl, rfl⟩
    exact ⟨a * u, (M.ring hC β).mul_mem ha hu, a * v, (M.ring hC β).mul_mem ha hvImpl, by ring⟩
  · rintro _ ⟨u, hu, v, hvImpl, rfl⟩
    have a1 := (M.ring hC β).mul_mem x1 hu
    have a2 := (M.ring hC β).mul_mem y1Impl hvImpl
    refine ⟨(M.ring hC β).add_mem a1 a2, ?_⟩
    have : M.ev β (M.par (S.topInProof β)) = 0 := (hm.redEqTop_3 (fun c hc => b.algebraMapEqOne hc) y1Impl).trans (e0 _)
    rw [(ev _ a1 _ a2).1, (ev _ x1 _ hu).2, (ev _ y1Impl _ hvImpl).2, e0, this]
    simp
  · rw [Algebra.smul_def]
    exact (M.ring hC β).mul_mem (M.algebraMapMembership_3 hC hM.toValuationAlgebraMapInjRedData β hc) ha
  · obtain ⟨c, -, c1, c2⟩ := (hM.par β).2.2 hn
    have a1 := (M.ring hC β).mul_mem x1 h
    have a2 := (M.ring hC β).mul_mem y1Impl h'
    have : M.v β.1 (M.par (S.topInProof β)) < 1 := by
      have := congrArg (M.v β.1) c2
      rw [map_mul, (T.loc.coord L Ω F t hB X b S M hM β).2.2.1, one_mul, hM.ext] at this
      rwa [this]
    rw [hM.polynomialIdentityIdentity_2 _ _ _ a1.2.1 a2.2.1, hM.polynomialIdentityIdentity _ _ _ x1.2.1 h.2.1, hM.polynomialIdentityIdentity _ _ _ y1Impl.2.1 h'.2.1,
      (hM.polynomialIdentityEqZero _ _ this.le).mpr this, zero_mul, add_zero]

end Arithmetic.Parshin.Loc
