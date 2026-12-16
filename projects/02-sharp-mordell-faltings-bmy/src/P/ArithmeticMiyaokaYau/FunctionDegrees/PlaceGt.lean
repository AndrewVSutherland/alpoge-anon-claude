import P.ArithmeticMiyaokaYau.FunctionDegrees.SubmoduleIdentity
noncomputable section
namespace Arithmetic.EffectiveFormImpl.ParamUnusedSectionVarsTheory
open FunctionFieldCurves
set_option linter.unusedSectionVars false

theorem sumIdentity_616 {K : Type} [Field K] [Algebra ℂ K] {f : K} {m : ℕ} (Qs : Fin m → PlaceImpl ℂ K)
    (hinj : ∀ i j, Qs i = Qs j → i = j) (hz : ∀ P, P.oneLeFinrank 1 f ↔ ∃ i, Qs i = P) (ψ : PlaceImpl ℂ K → ℂ) :
    ∑ᶠ (y) (_ : y.oneLeFinrank 1 f), ψ y = ∑ i, ψ (Qs i) := by
  have hS : {y : PlaceImpl ℂ K | y.oneLeFinrank 1 f} = Set.range Qs := Set.ext hz
  have hi : Function.Injective Qs := by
    intro i j h
    exact hinj i j h
  calc ∑ᶠ (y) (_ : y.oneLeFinrank 1 f), ψ y = ∑ᶠ y ∈ {y : PlaceImpl ℂ K | y.oneLeFinrank 1 f}, ψ y := rfl
    _ = ∑ᶠ y ∈ Set.range Qs, ψ y := by rw [hS]
    _ = ∑ᶠ i, ψ (Qs i) := finsum_mem_range hi
    _ = ∑ i, ψ (Qs i) := finsum_eq_sum_of_fintype _

theorem iEqSum (pl : ArithmeticEffectiveFormCondition_2) {K : Type} [Field K] [Algebra ℂ K] [IrreducibleSubmoduleCondition ℂ K] {f : K} {e : ℕ}
    (hf : f ≠ 0) (he : toNatInProof ℂ f ≤ e) (ψ : PlaceImpl ℂ K → ℂ) (a : ℂ) :
    a = ∑ᶠ (y) (_ : y.oneLeFinrank 1 f), ψ y ↔ ∃ m ≤ e, ∃ Qs : Fin m → PlaceImpl ℂ K,
      (∀ i j, Qs i = Qs j → i = j) ∧ (∀ P, P.oneLeFinrank 1 f ↔ ∃ i, Qs i = P) ∧ a = ∑ i, ψ (Qs i) := by
  constructor
  · rintro rfl
    obtain ⟨hfin, hcard, -⟩ := (pl ℂ K).zeros f hf
    have hz : ∀ P, P.oneLeFinrank 1 f ↔ ∃ i, (hfin.toFinset.equivFin.symm i : PlaceImpl ℂ K) = P := by
      intro P
      constructor
      · intro hP
        exact ⟨hfin.toFinset.equivFin ⟨P, hfin.mem_toFinset.2 hP⟩, by simp⟩
      · rintro ⟨i, rfl⟩
        exact hfin.mem_toFinset.1 (hfin.toFinset.equivFin.symm i).2
    have hinj : ∀ i j, (hfin.toFinset.equivFin.symm i : PlaceImpl ℂ K) = hfin.toFinset.equivFin.symm j →
        i = j := fun i j h => hfin.toFinset.equivFin.symm.injective (Subtype.ext h)
    have hm : hfin.toFinset.card ≤ e := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard.trans he
    exact ⟨_, hm, _, hinj, hz, sumIdentity_616 _ hinj hz ψ⟩
  · rintro ⟨m, -, Qs, hinj, hz, rfl⟩
    exact (sumIdentity_616 Qs hinj hz ψ).symm

variable {Γ : EtaleCoordinates} {C : ∀ π, Γ.X π → FieldAlgTopParData} {φ : ∀ π x, (C π x).K}

theorem submoduleGtToNat (L : CardInjectiveSupportMonomialPrimes) (dl : PureEtaleCoordinatesSubmoduleData) (pl : ArithmeticEffectiveFormCondition_2) (fd : ArithmeticEffectiveFormCondition_4) (kl : ModelConditionSubmonoidEndLamParData)
    (pb : SubmonoidEndSubmoduleEtaleData) {e : Γ.P → ℕ} (hc : submonoidEnd Γ C) (mapMulMulNeZeroEq : lamInProof e) (hφ : LamToNatCondition Γ C φ) :
    submoduleInProof_43 Γ fun π x => toNatInProof ℂ (φ π x) ≤ e π := by
  refine submoduleInProof_43.congr ?_ fun π x => (pl ℂ (C π x).K).list (φ π x) (e π)
  refine pb.ex (W := fun π => Fin (e π)) hc (FormsNcardCondition.fin mapMulMulNeZeroEq) fun Γ' ρ Qs hQs => ?_
  refine submoduleGt_20 dl pb (hc.pull ρ) fun Γ'' ρ' P hP => ?_
  refine dl.encodeInProof_5 (FormsNcardCondition.fin (mapMulMulNeZeroEq.comp (ρ'.trans ρ).powDvdIdeal)).cMemAdjoin fun hGt_38 hPowEqOne_3 A => ?_
  refine dl.and (dl.encodeInProof (FormsNcardCondition.fin (mapMulMulNeZeroEq.comp ((hPowEqOne_3.trans ρ').trans ρ).powDvdIdeal)) fun hGt_40 hLeTransIdentity_14 i =>
    dl.imp (dl.pure _) (submoduleIdentity_61 fd dl kl pb ((hc.pull ρ).pull ((hLeTransIdentity_14.trans hPowEqOne_3).trans ρ'))
      (hQs.denumerableIdentity ((hLeTransIdentity_14.trans hPowEqOne_3).trans ρ') i) (hP.pull (hLeTransIdentity_14.trans hPowEqOne_3)))) ?_
  exact submoduleGt_44 L dl fd kl pb ((hc.pull ρ).pull (hPowEqOne_3.trans ρ'))
    (lamInProof.lamGt_21 (lamInProof.lamGt_14 (lamInProof.lamInProof_2 (mapMulMulNeZeroEq.comp ((hPowEqOne_3.trans ρ').trans ρ).powDvdIdeal)
      fun π => (Finset.card_le_univ _).trans_eq (Fintype.card_fin _))))
    (hP.pull hPowEqOne_3) ((hφ.pull ρ).pull (hPowEqOne_3.trans ρ'))

theorem placeGt (L : CardInjectiveSupportMonomialPrimes) (dl : PureEtaleCoordinatesSubmoduleData) (tendstoGtCoeff : GraphEtaleCoordinatesSubmoduleData) (pl : ArithmeticEffectiveFormCondition_2) (fd : ArithmeticEffectiveFormCondition_4)
    (kl : ModelConditionSubmonoidEndLamParData) (pb : SubmonoidEndSubmoduleEtaleData) {ψ : ∀ π x, PlaceImpl ℂ (C π x).K → ℂ} (hc : submonoidEnd Γ C) (hφ : LamToNatCondition Γ C φ)
    (h0 : ∀ π x, φ π x ≠ 0)
    (hψ : ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) Q, SubmoduleAckBoundCondition_2 Γ' (ρ.expMemC C) Q →
      SubmoduleAckBoundCondition Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) :
    SubmoduleAckBoundCondition Γ fun π x => ∑ᶠ (y : PlaceImpl ℂ (C π x).K) (_ : y.oneLeFinrank 1 (φ π x)), ψ π x y := by
  obtain ⟨e, mapMulMulNeZeroEq, he⟩ := hφ.1
  refine tendstoGtCoeff.graph fun Γ' ρ a ha => ?_
  refine submoduleInProof_43.congr ?_ fun π x => iEqSum pl (h0 _ _) (he _ _) _ (a π x)
  refine dl.encodeInProof_7 (mapMulMulNeZeroEq.comp ρ.powDvdIdeal) fun hGt_31 impCastHomEq m tm => ?_
  have hc2Impl := hc.pull (impCastHomEq.trans ρ)
  refine pb.ex (W := fun π => Fin (m π)) hc2Impl (FormsNcardCondition.fin tm) fun hGt_38 hPowEqOne_3 Qs hQs => ?_
  have hc3 := hc2Impl.pull hPowEqOne_3
  refine dl.and ?_ (dl.and ?_ ?_)
  · refine dl.encodeInProof (FormsNcardCondition.fin (tm.comp hPowEqOne_3.powDvdIdeal)) fun hGt_40 hLeTransIdentity_14 i => ?_
    refine dl.encodeInProof (FormsNcardCondition.fin (tm.comp (hLeTransIdentity_14.trans hPowEqOne_3).powDvdIdeal)) fun hGt_45 hPowEqMulLeMulOfNonnegRight_4 j => ?_
    exact dl.imp (submoduleIdentity_61 fd dl kl pb (hc3.pull (hPowEqMulLeMulOfNonnegRight_4.trans hLeTransIdentity_14)) (hQs.denumerableIdentity (hPowEqMulLeMulOfNonnegRight_4.trans hLeTransIdentity_14) fun π => i (hPowEqMulLeMulOfNonnegRight_4.par π))
      (hQs.denumerableIdentity (hPowEqMulLeMulOfNonnegRight_4.trans hLeTransIdentity_14) j)) (dl.pure _)
  · refine submoduleGt_20 dl pb hc3 fun hGt_40 hLeTransIdentity_14 P hP => ?_
    exact dl.iff (pb.zero (hc3.pull hLeTransIdentity_14) hP ((hφ.pull (impCastHomEq.trans ρ)).pull (hLeTransIdentity_14.trans hPowEqOne_3)))
      (dl.encodeInProof_5 (FormsNcardCondition.fin (tm.comp (hLeTransIdentity_14.trans hPowEqOne_3).powDvdIdeal)) fun hGt_45 hPowEqMulLeMulOfNonnegRight_4 i =>
        submoduleIdentity_61 fd dl kl pb (hc3.pull (hPowEqMulLeMulOfNonnegRight_4.trans hLeTransIdentity_14)) (hQs.denumerableIdentity (hPowEqMulLeMulOfNonnegRight_4.trans hLeTransIdentity_14) i) (hP.pull hPowEqMulLeMulOfNonnegRight_4))
  · exact tendstoGtCoeff.eq (ha.pull (hPowEqOne_3.trans impCastHomEq))
      (tendstoGtCoeff.sum (lamInProof.lamInProof_2 (tm.comp hPowEqOne_3.powDvdIdeal) fun π => (Finset.card_univ.trans (Fintype.card_fin _)).le)
        fun hGt_40 hLeTransIdentity_14 i _ => hψ hGt_40 (((hLeTransIdentity_14.trans hPowEqOne_3).trans impCastHomEq).trans ρ) _ (hQs.denumerableIdentity hLeTransIdentity_14 i))

end Arithmetic.EffectiveFormImpl.ParamUnusedSectionVarsTheory
