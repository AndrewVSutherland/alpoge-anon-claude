import P.CurvesOverFunctionFields.CurveUltraproducts.Frames

noncomputable section

namespace Arithmetic.Parshin.UnivFilterCondition

open Module FunctionFieldCurves Filter

namespace EqOfLeOfFinrankEqFinrankSpanEqCardTheory

theorem neTopEqTopIffNe {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
    [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [IrreducibleSubmoduleCondition k₀ F₀]
    [∀ i, IrreducibleSubmoduleCondition k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i}
    {sp : ∀ i, PlaceImpl k₀ F₀ → PlaceImpl k (F i)} (L : CardInjectiveSupportMonomialPrimes) (hspImpl : SubringIsHomogeneousOneData U φ Φ sp)
    {Q : ∀ i, PlaceImpl k (F i)} (hQ : LeadInlCarrier U Φ Q) (P : PlaceImpl k₀ F₀) : ∀ᶠ i in U, Q i ≠ sp i P := by
  obtain ⟨f, hf⟩ : ∃ f, f ∉ P.R := by
    by_contra h
    exact P.ne_top (eq_top_iff.mpr fun a _ => not_not.mp fun ha => h ⟨a, ha⟩)
  have hf' : ¬ P.oneLeFinrank 0 f := fun h => hf ((L.placeCondition_2 k₀ F₀ P f).mpr h)
  filter_upwards [hQ f, hspImpl.ge P 0 f] with i h1 h2 h3
  rw [h3, L.placeCondition_2 k (F i)] at h1
  exact hf' (h2.mp h1)

end EqOfLeOfFinrankEqFinrankSpanEqCardTheory

open EqOfLeOfFinrankEqFinrankSpanEqCardTheory in
theorem placeInProof_6 : GroundValConditionCondition := by
  intro L overIndep_2 trivSqZeroExt_11 germInProof_18 I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ subfieldInProof_129 X₀ X sp hx hspImpl w
  obtain ⟨hK, hFinrankSpanEqCard_2, hg⟩ := trivSqZeroExt_11 I U k₀ F₀ k F φ Φ subfieldInProof_129 X₀ X sp hx hspImpl
  have hNeInProof : ∀ i, Nonempty (PlaceImpl k (F i)) := fun i =>
    have := L.ratFunc_8 k (F i); inferInstance
  have hA : ∀ q ∈ X₀.R w 0, ∀ᶠ i in U, Φ i q ∈ (X i).R w 0 := by
    intro q hq
    have hq' : ∀ P : PlaceImpl k₀ F₀, P.oneLeFinrank (-((w : ℤ) • X₀.K + 0) P) q :=
      (L.placeCondition k₀ F₀ _ q).mp hq
    have key : ∀ Q : ∀ i, PlaceImpl k (F i),
        ∀ᶠ i in U, (Q i).oneLeFinrank (-((w : ℤ) • (X i).K + 0) (Q i)) (Φ i q) := by
      intro Q
      rcases hspImpl.all Q with hQ | ⟨P, hP⟩
      ·
        have hS : ∀ᶠ i in U, ∀ P ∈ X₀.K.support, Q i ≠ sp i P :=
          (Filter.eventually_all_finset _).mpr fun P _ => neTopEqTopIffNe L hspImpl hQ P
        filter_upwards [hS, hFinrankSpanEqCard_2, hQ q] with i h1 h2 h3
        have h0 : (X i).K (Q i) = 0 := by
          by_contra h
          obtain ⟨P, hP, hPQ⟩ := h2 (Q i) h
          exact h1 P (Finsupp.mem_support_iff.mpr hP) hPQ
        simp only [add_zero, Finsupp.smul_apply, h0, smul_zero, neg_zero]
        exact (L.placeCondition_2 k (F i) (Q i) _).mp h3
      · filter_upwards [hP, hK P, hspImpl.ge P (-((w : ℤ) • X₀.K + 0) P) q] with i h1 h2 h3
        rw [h1]
        simp only [add_zero, Finsupp.smul_apply] at h3 hq' ⊢
        rw [h2]
        exact h3.mpr (hq' P)
    filter_upwards [filterUpwardsEpsilon U (fun i (Q : PlaceImpl k (F i)) =>
    Q.oneLeFinrank (-((w : ℤ) • (X i).K + 0) Q) (Φ i q)) key] with i hi
    exact (L.placeCondition k (F i) _ _).mpr hi
  refine ⟨hA, fun hg2 hw r f hf => ?_⟩
  obtain ⟨hli, hspanImpl⟩ := hf
  have hdim : ∀ (K' : Type) [Field K'] [Algebra k K'] [IrreducibleSubmoduleCondition k K'] (Y : Frame k K'),
      genusImpl k K' = genusImpl k₀ F₀ → finrank k (Y.R w 0) = finrank k₀ (X₀.R w 0) := by
    intro K' _ _ _ Y hMulMemDep
    obtain ⟨-, h1, h2⟩ := germInProof_18 k K' Y w (hMulMemDep ▸ hg2)
    obtain ⟨-, hFinrankSpanEqCard, memLpInProof_10⟩ := germInProof_18 k₀ F₀ X₀ w hg2
    rcases Nat.lt_or_ge w 2 with h | h
    · have : w = 1 := by omega
      rw [h1 this, hFinrankSpanEqCard this, hMulMemDep]
    · rw [h2 h, memLpInProof_10 h, hMulMemDep]
  have hr : finrank k₀ (X₀.R w 0) = r := by
    rw [← hspanImpl, finrank_span_eq_card hli, Fintype.card_fin]
  filter_upwards [overIndep_2 I U k₀ F₀ k F φ Φ subfieldInProof_129 r f hli, hg, (Filter.eventually_all.mpr fun j =>
    hA (f j) (hspanImpl ▸ Submodule.subset_span ⟨j, rfl⟩))] with i h1 h2 h3
  refine ⟨h1, ?_⟩
  have := (germInProof_18 k (F i) (X i) w (h2 ▸ hg2)).1
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr h3)
  · rw [finrank_span_eq_card h1, Fintype.card_fin, hdim (F i) (X i) h2, hr]

end Arithmetic.Parshin.UnivFilterCondition
