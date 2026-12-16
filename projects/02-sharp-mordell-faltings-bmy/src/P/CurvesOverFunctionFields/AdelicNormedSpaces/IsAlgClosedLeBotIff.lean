import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.Submodule

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair

open Module
open scoped Classical

theorem isAlgClosedLeBotIff : TowerConstantsCondition := by
  intro hL k F _ _ _ _ U E E₀ hU hdim
  have : IsAlgClosed k := IrreducibleSubmoduleCondition.isAlgClosedInProof (k := k) (F := F)
  have hbot : ¬ U ≤ ⊥ := by
    intro h
    rw [le_bot_iff] at h
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨s', hSupport_7, hFinitePlaceIdentity_2, hSupport_6⟩ := IccSelfExistsForallNotMemOfForallTheory.ncardEqAlgebraMap hL hU E.support ⊥ hbot
  rw [Submodule.mem_bot] at hFinitePlaceIdentity_2
  have hTfin : {P : PlaceImpl k F | P.valuationIdentity s' ≠ -E P}.Finite := by
    apply ((hL.ratFunc_4 k F s' hFinitePlaceIdentity_2).union E.support.finite_toSet).subset
    intro P hP
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
      not_not] at h hP
    exact hP (by rw [h.1, h.2, neg_zero])
  have hspanImpl : ¬ U ≤ Submodule.span k {s'} := by
    intro h
    have h1 := Submodule.finrank_mono h
    rw [finrank_span_singleton hFinitePlaceIdentity_2] at h1
    omega
  obtain ⟨s₀, hHTfinToFinset, hs₀s, hHTfinToFinset_2⟩ := IccSelfExistsForallNotMemOfForallTheory.ncardEqAlgebraMap hL hU hTfin.toFinset _ hspanImpl
  have hSubmoduleDistinct_12 : s₀ ≠ 0 := fun h => hs₀s (h ▸ Submodule.zero_mem _)
  obtain ⟨f, hf⟩ : ∃ f, f = s₀ / s' := ⟨_, rfl⟩
  have hnc : ∀ c : k, f ≠ algebraMap k F c := by
    intro c hc
    apply hs₀s
    have hSmulDefIdentity_2 : s₀ = c • s' := by rw [Algebra.smul_def, ← hc, hf, div_mul_cancel₀ _ hFinitePlaceIdentity_2]
    rw [hSmulDefIdentity_2]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self s')
  obtain ⟨D, hD⟩ := hL.frameCondition k F f hnc
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Frame k F, Φ.D = D := ⟨⟨f, D, hD⟩, rfl⟩
  obtain ⟨c, -, hc⟩ := (Set.infinite_univ (α := k)).exists_notMem_finset
    ((E.support ∪ E₀.support ∪ Φ.K.support).image fun P => P.val f)
  obtain ⟨s, hs⟩ : ∃ s, s = s₀ - c • s' := ⟨_, rfl⟩
  have hAlgebraMapNeSubNeZero : f - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have hss : s = s' * (f - algebraMap k F c) := by
    rw [hs, hf, Algebra.smul_def]
    field_simp
  have hs0 : s ≠ 0 := by
    rw [hss]
    exact mul_ne_zero hFinitePlaceIdentity_2 hAlgebraMapNeSubNeZero
  have hptImpl : ∀ P : PlaceImpl k F, P.valuationIdentity s + E P = 0 ∨
      (P.valuationIdentity s + E P = 1 ∧ E P = 0 ∧ E₀ P = 0 ∧ P.valuationIdentity s' = 0) := by
    intro P
    have hAlgebraMapEqNotLt : P.oneLeFinrank (-E P) s' := (hL.placeCondition k F E s').1 (hU.1 hSupport_7) P
    have hPlaceConditionIdentity : P.oneLeFinrank (-E P) s₀ := (hL.placeCondition k F E s₀).1 (hU.1 hHTfinToFinset) P
    by_cases hT : P.valuationIdentity s' = -E P
    · have hinv : P.oneLeFinrank (E P) s'⁻¹ :=
        Or.inr (by rw [P.orderIdentity hL.unfoldVAdd hFinitePlaceIdentity_2, hT, neg_neg])
      have hfge : P.oneLeFinrank 0 f := by
        have h := P.algebraMapInProof_3 hL.unfoldVAdd hPlaceConditionIdentity hinv
        rw [hf, div_eq_mul_inv]
        simpa using h
      have hords : P.valuationIdentity s = -E P + P.valuationIdentity (f - algebraMap k F c) := by
        rw [hss, hL.unfoldVAdd k F P _ _ hFinitePlaceIdentity_2 hAlgebraMapNeSubNeZero, hT]
      by_cases hcvImpl : P.val f = c
      · right
        have hnot : P ∉ E.support ∪ E₀.support ∪ Φ.K.support :=
          fun hm => hc (Finset.mem_image.mpr ⟨P, hm, hcvImpl⟩)
        simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
        obtain ⟨⟨hE, distInProof_12⟩, hK⟩ := hnot
        have h1 : 1 ≤ P.valuationIdentity (f - algebraMap k F c) := by
          rcases P.algebraMapInProof_8 hL.ratFunc_2 hfge with h | h
          · rw [hcvImpl] at h
            exact absurd h hAlgebraMapNeSubNeZero
          · rwa [hcvImpl] at h
        have hD1 : Φ.D (f - algebraMap k F c) = 1 := by
          rw [hΦ, map_sub, hD, Derivation.map_algebraMap, sub_zero]
        have h2 := IccSelfExistsForallNotMemOfForallTheory.valuationIdentityEqOne_6 hL Φ P hAlgebraMapNeSubNeZero hD1 h1 hK
        exact ⟨by omega, hE, distInProof_12, by omega⟩
      · left
        have hsplit : f - algebraMap k F c =
            algebraMap k F (P.val f - c) + (f - algebraMap k F (P.val f)) := by
          rw [map_sub]
          ring
        have hcneImpl : P.val f - c ≠ 0 := sub_ne_zero.mpr hcvImpl
        have h2 := (IccSelfExistsForallNotMemOfForallTheory.addNeValuationIdentity hL P (n := 0) ((map_ne_zero _).mpr hcneImpl)
          (hL.ratFunc k F P _ hcneImpl) (by simpa using P.algebraMapInProof_8 hL.ratFunc_2 hfge)).2
        rw [← hsplit] at h2
        omega
    · left
      have hP : P ∈ hTfin.toFinset := by simpa using hT
      have h0 := hHTfinToFinset_2 P hP
      have h' : P.oneLeFinrank (-E P + 1) s' := by
        rcases hAlgebraMapEqNotLt with h | h
        · exact absurd h hFinitePlaceIdentity_2
        · exact Or.inr (by omega)
      have hgt : P.oneLeFinrank (-E P + 1) (-(c • s')) := by
        apply P.unfoldMapNeg hL.unfoldVAdd
        rw [Algebra.smul_def]
        simpa using P.algebraMapInProof_3 hL.unfoldVAdd (P.algebraMapInProof_4 hL.ratFunc c) h'
      have h2 := (IccSelfExistsForallNotMemOfForallTheory.addNeValuationIdentity hL P hSubmoduleDistinct_12 h0 hgt).2
      rw [hs, sub_eq_add_neg, h2]
      omega
  have hdivImpl : ∀ P, evalLePow k s P = P.valuationIdentity s := valuationIdentityIdentity_4 hL.ratFunc_4 hs0
  refine ⟨s, ?_, s', hSupport_7, (evalLePow k s + E).support, hs0, hFinitePlaceIdentity_2, ?_, ?_⟩
  · rw [hs]
    exact U.sub_mem hHTfinToFinset (U.smul_mem c hSupport_7)
  · have hdegImpl : (evalLePow k s + E).asIdealEqP = E.asIdealEqP := by
      rw [EqnLocallyOpensToBaseData.mLeAdd, hL.arithmeticCondition_2 k F s hs0, zero_add]
    rw [← hdegImpl, EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum, Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, hdivImpl] at hP
    simp only [Pi.add_apply, hdivImpl]
    rcases hptImpl P with h | h
    · exact absurd h hP
    · exact h.1.symm
  · intro P hP
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, hdivImpl] at hP
    rcases hptImpl P with h | h
    · exact absurd h hP
    · exact ⟨h.2.2.1, by omega, h.2.2.2⟩

end Arithmetic.FunctionFieldCurves.Pair
