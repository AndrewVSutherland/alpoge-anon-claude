import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace FinrankSpanFinsetLeCardSsubsetIffTheory

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IrreducibleSubmoduleCondition L K]

theorem centerInvariant (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl L K) {a b : K} (ha : a ≠ 0) (hb : P.oneLeFinrank (P.valuationIdentity a + 1) b) :
    a + b ≠ 0 := by
  intro h
  have hb' : b = -a := eq_neg_of_add_eq_zero_right h
  rcases hb with hb0Impl | hb1
  · rw [hb0Impl] at hb'
    exact ha (neg_eq_zero.1 hb'.symm)
  · rw [hb', P.valuationIdentityIdentity_6 hC.unfoldVAdd] at hb1
    omega

theorem pEqZero (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl L K) {ι : Type} (v : ι → K) (hvImpl : ∀ i, v i ≠ 0)
    (hinj : Function.Injective fun i => P.valuationIdentity (v i)) : LinearIndependent L v := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  have hNeInProof : (s.filter fun j => g j ≠ 0).Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
  obtain ⟨i0, hi0Impl, hminImpl⟩ := (s.filter fun j => g j ≠ 0).exists_min_image (fun j => P.valuationIdentity (v j)) hNeInProof
  have h1 : ∑ j ∈ s.filter (fun j => g j ≠ 0), g j • v j = ∑ j ∈ s, g j • v j :=
    Finset.sum_filter_of_ne fun x _ hx h0 => hx (by rw [h0, zero_smul])
  have hmem := Finset.mem_filter.1 hi0Impl
  have ha : g i0 • v i0 ≠ 0 := smul_ne_zero hmem.2 (hvImpl i0)
  have hPrimrecSuccEqZero_4 : P.valuationIdentity (g i0 • v i0) = P.valuationIdentity (v i0) := by
    rw [Algebra.smul_def]
    exact P.valuationIdentityIdentity_7 hC.unfoldVAdd hC.ratFunc hmem.2 _
  have hrestImpl : P.oneLeFinrank (P.valuationIdentity (g i0 • v i0) + 1) (∑ j ∈ (s.filter fun j => g j ≠ 0).erase i0, g j • v j) := by
    apply P.sumMembership hC.addValuationWithTop
    intro j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.1 hj
    have hgjImpl := (Finset.mem_filter.1 hjs).2
    right
    rw [hPrimrecSuccEqZero_4, Algebra.smul_def, P.valuationIdentityIdentity_7 hC.unfoldVAdd hC.ratFunc hgjImpl]
    have h2 := hminImpl j hjs
    have h3 : P.valuationIdentity (v j) ≠ P.valuationIdentity (v i0) := fun h => hji (hinj h)
    omega
  exact centerInvariant hC P ha hrestImpl ((Finset.add_sum_erase _ (fun j => g j • v j) hi0Impl).trans (h1.trans hg))

theorem cardIffValuationIdentity (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl L K) (W : Submodule L K) [Module.Finite L W] :
    ∃ O : Finset ℤ, O.card = finrank L W ∧ ∀ j, j ∈ O ↔ ∃ q ∈ W, q ≠ 0 ∧ P.valuationIdentity q = j := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Set ℤ, S = {j | ∃ q ∈ W, q ≠ 0 ∧ P.valuationIdentity q = j} := ⟨_, rfl⟩
  have hmSImpl : ∀ j, j ∈ S ↔ ∃ q ∈ W, q ≠ 0 ∧ P.valuationIdentity q = j := by intro j; rw [hS]; rfl
  have hMonomialIdentity : ∀ j ∈ S, ∃ q, q ∈ W ∧ q ≠ 0 ∧ P.valuationIdentity q = j := fun j hj => by
    obtain ⟨q, hq, h0, ho⟩ := (hmSImpl j).1 hj
    exact ⟨q, hq, h0, ho⟩
  choose! pick hpW hp0 hpo using hMonomialIdentity
  have hli : ∀ T : Finset ℤ, (↑T ⊆ S) → T.card ≤ finrank L W := by
    intro T hT
    have hind : LinearIndependent L (fun j : T => (⟨pick j, hpW j (hT j.2)⟩ : W)) := by
      apply LinearIndependent.of_comp W.subtype
      apply pEqZero hC P
      · intro j
        exact hp0 j (hT j.2)
      · intro a b h
        change P.valuationIdentity (pick a) = P.valuationIdentity (pick b) at h
        rw [hpo a (hT a.2), hpo b (hT b.2)] at h
        exact Subtype.ext h
    have := hind.fintype_card_le_finrank
    simpa using this
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨T, hT, isPreconnectedInProof_12⟩ := Set.Infinite.exists_subset_card_eq hinf (finrank L W + 1)
    have := hli T hT
    omega
  have hBlockSizeEqLeTrans : ∀ j, j ∈ hfin.toFinset ↔ j ∈ S := fun j => hfin.mem_toFinset
  have hspanImpl : ∀ n : ℕ, ∀ w ∈ W, (hfin.toFinset.filter (fun j => P.valuationIdentity w ≤ j)).card ≤ n →
      w ∈ Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) := by
    intro n
    induction n with
    | zero =>
      intro w hw hc
      by_cases hw0 : w = 0
      · rw [hw0]; exact Submodule.zero_mem _
      · exfalso
        have hm : P.valuationIdentity w ∈ hfin.toFinset.filter (fun j => P.valuationIdentity w ≤ j) :=
          Finset.mem_filter.2 ⟨(hBlockSizeEqLeTrans _).2 ((hmSImpl _).2 ⟨w, hw, hw0, rfl⟩), le_refl _⟩
        have := Finset.card_pos.2 ⟨_, hm⟩
        omega
    | succ n ih =>
      intro w hw hc
      by_cases hw0 : w = 0
      · rw [hw0]; exact Submodule.zero_mem _
      have hjSImpl : P.valuationIdentity w ∈ S := (hmSImpl _).2 ⟨w, hw, hw0, rfl⟩
      have hb := hpW _ hjSImpl
      have hb0Impl := hp0 _ hjSImpl
      have hbo := hpo _ hjSImpl
      have hmem : P.val (w / pick (P.valuationIdentity w)) • pick (P.valuationIdentity w) ∈
          Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2
          (Finset.mem_image_of_mem pick ((hBlockSizeEqLeTrans _).2 hjSImpl))))
      have hw' : w - P.val (w / pick (P.valuationIdentity w)) • pick (P.valuationIdentity w) ∈ W := W.sub_mem hw (W.smul_mem _ hb)
      have hq0Impl : P.valuationIdentity (w / pick (P.valuationIdentity w)) = 0 := by
        rw [P.valuationIdentityIdentity_2 hC.unfoldVAdd hw0 hb0Impl, hbo, sub_self]
      have hx := P.algebraMapInProof_8 hC.ratFunc_2 (Or.inr hq0Impl.ge : P.oneLeFinrank 0 (w / pick (P.valuationIdentity w)))
      have hidImpl : w - P.val (w / pick (P.valuationIdentity w)) • pick (P.valuationIdentity w) =
          pick (P.valuationIdentity w) * (w / pick (P.valuationIdentity w) - algebraMap L K (P.val (w / pick (P.valuationIdentity w)))) := by
        rw [Algebra.smul_def]
        field_simp
        try ring
      have hgeImpl : P.oneLeFinrank (P.valuationIdentity w + 1) (w - P.val (w / pick (P.valuationIdentity w)) • pick (P.valuationIdentity w)) := by
        rw [hidImpl]
        exact P.algebraMapInProof_3 hC.unfoldVAdd (Or.inr (le_of_eq hbo.symm)) hx
      by_cases h0 : w - P.val (w / pick (P.valuationIdentity w)) • pick (P.valuationIdentity w) = 0
      · rw [sub_eq_zero.1 h0]; exact hmem
      have hlt : P.valuationIdentity w < P.valuationIdentity (w - P.val (w / pick (P.valuationIdentity w)) • pick (P.valuationIdentity w)) := by
        rcases hgeImpl with h | h
        · exact absurd h h0
        · omega
      have hsub : hfin.toFinset.filter (fun i => P.valuationIdentity (w - P.val (w / pick (P.valuationIdentity w)) • pick (P.valuationIdentity w)) ≤ i)
          ⊂ hfin.toFinset.filter (fun i => P.valuationIdentity w ≤ i) := by
        refine (Finset.ssubset_iff_of_subset ?_).2 ⟨P.valuationIdentity w, ?_, ?_⟩
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, by omega⟩
        · exact Finset.mem_filter.2 ⟨(hBlockSizeEqLeTrans _).2 hjSImpl, le_refl _⟩
        · rw [Finset.mem_filter]
          omega
      have hcard := Finset.card_lt_card hsub
      have h2 := ih _ hw' (by omega)
      have h3 : w = (w - P.val (w / pick (P.valuationIdentity w)) • pick (P.valuationIdentity w)) +
          P.val (w / pick (P.valuationIdentity w)) • pick (P.valuationIdentity w) := by abel
      rw [h3]
      exact Submodule.add_mem _ h2 hmem
  have heq : W = Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) := by
    apply le_antisymm
    · intro w hw
      exact hspanImpl _ w hw le_rfl
    · rw [Submodule.span_le]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact hpW j ((hBlockSizeEqLeTrans j).1 hj)
  refine ⟨hfin.toFinset, le_antisymm (hli _ (by simp)) ?_, fun j => by rw [hBlockSizeEqLeTrans, hmSImpl]⟩
  calc finrank L W = finrank L (Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K)) := by
        rw [← heq]
    _ ≤ (hfin.toFinset.image pick).card := finrank_span_finset_le_card _
    _ ≤ hfin.toFinset.card := Finset.card_image_le

end FinrankSpanFinsetLeCardSsubsetIffTheory

theorem toFinsetInProof : CardConditionCondition_26 := by
  intro hC L K _ _ _ _ P
  exact ⟨fun ι v hvImpl hinj => FinrankSpanFinsetLeCardSsubsetIffTheory.pEqZero hC P v hvImpl hinj, fun W _ => FinrankSpanFinsetLeCardSsubsetIffTheory.cardIffValuationIdentity hC P W⟩

end Arithmetic.FunctionFieldCurves.AutomorphismAge
