module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.ExistsLimSig
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.ComapSubmodule

@[expose] public section

open MeasureTheory
noncomputable section
namespace ArithmeticProofFramework.ComplSubsetComplComplUnionTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem

variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {Ω : Type*} [MeasurableSpace Ω]
  (C : MeasurableSpaceMeasureFinCellData Ω (M.Sub Unit))

theorem subalgebraEndEqSub : ∃ e : Set Ω → M.toSubmoduleSystem.subalgebraEnd, ∀ E, MeasurableSet E →
    e E * e E = e E ∧ Sub.subInProof_3 (e E) ⊤ = C.cell E ∧ Sub.subInProof_3 (1 - e E) ⊤ = C.cell Eᶜ := by
  classical
  exact ⟨fun E => if hE : MeasurableSet E then
    (mulEqSub (C.isComplCell hE)).choose else 0,
    fun E hE => by simpa [hE] using (mulEqSub (C.isComplCell hE)).choose_spec⟩

theorem fEqG_27 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    {f g : M.toSubmoduleSystem.subalgebraEnd}
    (h : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      ∀ x ∈ (C.cell G).1, f.1 (x ()) = g.1 (x ())) : f = g := by
  have hK : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      C.cell G ≤ Sub.subInProof_18 (f - g) ⊥ := fun G hG h₁ h₂ => Sub.iffIffConst.2 fun x hx => by
    simpa [Sub.iffIffSub_2, funext_iff, sub_eq_zero] using fun _ => h G hG h₁ h₂ x hx
  have hs : ∀ A, MeasurableSet A → (A ⊆ E ∨ A ⊆ Eᶜ) → C.cell A ≤ Sub.subInProof_18 (f - g) ⊥ := by
    intro A hA hMulLeExp_5
    have h' : ∀ B ⊆ A, B ⊆ E ∨ B ⊆ Eᶜ := fun B hB => hMulLeExp_5.imp hB.trans hB.trans
    rw [← Set.inter_union_compl A F, C.hCellIdentity_2 _ _ (hA.inter hF) (hA.inter hF.compl)]
    exact sup_le (hK _ (hA.inter hF) (h' _ Set.inter_subset_left) (.inl Set.inter_subset_right))
      (hK _ (hA.inter hF.compl) (h' _ Set.inter_subset_left) (.inr Set.inter_subset_right))
  have htop : (⊤ : M.Sub Unit) ≤ Sub.subInProof_18 (f - g) ⊥ := by
    rw [← (C.isComplCell hE).sup_eq_top]
    exact sup_le (hs E hE (Or.inl le_rfl)) (hs _ hE.compl (Or.inr le_rfl))
  exact sub_eq_zero.1 (subIff_8.1 (le_bot_iff.1 ((Sub.galoisConnectionSub _).le_iff_le.2 htop)))

section cellInProof_8
variable {C} {e : Set Ω → M.toSubmoduleSystem.subalgebraEnd} (he : ∀ E, MeasurableSet E →
  e E * e E = e E ∧ Sub.subInProof_3 (e E) ⊤ = C.cell E ∧ Sub.subInProof_3 (1 - e E) ⊤ = C.cell Eᶜ)
  {E F G : Set Ω} {x : Unit → M.W}
include he

theorem cellBoundEventuallyLEEq (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1)
    (h : G ⊆ E) : (e E).1 (x ()) = x () := by
  exact linearMapCongrFunEq_3 (he E hE).1
    ((he E hE).2.1 ▸ Sub.iffIffConst.1 (C.cellBound hG hE h.eventuallyLE) hx) ()

theorem valueEqZero_563 (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1)
    (h : G ⊆ Eᶜ) : (e E).1 (x ()) = 0 := by
  exact valueEqZero_272 (by rw [mul_sub, mul_one, (he E hE).1, sub_self])
    ((he E hE).2.2 ▸ Sub.iffIffConst.1 (C.cellBound hG hE.compl h.eventuallyLE) hx) ()

theorem univEqOne_3 : e Set.univ = 1 := by
  obtain ⟨h₀, h₁, h₂⟩ := he Set.univ MeasurableSet.univ
  refine eIdentity_7 h₀ (one_mul 1) ?_ ?_
  · rw [h₁, C.hCellEqTop, Sub.aIdentity_4]
  · rw [h₂, Set.compl_univ, C.cellEqBot, sub_self, Sub.botIdentity]

theorem interEqMul (hE : MeasurableSet E) (hF : MeasurableSet F) : e (E ∩ F) = e E * e F := by
  have hEF := hE.inter hF
  refine fEqG_27 C hE hF fun G hG h₁ h₂ x hx => ?_
  change _ = (e E).1 ((e F).1 (x ()))
  rcases h₂ with h₂ | h₂
  · rw [cellBoundEventuallyLEEq he hF hG hx h₂]
    rcases h₁ with h₁ | h₁
    · rw [cellBoundEventuallyLEEq he hEF hG hx (Set.subset_inter h₁ h₂), cellBoundEventuallyLEEq he hE hG hx h₁]
    · rw [valueEqZero_563 he hEF hG hx (h₁.trans (Set.compl_subset_compl.2 Set.inter_subset_left)),
        valueEqZero_563 he hE hG hx h₁]
  · rw [valueEqZero_563 he hF hG hx h₂, map_zero,
      valueEqZero_563 he hEF hG hx (h₂.trans (Set.compl_subset_compl.2 Set.inter_subset_right))]

theorem unionEqAdd_4 (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) :
    e (E ∪ F) = e E + e F := by
  have hEF := hE.union hF
  refine fEqG_27 C hE hF fun G hG h₁ h₂ x hx => ?_
  change _ = (e E).1 (x ()) + (e F).1 (x ())
  rcases h₁ with h₁ | h₁
  · rw [cellBoundEventuallyLEEq he hEF hG hx (h₁.trans Set.subset_union_left), cellBoundEventuallyLEEq he hE hG hx h₁,
      valueEqZero_563 he hF hG hx (h₁.trans (Set.subset_compl_iff_disjoint_right.2 h)), add_zero]
  · rw [valueEqZero_563 he hE hG hx h₁, zero_add]
    rcases h₂ with h₂ | h₂
    · rw [cellBoundEventuallyLEEq he hEF hG hx (h₂.trans Set.subset_union_right), cellBoundEventuallyLEEq he hF hG hx h₂]
    · rw [valueEqZero_563 he hF hG hx h₂, valueEqZero_563 he hEF hG hx
        (Set.compl_union E F ▸ Set.subset_inter h₁ h₂)]

theorem subLeS_2 (S : M.Sub Unit) :
    C.MeasurableSetCellCondition S ↔ ∀ E, MeasurableSet E → Sub.subInProof_3 (e E) S ≤ S := by
  exact forall₂_congr fun E hE => by rw [subIff_10 (he E hE).1, (he E hE).2.1, (he E hE).2.2]
end cellInProof_8

end ArithmeticProofFramework.ComplSubsetComplComplUnionTheory
