module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.LiftLangConditionCondition
open AbcStatement NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl

private theorem sumEqInl_4 {α β : Type} (f : α ⊕ β → ℝ) (hf : f.support.Finite) :
    ∑ᶠ x, f x = ∑ᶠ a, f (.inl a) + ∑ᶠ b, f (.inr b) := by
  rw [← finsum_mem_univ, ← Set.range_inl_union_range_inr,
    finsum_mem_union' Set.isCompl_range_inl_range_inr.disjoint (hf.inter_of_right _) (hf.inter_of_right _),
    finsum_mem_range Sum.inl_injective, finsum_mem_range Sum.inr_injective]

theorem sumLeInl (hPL : NumberFieldPlaceCondition) {F B ι : Type} [Field F] [NumberField F] [Finite B] [Finite ι]
    (j : B → F) (u : B → ι → F) (hj : ∀ β, j β ≠ 0) (hu : ∀ β i, u β i ≠ 0) (c : Place F → B) (N : ℕ+)
    (ℓ : Place F → ℝ) (hℓ : ℓ.support.Finite)
    (h : ∀ w, ℓ w ≤ Real.log (w.norm (j (c w))) - normNormFinrank w (u (c w)) + Real.log (w.bound N)) :
    ∑ᶠ w, ℓ w ≤ infinitePlaceMult j u (fun v => c (.inl v)) (fun v => c (.inr v)) + 2 * finrank ℚ F * Real.log (N : ℕ) := by
  classical
  obtain ⟨-, -, hfin, hsum, -⟩ := hPL F
  let A : Place F → ℝ := fun w => Real.log (w.norm (j (c w))) - normNormFinrank w (u (c w))
  let Bd : Place F → ℝ := fun w => Real.log (w.bound N)
  have hFinrankIdentity_6 : A.support.Finite := by
    refine (Set.finite_iUnion fun β : B => (hfin _ (hj β)).1.union
      (Set.finite_iUnion fun i : ι => (hfin _ (hu β i)).1)).subset ?_
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨c w, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    exact hw (by simp [A, normNormFinrank, h1, h2])
  have hN : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have hCardinalIdentity : Bd.support.Finite := by
    refine (hfin _ hN).1.subset fun w hw => ?_
    simp only [Set.mem_ofPred_eq]
    intro h1
    exact hw (by simp [Bd, Place.bound, h1])
  have hframe : ∑ᶠ w, A w = infinitePlaceMult j u (fun v => c (.inl v)) (fun v => c (.inr v)) := by
    rw [sumEqInl_4 A hFinrankIdentity_6, finsum_eq_sum_of_fintype]
    unfold infinitePlaceMult
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      have hc (x : ι → F) : normNormFinrank (.inl v : Place F) x = 0 := by
        unfold normNormFinrank
        split <;> rfl
      simp [A, hc, Place.norm, Real.log_pow]
  calc ∑ᶠ w, ℓ w ≤ ∑ᶠ w, (A w + Bd w) :=
        finsum_le_finsum hℓ ((hFinrankIdentity_6.union hCardinalIdentity).subset (Function.support_add A Bd)) fun w => h w
    _ = ∑ᶠ w, A w + ∑ᶠ w, Bd w := finsum_add_distrib hFinrankIdentity_6 hCardinalIdentity
    _ = _ := by rw [hframe, hsum N]

end Arithmetic.CompleteVarieties.LiftLangConditionCondition
