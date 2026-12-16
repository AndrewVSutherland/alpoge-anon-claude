import P.ArithmeticMiyaokaYau.BranchFrames.FrameConst

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem tNotMem_2 {k : Type} [Field k] [CharZero k] (T : Finset k) : ∃ l : ℕ, (l : k) ∉ T := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (T.preimage (Nat.cast : ℕ → k) Nat.cast_injective.injOn)
  exact ⟨l, by simpa using hl⟩

theorem algebraMapAdjoin : FinrankConditionCutOutInWeight_3 := by
  intro cl derivationRatFunc_2 k K _ _ _ _ z hz
  have := IrreducibleSubmoduleCondition.charZeroInProof (k := k) K
  obtain ⟨j, hj⟩ : ∃ j, ∀ c, z j ≠ algebraMap k K c := by
    by_contra! h
    obtain ⟨x, hx, -⟩ := IrreducibleSubmoduleCondition.heightOneSpectrumEqAsIdeal (k := k) (F := K)
    have h1 : adjoin k (Set.range z) ≤ ⊥ := adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun j =>
      (h j).elim fun c hc => IntermediateField.mem_bot.mpr ⟨c, hc.symm⟩)
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp (h1 (hz ▸ IntermediateField.mem_top : x ∈ _))
    exact hx (isAlgebraic_algebraMap c)
  obtain ⟨D₀, h₀⟩ := cl.frameCondition k K _ hj
  let Z : Frame k K := ⟨z j, D₀, h₀⟩
  obtain ⟨l, hl⟩ := tNotMem_2 (Z.K.support.image fun y => y.val (z j))
  have h1 : z j - l ≠ 0 := sub_ne_zero.mpr (by simpa using hj l)
  obtain ⟨D, hD⟩ := cl.frameCondition k K (z j - l)⁻¹ fun c hc => hj (l + c⁻¹) (by simp [← hc])
  let Y : Frame k K := ⟨_, D, hD⟩
  obtain ⟨l', hl'⟩ := tNotMem_2 (Y.K.support.image fun y => -y.val (z j - l)⁻¹)
  let X : Frame k K := ⟨l' + (z j - l)⁻¹, D, by rw [map_add, hD, D.map_natCast, zero_add]⟩
  let B : Finset k := {1, 2} ∪ (X.K.support.filter fun y => y.oneLeFinrank 0 X.x).image fun y => y.val X.x
  have hB (c) : c ∈ B ↔ c = 1 ∨ c = 2 ∨ ∃ y : PlaceImpl k K, y.oneLeFinrank 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = c := by
    simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
      Finsupp.mem_support_iff, or_assoc, and_assoc, and_left_comm]
  refine ⟨j, l, l', X, B.card, fun i => B.equivFin.symm i, rfl, ⟨Subtype.val_injective.comp B.equivFin.symm.injective,
    ?_, fun y h h' => ⟨B.equivFin ⟨_, (hB _).mpr (.inr (.inr ⟨y, h, h', rfl⟩))⟩, by simp⟩, fun y => ?_⟩,
    fun i => ?_, fun i h => ?_⟩
  · exact (Finset.card_pair (by norm_num : (1 : k) ≠ 2)).ge.trans (Finset.card_le_card Finset.subset_union_left)
  · refine cl.addValuationWithTop k K y _ _ _ (y.leTransInProof (m := 0) (by omega) (by simpa using y.algebraMapInProof_4 cl.ratFunc l')) (.inr ?_)
    rw [y.orderIdentity cl.unfoldVAdd h1]
    by_contra h
    have h2 := (derivationRatFunc_2 k K Z y).2.2 1 (-l) one_ne_zero
    rw [one_smul, map_neg, map_natCast, ← sub_eq_add_neg] at h2
    change y.valuationIdentity (z j - l) ≠ 0 → Z.K y = y.valuationIdentity (z j - l) - 1 at h2
    exact hl (Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr (by omega),
      (SrcCompatAevalIffTgtData.leTransZeroLeOne cl (.inr (by rw [map_natCast]; omega))).2⟩)
  · rcases (hB _).mp (B.equivFin.symm i).2 with h | h | h
    exacts [.inl ⟨1, by simpa using h⟩, .inl ⟨2, by simpa using h⟩, .inr h]
  · rcases (hB _).mp (B.equivFin.symm i).2 with h' | h' | ⟨y, y1Impl, y2, hRLeY⟩
    · exact one_ne_zero (h'.symm.trans h)
    · exact two_ne_zero (h'.symm.trans h)
    · have := (SrcCompatAevalIffTgtData.intermediateFieldGt cl ⟨y1Impl, hRLeY.trans h⟩ (.const cl (l' : k))).2
      exact hl' (Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr y2, by simpa [X, neg_eq_iff_eq_neg] using this⟩)

end Arithmetic.Parshin.DataImpl
