module
public import P.EllipticGaloisImages.NonSplitCartan.DetDistinct
public import P.EllipticGaloisImages.NonSplitCartan.ZModConditionIff
public import P.EllipticGaloisImages.NonSplitCartan.UnivLeSub

@[expose] public section

namespace Corollaries.LargeModPImage

open Matrix
open scoped Classical

theorem detDistinctZMod : PrimeMatrixCondition_12 := by
  intro p _ J d hJImpl hp hd
  have hp2 : p ≠ 2 := by omega
  obtain ⟨K, hDetNeDetPos, hMulNonneg_4, hDetDistinct_21, hDetDistinct_19, hDetDistinct_18, hDetDistinct_20⟩ := TraceZModCondition.detDistinct_5 hJImpl hp
  refine ⟨⟨K, hDetNeDetPos, hMulNonneg_4⟩, ?_⟩
  set T : Finset (ZMod p) := Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧
    ∃ m ∈ Finset.Icc 1 d, ZModCondition_3 ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ (6 * m))) with hT
  refine ⟨{1 + J, 1 + K} ∪ T.image (fun t => (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J), ?_, ?_, ?_⟩
  · have hTcard : T.card ≤ d * (6 * d) := by
      have hsub : T ⊆ (Finset.Icc 1 d).biUnion (fun m => Finset.univ.filter fun t : ZMod p =>
          ZModCondition_3 ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ (6 * m))) := by
        intro t ht
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        obtain ⟨_, m, hm, hs⟩ := ht
        exact Finset.mem_biUnion.2 ⟨m, hm, by simpa using hs⟩
      have nonnegativeLeMax : ∀ m ∈ Finset.Icc 1 d, (Finset.univ.filter fun t : ZMod p =>
          ZModCondition_3 ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ (6 * m))).card ≤ 6 * d := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        exact (TraceZModCondition.univLeSub hJImpl hp2 (by omega) (by omega)).trans (by omega)
      calc T.card ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ Finset.Icc 1 d, 6 * d := Finset.sum_le_sum nonnegativeLeMax
        _ = d * (6 * d) := by simp
    calc _ ≤ ({1 + J, 1 + K} : Finset _).card + (T.image _).card := Finset.card_union_le _ _
      _ ≤ 2 + T.card := add_le_add Finset.card_le_two Finset.card_image_le
      _ ≤ 6 * d ^ 2 + 2 := by nlinarith
  · intro φ hφ
    rcases Finset.mem_union.1 hφ with h | h
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact TraceZModCondition.detNeTrace hJImpl hp2
      · rw [Finset.mem_singleton] at h
        subst h
        exact ⟨hDetDistinct_21, hDetDistinct_19, hDetDistinct_18⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      exact TraceZModCondition.detDistinct_9 hJImpl hp2 (Finset.mem_filter.1 ht).2.1
  · intro α m _ hcomm hns hm1 hmdImpl hscImpl
    rcases hcomm with hc | ha
    · obtain ⟨x, y, rfl⟩ := TraceZModCondition.addIdentity_381 hJImpl hc
      have hy : y ≠ 0 := by
        rintro rfl
        exact hns ⟨x, by simp⟩
      by_cases hx : x = 0
      · subst hx
        refine ⟨1 + K, by simp, ?_⟩
        simpa using hDetDistinct_20 y
      · refine ⟨(-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + (x / y) • J,
          Finset.mem_union_right _ (Finset.mem_image.2 ⟨x / y, ?_, rfl⟩),
          TraceZModCondition.matrixEqZero_127 hJImpl hy⟩
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨div_ne_zero hx hy, m, Finset.mem_Icc.2 ⟨hm1, hmdImpl⟩, (TraceZModCondition.zModConditionIff hy _).1 hscImpl⟩
    · exact ⟨1 + J, by simp, TraceZModCondition.adjugateEqZero_2 hJImpl ha⟩

end Corollaries.LargeModPImage
