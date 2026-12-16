module
public import P.SmallPlaneModels.WittVectorCoeffs.ArithmeticCondition

public section

namespace Arithmetic.CurveReduction.RootParFinrankBoundJacData

variable {ι L : Type} [Field L] {v : AbsoluteValue L ℝ} {a : ι → L}

private theorem posSubNeZeroMem (ha : Function.Injective a) {κ : ℝ} {i j k l : ι}
    (existsDenCast : k ≠ l) (h : v (a i - a j) ≤ κ * v (a k - a l)) : (i, j, k, l) ∈ arithmeticInProof_121 v a κ := by
  have hpos : 0 < v (a k - a l) := v.pos (sub_ne_zero.2 (ha.ne existsDenCast))
  refine ⟨existsDenCast, ?_⟩
  rw [arithmeticInProof_24, map_div₀, div_le_iff₀ hpos]
  exact h

private theorem infinitePlaceMemLam [DecidableEq ι] (ha : Function.Injective a) {infinitePlaceInProof κ : ℝ} (hκ : infinitePlaceInProof ≤ κ)
    (hspImpl : CardCondition_35 v a infinitePlaceInProof) (htriImpl : ∀ x y : L, v y ≤ infinitePlaceInProof * v x → v (x + y) ≤ κ * v x)
    (T : Finset ι) :
    (∀ l₁ ∈ T, ∀ l₂ ∈ T, ∀ l₃ ∈ T, ∀ l ∉ T, v (a l₁ - a l₂) ≤ infinitePlaceInProof * v (a l - a l₃)) →
      ∀ i ∈ T, lamInProof (arithmeticInProof_121 v a κ) T i := by
  induction T using Finset.strongInduction with
  | H T ih =>
  intro hT i hi
  rcases lt_or_ge T.card 2 with hc | hc
  · obtain rfl : T = {i} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hi, fun x hx => Finset.card_le_one.1 (by omega) x hx i hi⟩
    exact lamInProof.leaf i
  obtain ⟨A, hMulNonneg_2, hA, sumCondition_5, hsplit⟩ := hspImpl T hc
  obtain ⟨A', hMemSdiff_2, hILtIA, ⟨j, hInrIdentity_13⟩, hPowIdentity_9⟩ : ∃ A' ⊆ T, i ∉ A' ∧ A'.Nonempty ∧
      ∀ l ∈ A', ∀ l' ∈ T \ A', ∀ m ∈ T, ∀ m' ∈ T, v (a m - a m') ≤ infinitePlaceInProof * v (a l - a l') := by
    by_cases hIABound : i ∈ A
    · refine ⟨T \ A, Finset.sdiff_subset, fun h => (Finset.mem_sdiff.1 h).2 hIABound, sumCondition_5, ?_⟩
      rw [Finset.sdiff_sdiff_eq_self hMulNonneg_2]
      intro l hl l' hl' m hm m' hm'
      rw [v.map_sub (a l)]
      exact hsplit l' hl' l hl m hm m' hm'
    · exact ⟨A, hMulNonneg_2, hIABound, hA, hsplit⟩
  have hjT := hMemSdiff_2 hInrIdentity_13
  have hMemSdiffIdentity : i ∈ T \ A' := Finset.mem_sdiff.2 ⟨hi, hILtIA⟩
  have mem {x y z w : ι} (hzw : z ≠ w) (h : v (a x - a y) ≤ infinitePlaceInProof * v (a z - a w)) :
      (x, y, z, w) ∈ arithmeticInProof_121 v a κ :=
    posSubNeZeroMem ha hzw (h.trans (mul_le_mul_of_nonneg_right hκ (v.nonneg _)))
  refine lamInProof.node hMemSdiff_2 hILtIA hInrIdentity_13
    ⟨fun h => hILtIA (h ▸ hInrIdentity_13), hi, hjT, fun l hl => ?_, fun l hl => ?_⟩
    (fun l hl => ⟨fun l' hl' => ?_, fun l' hl' => ?_⟩)
    (ih _ (Finset.sdiff_ssubset hMemSdiff_2 ⟨j, hInrIdentity_13⟩) ?_ i hMemSdiffIdentity)
    (ih _ ((Finset.ssubset_iff_of_subset hMemSdiff_2).2 ⟨i, hi, hILtIA⟩) ?_ j hInrIdentity_13)
  · exact mem (fun h => hILtIA (h ▸ hInrIdentity_13)) (hPowIdentity_9 j hInrIdentity_13 i hMemSdiffIdentity l hl i hi)
  · exact mem (fun h => hl (h ▸ hi)) (hT j hjT i hi i hi l hl)
  · exact mem (fun h => (Finset.mem_sdiff.1 hl').2 (h ▸ hl)) (hPowIdentity_9 l hl l' hl' j hjT i hi)
  · have hLogBound_42 := hMemSdiff_2 hl
    refine posSubNeZeroMem ha (fun h => hl' (h ▸ hLogBound_42)) ?_
    have h := htriImpl (a l' - a l) (a l - a i) (hT l hLogBound_42 i hi l hLogBound_42 l' hl')
    rwa [sub_add_sub_cancel] at h
  · intro l₁ h₁ l₂ h₂ l₃ h₃ l hl
    by_cases hLogBound_42 : l ∈ T
    · have hByIdentity_151 : l ∈ A' := by
        by_contra h
        exact hl (Finset.mem_sdiff.2 ⟨hLogBound_42, h⟩)
      exact hPowIdentity_9 l hByIdentity_151 l₃ h₃ l₁ (Finset.mem_sdiff.1 h₁).1 l₂ (Finset.mem_sdiff.1 h₂).1
    · exact hT l₁ (Finset.mem_sdiff.1 h₁).1 l₂ (Finset.mem_sdiff.1 h₂).1 l₃
        (Finset.mem_sdiff.1 h₃).1 l hLogBound_42
  · intro l₁ h₁ l₂ h₂ l₃ h₃ l hl
    by_cases hLogBound_42 : l ∈ T
    · rw [v.map_sub (a l)]
      exact hPowIdentity_9 l₃ h₃ l (Finset.mem_sdiff.2 ⟨hLogBound_42, hl⟩) l₁ (hMemSdiff_2 h₁) l₂ (hMemSdiff_2 h₂)
    · exact hT l₁ (hMemSdiff_2 h₁) l₂ (hMemSdiff_2 h₂) l₃ (hMemSdiff_2 h₃) l hLogBound_42

theorem infinitePlaceUniv : AbsoluteValueInfinitePlaceCondition := by
  intro ι _ _ L _ v a infinitePlaceInProof κ ha hκ hspImpl htriImpl i
  exact infinitePlaceMemLam ha hκ hspImpl htriImpl Finset.univ
    (fun _ _ _ _ _ _ l hl => absurd (Finset.mem_univ l) hl) i (Finset.mem_univ i)

end Arithmetic.CurveReduction.RootParFinrankBoundJacData
