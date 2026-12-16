module
public import P.ThetaNullHeights.SymmetricForms.Below
public import P.ThetaNullHeights.SymmetricForms.DetNeZero

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open Matrix Arithmetic.AbelianHeights.ThetaNullHeight.CharZeroMatrixCondition_3

public theorem haveIOfFinite_3 : CharZeroMatrixCondition_3 := by
  intro F τ _ _ _ k B hB hkerImpl
  classical
  haveI : Fintype τ := Fintype.ofFinite τ
  letI : LinearOrder τ := LinearOrder.lift' (Finite.equivFin τ) (Finite.equivFin τ).injective
  haveI : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  haveI : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  obtain ⟨A, hASImpl, hSubmoduleSpan_5⟩ : ∃ A ∈ Submodule.span F (Set.range B),
      ∀ A' ∈ Submodule.span F (Set.range B), A'.rank ≤ A.rank := by
    obtain ⟨A, hA, hr⟩ := Nat.findGreatest_spec (P := fun r => ∃ A ∈ Submodule.span F (Set.range B),
      A.rank = r) (Nat.zero_le k) ⟨0, zero_mem _, Matrix.rank_zero⟩
    refine ⟨A, hA, fun A' hA' => ?_⟩
    rw [hr]
    exact Nat.le_findGreatest (A'.rank_le_width) ⟨A', hA', rfl⟩
  obtain ⟨P, Q, hPQ, a, absoluteValueInProof_13⟩ := mulEqDiagonal_10 (isSymmInProof_14 hB hASImpl)
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  have hMulEqTransposeMul : Qᵀ * Pᵀ = 1 := by rw [← transpose_mul, hPQ, transpose_one]
  let B' : τ → Matrix (Fin k) (Fin k) F := fun t => Pᵀ * B t * P
  have hB' : ∀ t, (B' t).IsSymm := fun t => by
    unfold Matrix.IsSymm
    simp only [B', transpose_mul, transpose_transpose, (hB t).eq, Matrix.mul_assoc]
  have hkerImpl_2 : ∀ x, (∀ t, B' t *ᵥ x = 0) → x = 0 := by
    intro x hx
    have h1 : P *ᵥ x = 0 := hkerImpl _ fun t => by
      have := congrArg (Qᵀ *ᵥ ·) (hx t)
      simpa [B', mulVec_mulVec, ← Matrix.mul_assoc, hMulEqTransposeMul] using this
    rw [show x = Q *ᵥ (P *ᵥ x) by rw [mulVec_mulVec, hQP, one_mulVec], h1, mulVec_zero]
  have hdiag : diagonal a ∈ Submodule.span F (Set.range B') := by
    rw [← absoluteValueInProof_13]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hASImpl
    rw [← hc]
    refine (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨c, ?_⟩
    simp only [B', Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  have hdetP : IsUnit P.det := by
    have := congrArg det hPQ
    rw [det_mul, det_one] at this
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one this)
  have hIsUnitEqDetTranspose : IsUnit Pᵀ.det := by rwa [det_transpose]
  have hr : ∀ X : Matrix (Fin k) (Fin k) F, (Pᵀ * X * P).rank = X.rank := fun X => by
    rw [rank_mul_eq_left_of_isUnit_det P _ hdetP, rank_mul_eq_right_of_isUnit_det Pᵀ X hIsUnitEqDetTranspose]
  have hrank : ∀ t (s : F), (diagonal a + s • B' t).rank ≤ (diagonal a).rank := by
    intro t s
    have e : diagonal a + s • B' t = Pᵀ * (A + s • B t) * P := by
      rw [← absoluteValueInProof_13]
      simp only [B', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [e, ← absoluteValueInProof_13, hr, hr]
    exact hSubmoduleSpan_5 _ (add_mem hASImpl (Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)))
  have hZImpl : ∀ t i i', a i = 0 → a i' = 0 → B' t i i' = 0 := fun t i i' hi hi' =>
    valueEqZero_677 a (B' t) (hrank t) hi hi'
  obtain ⟨N, hN, hdetImpl⟩ := detNeZero_15 B' a hB' hkerImpl_2 hdiag hZImpl
  refine ⟨Qᵀ * N * Q, mulMemSubmoduleMatrix B hPQ hN, ?_⟩
  have hOnePointNeOneNeZero : Q.det ≠ 0 := by
    intro h
    have := congrArg det hPQ
    rw [det_mul, det_one, h, mul_zero] at this
    exact zero_ne_one this
  rw [det_mul, det_mul, det_transpose]
  exact mul_ne_zero (mul_ne_zero hOnePointNeOneNeZero hdetImpl) hOnePointNeOneNeZero

end Arithmetic.AbelianHeights.ThetaNullHeight
