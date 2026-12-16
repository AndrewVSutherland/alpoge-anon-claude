module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CorollariesCondition3

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_3

open AbcStatement Real Module NumberField

namespace IntermediateFieldAlgebraicCondition_4

noncomputable def toAffinePoint_29 (L : IntermediateField ℚ AlgebraicImpl) : L →+* ℂ :=
  ((algebraicClosure ℚ ℂ).val.comp L.val).toRingHom

theorem algebraicIdentity (L : IntermediateField ℚ AlgebraicImpl) (x : L) :
    toAffinePoint_29 L x = ((x : AlgebraicImpl) : ℂ) := rfl

theorem posLogLeHeight_2 {K : Type} [Field K] [NumberField K] (w : InfinitePlace K) (x : K) :
    log⁺ (w x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace K, log⁺ (v x) := finsum_nonneg fun _ ↦ posLog_nonneg
  have hw : log⁺ (w x) ≤ (w.mult : ℝ) * log⁺ (w x) :=
    le_mul_of_one_le_left posLog_nonneg InfinitePlace.one_le_mult
  have hsum : (w.mult : ℝ) * log⁺ (w x) ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * log⁺ (v x))
      (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
  linarith

end IntermediateFieldAlgebraicCondition_4

open IntermediateFieldAlgebraicCondition_4 in
theorem finrankCastNeZero : IntermediateFieldAlgebraicCondition_4 := by
  intro L _ x
  have hd : (finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hFinrankIdentity : (finrank ℚ L : ℝ) * ht x = Height.logHeight₁ x := by
    unfold ht
    field_simp
  rw [hFinrankIdentity, ← posLog_eq_log_max_one (norm_nonneg _), ← algebraicIdentity,
    ← InfinitePlace.apply (toAffinePoint_29 L) x]
  exact posLogLeHeight_2 _ x

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_3
