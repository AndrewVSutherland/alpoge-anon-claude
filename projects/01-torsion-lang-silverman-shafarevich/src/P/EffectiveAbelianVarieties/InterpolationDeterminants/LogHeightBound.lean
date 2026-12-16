import P.EffectiveAbelianVarieties.InterpolationDeterminants.AckAddSubgroup
import P.EffectiveAbelianVarieties.InterpolationDeterminants.AbsoluteValueIsNonarchimedean
import P.EffectiveAbelianVarieties.InterpolationDeterminants.AlgebraicClosureAbsNorm
import P.TranscendenceValuations.MordellLangCurves.SumIdentity
set_option autoImplicit false

open Module
theorem CanonicalHeights.P.logHeightBound_8 (he : CanonicalHeights.supportMonomial_2) (hk : CanonicalHeights.YPairCondition) : CanonicalHeights.MatrixFiniteDimensionalCondition := by
  intro F r D A fd hD h0 hA
  have : NumberField F := ⟨⟩
  choose y hy c c0 hc using hA
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin r) (Fin r) F, ∀ i, y i = algebraMap F CanonicalHeights.Q ∘ B i := ⟨fun i j => ⟨y i j, hy i j⟩, fun _ => rfl⟩
  have e : A = Matrix.diagonal c * B.map (algebraMap F CanonicalHeights.Q) := by
    ext i j
    rw [Matrix.diagonal_mul, hc i, hB i]
    rfl
  have b0Impl : B.det ≠ 0 := fun z => h0 (by
    rw [e, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero, mul_zero])
  have d : ∀ v, CanonicalHeights.logDet v A = CanonicalHeights.P.RpowLtRpowOfExponentGtIsEquivOfLtTheory.differentiableOnGtEval v (B.map (algebraMap F CanonicalHeights.Q)) := fun v => by
    rw [← CanonicalHeights.P.RpowLtRpowOfExponentGtIsEquivOfLtTheory.matrixIdentity_635 v (e ▸ h0), ← e]
    rfl
  have n0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have l : ∑ i, Height.logHeight (B i) + finrank ℚ F * (r * Real.log r) ≤ D * (∑ i, CanonicalHeights.ht (A i) + r * Real.log r) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hD) (add_nonneg
      (Finset.sum_nonneg fun i _ => (hk _ _ (A i) (A i)).1) (mul_nonneg r.cast_nonneg (Real.log_natCast_nonneg r))))
    rw [mul_add, Finset.mul_sum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [(hk _ _ (A i) (A i)).2.1 (y i) ⟨c i, c0 i, hc i⟩, hB i, he (Fin r) F _ (B i), mul_div_cancel₀ _ n0.ne']
  have k := CanonicalHeights.P.RpowLtRpowOfExponentGtIsEquivOfLtTheory.logHeightBound_8 (algebraMap F CanonicalHeights.Q) (fun _ n _ h => CanonicalHeights.P.MatrixSubmoduleArithmeticAction.natAbsIsNonarchimedean n h) (fun _ _ h => ValuationHeightToolkit.supportEqInfinitePlace h) b0Impl
  simp only [d]
  exact ⟨fun P v hvImpl => (k.1 P v hvImpl).trans l, fun φ v hvImpl => (k.2 φ v hvImpl).trans l⟩
