import P.EffectiveAbelianVarieties.InterpolationDeterminants.AckAddSubgroup
import P.EffectiveAbelianVarieties.InterpolationDeterminants.AbsoluteValueIsNonarchimedean
import P.EffectiveAbelianVarieties.InterpolationDeterminants.AlgebraicClosureAbsNorm
import P.TranscendenceValuations.MordellLangCurves.SumIdentity
set_option autoImplicit false

open Module
theorem CanonicalHeights.P.val (he : CanonicalHeights.supportMonomial_2) : CanonicalHeights.FiniteDimensionalFinrankCondition_2 := by
  intro F D fd hD
  have : NumberField F := ⟨⟩
  have hI : CanonicalHeights.P.RpowLtRpowOfExponentGtIsEquivOfLtTheory.MatrixSymCondition F := fun _ n _ h => CanonicalHeights.P.MatrixSubmoduleArithmeticAction.natAbsIsNonarchimedean n h
  have hL : CanonicalHeights.P.RpowLtRpowOfExponentGtIsEquivOfLtTheory.HsImpl F := fun _ _ h => ValuationHeightToolkit.supportEqInfinitePlace h
  refine ⟨fun p v h => ?_, fun z m z0 P v hvImpl => ?_⟩
  · obtain ⟨a, π, hAlgebraMapNeZero_2, isUnitInProof_122, b⟩ := CanonicalHeights.P.RpowLtRpowOfExponentGtIsEquivOfLtTheory.val (algebraMap F CanonicalHeights.Q) hI hL hD h
    exact ⟨fun z m => a ⟨z, m⟩, π, π.2, fun e => hAlgebraMapNeZero_2 (Subtype.ext e), isUnitInProof_122, fun z m z0 => b ⟨z, m⟩ fun e => z0 (congrArg Subtype.val e)⟩
  · have k := CanonicalHeights.P.RpowLtRpowOfExponentGtIsEquivOfLtTheory.logLeLogHeight (algebraMap F CanonicalHeights.Q) hI hL (z := ⟨z, m⟩) (fun e => z0 (congrArg Subtype.val e)) P v hvImpl
    have n0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
    have e : ![1, z] = algebraMap F CanonicalHeights.Q ∘ ![1, ⟨z, m⟩] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    refine k.trans ?_
    rw [e, he (Fin 2) F _ _, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact (mul_div_cancel₀ _ n0.ne').ge.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hD) (div_nonneg (Height.logHeight_nonneg _) n0.le))
