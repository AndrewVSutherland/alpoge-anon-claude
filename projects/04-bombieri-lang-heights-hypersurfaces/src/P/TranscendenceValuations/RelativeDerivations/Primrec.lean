import P.TranscendenceValuations.RelativeDerivations.AddSubmonoidTotalDegreeCondition
import P.TranscendenceValuations.RelativeDerivations.AdjoinComapApply
set_option autoImplicit false
open UniformPoints.W Fintype in
theorem UniformPoints.ValuationLeOneIffPowLePowLeftTheory.V.primrecInProof_2 (pow : UniformBounds.NumberFieldSubfieldCondition) : UniformPoints.V.AddSubgroupMatrixCondition_6 := by
  refine ⟨fun s => (s + 1) ^ (s + 2), fun s => Bd.mono (j := 4) (.pow (.succImpl .subInProof_2) (.succImpl .subInProof_2)), ?_⟩
  rintro s k _ _ Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D permInProof_13 tb isHomogeneousIdentity ge - ⟨c, -, h⟩
  obtain ⟨a, b⟩ := UniformPoints.ValuationLeOneIffPowLePowLeftTheory.V.matrixGtIsTranscendenceBasis pow permInProof_13 isHomogeneousIdentity.fg tb isHomogeneousIdentity.tb ge h
  rw [card_sum] at c
  refine ⟨⟨by omega, isHomogeneousIdentity.tb, a⟩, fun I _ _ hI A _ L _ _ _ _ ι finrankEqSubmodule => ?_⟩
  have l : s + s * s ≤ (s + 1) ^ (s + 2) := le_trans (by nlinarith) (Nat.pow_le_pow_right s.succ_pos (Nat.le_add_left 2 s))
  refine ⟨le_trans ?_ l, (b I A L ι finrankEqSubmodule).1, (b I A L ι finrankEqSubmodule).2.mono ((Nat.pow_le_pow_left s.le_succ _).trans (Nat.pow_le_pow_right s.succ_pos (by omega)))
    (((Nat.mul_le_mul_left s hI).trans (Nat.le_add_left _ _)).trans l)⟩
  rw [card_sum, card_prod]
  exact add_le_add ((Fintype.card_le_of_injective _ Subtype.val_injective).trans (by omega)) (Nat.mul_le_mul hI (by omega))
