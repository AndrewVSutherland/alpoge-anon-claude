module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.ArithmeticVariantsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.NumberFieldFinrankCondition_10
open Arithmetic.V.DegreeOneTransfer NumberField Module AbcStatement

namespace NumberFieldInfinitePlaceCondition_11

variable {F : Type} [Field F] [NumberField F]

theorem posLogLeHeight_2 (x : F) (v : InfinitePlace F) : Real.posLog (v x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w x) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have htermImpl : Real.posLog (v x) ≤ v.mult * Real.posLog (v x) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have hsum : (v.mult : ℝ) * Real.posLog (v x) ≤ ∑ w : InfinitePlace F, w.mult * Real.posLog (w x) :=
    Finset.single_le_sum (f := fun w : InfinitePlace F => (w.mult : ℝ) * Real.posLog (w x))
      (fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ v)
  linarith

theorem logLeHeight_2 (x : F) (v : InfinitePlace F) : |Real.log (v x)| ≤ Height.logHeight₁ x := by
  rw [abs_le]
  constructor
  · have h := posLogLeHeight_2 x⁻¹ v
    rw [Height.logHeight₁_inv, map_inv₀, Real.posLog_apply] at h
    rw [Real.log_inv] at h
    linarith [le_max_right 0 (-Real.log (v x))]
  · have h := posLogLeHeight_2 x v
    rw [Real.posLog_apply] at h
    linarith [le_max_right 0 (Real.log (v x))]

theorem finrankEqLog (x : F) : (finrank ℚ F : ℝ) * ht x = Height.logHeight₁ x := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (finrank_pos (R := ℚ) (M := F)).ne'
  rw [ht, mul_div_cancel₀ _ hd]

end NumberFieldInfinitePlaceCondition_11

theorem heightLogHeight_2 : NumberFieldInfinitePlaceCondition_11 := fun F _ _ =>
  ⟨fun x => by rw [ht, ht, Height.logHeight₁_inv],
   fun x _ v => (NumberFieldInfinitePlaceCondition_11.finrankEqLog x).symm ▸ NumberFieldInfinitePlaceCondition_11.logLeHeight_2 x v⟩

end Arithmetic.Variants.DegreeOneTransferLemmas.NumberFieldFinrankCondition_10
