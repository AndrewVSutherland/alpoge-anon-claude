import P.NumberFieldAbc.DenominatorBounds.Bottom

section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.NumberFieldFinrankCondition_10
open Arithmetic.V.DegreeOneTransfer NumberField Module AbcStatement
open Arithmetic.modularFormCard (varLocalHeight logDiscr)

def NumberFieldInfinitePlaceCondition_24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
  ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0

def NumberFieldInfinitePlaceCondition_11 : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ x : F, ht x⁻¹ = ht x) ∧
  ∀ x : F, x ≠ 0 → ∀ v : InfinitePlace F, |Real.log (v x)| ≤ finrank ℚ F * ht x

end Arithmetic.Variants.DegreeOneTransferLemmas.NumberFieldFinrankCondition_10

end

end

section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.NumberFieldFinrankCondition_10
open NumberField

namespace NumberFieldInfinitePlaceCondition_24

theorem valueNeZero_233 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0)
    (w : FinitePlace F) :
    w x ≠ 0 := by
  simpa using hx

theorem valueNeZero_217 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0)
    (v : InfinitePlace F) :
    v x ≠ 0 := by
  simpa using hx

theorem logEqFinitePlace {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    Real.log (∏ᶠ w : FinitePlace F, w x) = ∑ᶠ w : FinitePlace F, Real.log (w x) := by
  have hfin : (Function.mulSupport fun w : FinitePlace F => w x).Finite :=
      FinitePlace.hasFiniteMulSupport hx
  have hsub : Function.support (fun w : FinitePlace F => Real.log (w x)) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    intro h1
    exact hw (by simp [h1])
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ hsub,
    Real.log_prod]
  intro w _
  exact valueNeZero_233 hx w

theorem logEqInfinitePlace_4 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    Real.log (∏ v : InfinitePlace F, v x ^ v.mult) = ∑ v : InfinitePlace F,
        v.mult * Real.log (v x) := by
  rw [Real.log_prod]
  · simp [Real.log_pow]
  · intro v _
    exact pow_ne_zero _ (valueNeZero_217 hx v)

end NumberFieldInfinitePlaceCondition_24

open NumberFieldInfinitePlaceCondition_24 in
theorem logProdAbsEqOne : NumberFieldInfinitePlaceCondition_24 := by
  intro F _ _ x hx
  have h := congrArg Real.log (prod_abs_eq_one hx)
  rw [Real.log_mul, logEqInfinitePlace_4 hx, logEqFinitePlace hx, Real.log_one] at h
  · exact h
  · exact Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (valueNeZero_217 hx v)
  · rw [FinitePlace.prod_eq_inv_abs_norm hx]
    simpa using hx

end Arithmetic.Variants.DegreeOneTransferLemmas.NumberFieldFinrankCondition_10

end

end

section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.NumberFieldFinrankCondition_10
open Arithmetic.V.DegreeOneTransfer NumberField Module AbcStatement

namespace NumberFieldInfinitePlaceCondition_11

variable {F : Type} [Field F] [NumberField F]

theorem posLogLeHeight_2 (x : F) (v : InfinitePlace F) : Real.posLog (v x) ≤
    Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w x) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have htermImpl : Real.posLog (v x) ≤ v.mult * Real.posLog (v x) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have hsum : (v.mult : ℝ) * Real.posLog (v x) ≤ ∑ w : InfinitePlace F,
      w.mult * Real.posLog (w x) :=
    Finset.single_le_sum (f := fun w : InfinitePlace F => (w.mult : ℝ) * Real.posLog (w x))
      (fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ v)
  linarith

theorem logLeHeight_2 (x : F) (v : InfinitePlace F) : |Real.log (v x)| ≤
    Height.logHeight₁ x := by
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

end

end
