import P.NumberFieldHouses.SlopeTwoReduction.NumberFieldLogCondition

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework NumberField modularFormCard

namespace MemSpanSingletonSpanSingletonEqTheory

lemma valuePos_53 (F : Type) [Field F] [NumberField F] : 0 < finrankExp_3 F := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  unfold finrankExp_3
  positivity

lemma fractionalIdealLeInfinitePlace {F : Type} [Field F] [NumberField F] (u : 𝓞 F) :
    ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (normFinrank u) ^ w.mult := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  rw [FractionalIdeal.absNorm_span_singleton, Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul,
    InfinitePlace.sum_mult_eq, normFinrank, mul_div_cancel₀ _ hd.ne', intLogHeight,
    Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← Algebra.coe_norm_int]
  push_cast
  exact le_max_right _ _

end MemSpanSingletonSpanSingletonEqTheory

theorem fractionalIdealSpanSingleton : ∀ (_ : NumberFieldFractionalIdealCondition_5), NumberFieldExpCondition_5 := by
  intro h F _ _ u hu
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu
  obtain ⟨x, hx, hxw⟩ := h F (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F)) (fun _ => Real.exp (normFinrank u))
    (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]) (fun _ => Real.exp_pos _) (MemSpanSingletonSpanSingletonEqTheory.fractionalIdealLeInfinitePlace u)
  obtain ⟨v, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hx
  have hcast : ((u * v : 𝓞 F) : F) = v • (u : F) := by
    rw [Algebra.smul_def]; push_cast; ring
  refine ⟨v, ?_, fun w => by rw [hcast]; exact hxw w⟩
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have h1 := (hxw w).1
  rw [zero_smul, map_zero] at h1
  exact absurd h1 (not_le.mpr (mul_pos (MemSpanSingletonSpanSingletonEqTheory.valuePos_53 F) (Real.exp_pos _)))

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
