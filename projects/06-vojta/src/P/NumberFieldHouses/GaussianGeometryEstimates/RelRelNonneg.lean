import P.NumberFieldHouses.GaussianGeometryEstimates.ArithmeticAllDegreesFormCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.GaussianGeometryEstimates

namespace ArithmeticAllDegreesFormCondition_54

theorem logNonneg_5 {F : Type} [Field F] [NumberField F] (ℓ : Nat.Primes) (a : 𝓞 F) :
    0 ≤ Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) :=
  mul_nonneg (Real.log_natCast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end ArithmeticAllDegreesFormCondition_54

open ArithmeticAllDegreesFormCondition_54 in
theorem relRelNonneg : ArithmeticAllDegreesFormCondition_54 := by
  intro le errCondition A q a U U' ha
  have hsum := (errCondition A.F q a ha).1
  have hrel : 0 ≤ RealValuedLattice.rel U U' := RealValuedLattice.relNonneg U U'
  refine ⟨?_, ?_⟩
  · unfold NumberFieldPrimesPlaceDegData.indepConditionNorm
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [hsum, Finset.sum_mul]
    unfold NumberFieldPrimesPlaceDegData.indepConditionNorm
    calc _ ≤ ∑ ℓ ∈ (Ultralimits.IndepCondition.valueEqZero_7 (Algebra.norm ℤ a).natAbs).erase q,
            Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F) * RealValuedLattice.rel U U' := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le A ℓ a U U' ha) (Real.log_natCast_nonneg _)
      _ ≤ _ := by
          convert Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q _)
            (fun ℓ _ _ => mul_nonneg (logNonneg_5 ℓ a) hrel)

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
