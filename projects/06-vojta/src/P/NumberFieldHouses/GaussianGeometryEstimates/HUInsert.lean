import P.NumberFieldHouses.GaussianGeometryEstimates.ArithmeticAllDegreesFormCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.GaussianGeometryEstimates

theorem hUInsert (h : SubSummableCondition) : PrimesSubCondition_16 := by
  intro A q U U' s hU hU' hq
  have hsum := (h A U U' hU hU').2
  have hle : ∑ ℓ ∈ insert q s, Real.log ℓ * A.B.relGrpOver_2 ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.relGrpOver_2 ℓ U U' :=
    hsum.sum_le_tsum _ fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hq] at hle
  unfold NumberFieldPrimesPlaceDegData.boundConditionPrimesLog NumberFieldPrimesPlaceDegData.withZeroMultiplicative
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
