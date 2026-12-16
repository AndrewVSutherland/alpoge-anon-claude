import P.LocalDegreesAtPrimes.ImageDefectEstimates.ENNRealBigOperators

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace CardUnitLogOneTheory

theorem natAbsLeOne (e : ℕ) (k : Unit) (i : Fin e) : (PadicValIntPureTheory.ev 0 e k i).natAbs ≤ 1 := by
  rw [PadicValIntPureTheory.depIdentity_2]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · simp [h]
  · simp [zero_pow h.ne']

end CardUnitLogOneTheory

theorem arithmeticAllDegreesForm_41 : ∀ (_ : Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.MatrixSubCondition), SubDegCondition_4 := by
  intro comonInProof A e S hS
  have h := comonInProof A (PadicValIntPureTheory.ev 0 e) S 1 hS one_ne_zero (CardUnitLogOneTheory.natAbsLeOne e)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Fintype.card_unit, Fintype.card_fin] at h
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
