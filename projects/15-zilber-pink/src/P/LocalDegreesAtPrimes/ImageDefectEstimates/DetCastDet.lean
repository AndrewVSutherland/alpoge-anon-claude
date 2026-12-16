import P.LocalDegreesAtPrimes.ImageDefectEstimates.PrimesStepCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace InjectiveSupportMonomialCondition

theorem detEqOne_9 (N : ℤ) : (PrimesMassTheory.existsIdealMvPolynomial N).det = 1 := by
  simp [PrimesMassTheory.existsIdealMvPolynomial, Matrix.det_fin_two_of]

theorem hBoundInProof_2 {N : ℤ} {H : ℕ} (hN : |N| ≤ H) (hH : 1 ≤ H) : maxEntryNatAbs (PrimesMassTheory.existsIdealMvPolynomial N) ≤ H := by
  unfold maxEntryNatAbs
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [PrimesMassTheory.existsIdealMvPolynomial]
  all_goals first | exact hH | (rw [Int.abs_eq_natAbs] at hN; exact_mod_cast hN)

theorem pairwiseNeMul {F : Type} [Field F] [CharZero F] {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) :
    Pairwise fun v w => intMatrixCast F (PrimesMassTheory.existsIdealMvPolynomial (N v)) 0 0 * intMatrixCast F (PrimesMassTheory.existsIdealMvPolynomial (N w)) 0 1 ≠
      intMatrixCast F (PrimesMassTheory.existsIdealMvPolynomial (N v)) 0 1 * intMatrixCast F (PrimesMassTheory.existsIdealMvPolynomial (N w)) 0 0 := by
  intro v w hvw h
  simp [PrimesMassTheory.existsIdealMvPolynomial, intMatrixCast] at h
  exact hvw (hN h).symm

end InjectiveSupportMonomialCondition

open InjectiveSupportMonomialCondition in
theorem detCastDet : InjectiveSupportMonomialCondition := by
  intro A k R H N z hN hle hH hz
  exact ⟨{ E := { g := fun v => intMatrixCast A.F (PrimesMassTheory.existsIdealMvPolynomial (N v))
                  det := fun v => by rw [← Int.cast_det, detEqOne_9, Int.cast_one]; exact one_ne_zero
                  pairwise_point_ne := pairwiseNeMul hN
                  z := z
                  R := fun _ => R
                  int := fun v => (hz v).2
                  existsIsUnitFactorial := fun v => PrimesMassTheory.existsIdealMvPolynomial (N v)
                  cast := fun _ => rfl
                  one := fun v => detEqOne_9 (N v)
                  fin := fun v => (hz v).1
                  H := H
                  bound := fun v => hBoundInProof_2 (hle v) hH }
           existsIsUnitFactorial := fun _ => rfl
           lab := fun _ => rfl
           range := fun _ => rfl
           diteEqLeftConstEq := rfl
           inj := hN
           le := hle }⟩

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates
