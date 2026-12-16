module

public import P.SmallPlaneModels.WittVectorCoeffs.ArithmeticCondition

public section

namespace Arithmetic.CurveReduction.RootParFinrankBoundJacData

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

private lemma coeffIdentity_4 (x : WittVector p k) (m : ℕ) : (x ^ m).coeff 0 = x.coeff 0 ^ m := by
  simpa using map_pow WittVector.constantCoeff x m

variable [CharP k p]

private lemma coeffIdentity_174 (hW : PrimeWittVectorCondition_35) (x y : WittVector p k) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [(hW p k x y).2, CharP.cast_eq_zero, zero_mul, zero_mul, add_zero]

private lemma mulEqAdd_74 (hW : PrimeWittVectorCondition_35) {x y : WittVector p k} (hx : x.coeff 0 ≠ 0)
    (hy : y.coeff 0 ≠ 0) : powerSeriesCoeff p (x * y) = powerSeriesCoeff p x + powerSeriesCoeff p y := by
  simp only [powerSeriesCoeff, coeffIdentity_174 hW, WittVector.mul_coeff_zero]
  field_simp
  ring

private lemma powEqMul_48 (hW : PrimeWittVectorCondition_35) {x : WittVector p k} (hx : x.coeff 0 ≠ 0) (m : ℕ) :
    powerSeriesCoeff p (x ^ m) = m * powerSeriesCoeff p x := by
  induction m with
  | zero => simp [powerSeriesCoeff]
  | succ m ih =>
    rw [pow_succ, mulEqAdd_74 hW (by rw [coeffIdentity_4]; exact pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem coeffWittVector : ArithmeticCondition_478 := by
  intro hW p _ k _ _ u y y' ρ m n hu hρ hy
  have hy₀ : y.coeff 0 * y'.coeff 0 = u.coeff 0 := by rw [← WittVector.mul_coeff_zero, hy]
  have hy0 : y.coeff 0 ≠ 0 := left_ne_zero_of_mul (hy₀ ▸ hu)
  have hValuationDistinct : y'.coeff 0 ≠ 0 := right_ne_zero_of_mul (hy₀ ▸ hu)
  have hOneBound_25 : ρ.coeff 0 * u.coeff 0 ^ m = u.coeff 0 ^ n * y.coeff 0 := by
    rw [← coeffIdentity_4, ← coeffIdentity_4, ← WittVector.mul_coeff_zero,
      ← WittVector.mul_coeff_zero, hρ]
  have kInProof : ρ.coeff 0 ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hOneBound_25
    exact mul_ne_zero (pow_ne_zero _ hu) hy0 hOneBound_25.symm
  have hL := congrArg (powerSeriesCoeff p) hρ
  rw [mulEqAdd_74 hW kInProof (by rw [coeffIdentity_4]; exact pow_ne_zero _ hu),
    mulEqAdd_74 hW (by rw [coeffIdentity_4]; exact pow_ne_zero _ hu) hy0,
    powEqMul_48 hW hu, powEqMul_48 hW hu] at hL
  have hLinearCombinationIdentity_3 : powerSeriesCoeff p ρ = (n - m) * powerSeriesCoeff p u + powerSeriesCoeff p y := by linear_combination hL
  rw [hLinearCombinationIdentity_3]
  simp only [powerSeriesCoeff]
  rw [← hy₀]
  field_simp
  ring

end Arithmetic.CurveReduction.RootParFinrankBoundJacData
