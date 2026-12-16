module

public import P.DiophantineApplications.CurveFunctionFields.Smooth

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace IterateMapZeroIterateMapAddTheory

open Polynomial

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [CharZero L] [Algebra k L]

def powerSeries_3 (D : Derivation k K K) (x : K →ₐ[k] L) (f : K) : PowerSeries L :=
  PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • x (D^[n] f)

variable (D : Derivation k K K) (x : K →ₐ[k] L)

theorem powerSeriesEqFactorial (f : K) (n : ℕ) :
    PowerSeries.coeff n (powerSeries_3 D x f) = ((n.factorial : ℚ)⁻¹) • x (D^[n] f) := by
  simp [powerSeries_3]

theorem powerSeriesDerivative (f : K) :
    PowerSeries.derivative (R := L) (powerSeries_3 D x f) = powerSeries_3 D x (D f) := by
  ext n
  rw [PowerSeries.coeff_derivative, powerSeriesEqFactorial, powerSeriesEqFactorial, Function.iterate_succ_apply]
  have h : ((n + 1).factorial : L) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  simp only [Rat.smul_def, Nat.factorial_succ, Nat.cast_mul, Rat.cast_inv, Rat.cast_mul, Rat.cast_natCast]
  push_cast
  field_simp

theorem powerSeriesIdentity_7 (f g : K) : powerSeries_3 D x (f + g) = powerSeries_3 D x f + powerSeries_3 D x g := by
  ext n
  simp [powerSeriesEqFactorial, iterate_map_add, smul_add]

theorem powerSeriesIdentity_5 (f g : K) : powerSeries_3 D x (f * g) = powerSeries_3 D x f * powerSeries_3 D x g := by
  ext n
  induction n generalizing f g with
  | zero => rw [PowerSeries.coeff_mul]; simp [powerSeriesEqFactorial]
  | succ n ih =>
    have hn : ((n : L) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    refine mul_right_cancel₀ hn ?_
    rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative, powerSeriesDerivative,
      Derivation.leibniz D f g, smul_eq_mul, smul_eq_mul, powerSeriesIdentity_7, map_add, ih, ih,
      (PowerSeries.derivative (R := L)).leibniz, powerSeriesDerivative, powerSeriesDerivative, smul_eq_mul,
      smul_eq_mul, map_add]

theorem powerSeriesIdentity_58 (c : k) :
    powerSeries_3 D x (algebraMap k K c) = PowerSeries.C (algebraMap k L c) := by
  ext n
  rcases n with _ | n
  · simp [powerSeriesEqFactorial]
  · rw [powerSeriesEqFactorial, Function.iterate_succ_apply, Derivation.map_algebraMap, iterate_map_zero, map_zero,
      smul_zero, PowerSeries.coeff_C]
    simp

def powerSeriesMvPolynomial : K →ₐ[k] PowerSeries L where
  toFun := powerSeries_3 D x
  map_one' := by simpa using powerSeriesIdentity_58 D x 1
  map_mul' := powerSeriesIdentity_5 D x
  map_zero' := by simpa using powerSeriesIdentity_58 D x 0
  map_add' := powerSeriesIdentity_7 D x
  commutes' c := by
    rw [powerSeriesIdentity_58]
    simp only [MvPowerSeries.algebraMap_apply]
    rfl

theorem powerSeriesIdentity_20 (f : K) : powerSeriesMvPolynomial D x f = powerSeries_3 D x f := rfl

theorem powerSeriesIdentity_28 {t : K} (ht : D t = 1) :
    powerSeriesMvPolynomial D x t = PowerSeries.C (x t) + PowerSeries.X := by
  ext n
  rw [powerSeriesIdentity_20, powerSeriesEqFactorial, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
  rcases n with _ | _ | n
  · simp
  · simp [ht]
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ht, Derivation.map_one_eq_zero, iterate_map_zero]
    simp

end IterateMapZeroIterateMapAddTheory
end Corollaries.Curves
