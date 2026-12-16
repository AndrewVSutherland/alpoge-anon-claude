module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.StepBound
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound
public import P.LocalDegreesAtPrimes.PadicLogBounds.InlBoundNorm

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.ModelCondition
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

theorem sumRed {C : ℝ} (hC : 96 ≤ C) : d.LogPrimesLogCondition C := by
  intro y z δ R hδ hR xEqZero subringInProof_8 hy hz
  have hw : ∀ ℓ : Nat.Primes, |Real.log ℓ| ≤ 1 * Real.log ℓ := fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]
  have hχ : ∀ S S' : A.M.Sub Unit, A.IsStepGenerated S → A.IsStepGenerated S' →
      d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ S S' - 4 ≤
        d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
    intro S S' hS hS'
    have := d.degBoundInProof hS hS'
    simpa using this
  have hm := d.stepBoundInProof_10 hδ hR xEqZero subringInProof_8 hy hz (fun S => d.deg S) (degEqZero_6 d) (degEqZero_5 d)
    (fun ℓ => Real.log ℓ) 1 hw 4 (by norm_num) hχ
  have hl : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key : 96 * (R * Real.log (2 * R / δ)) ≤ C * (R * Real.log (2 * R / δ)) :=
    mul_le_mul_of_nonneg_right hC hl
  unfold ArakelovDegree.primesLog ArakelovDegree.D
  nlinarith

end ZeroFreeHalfPlane.ModelCondition
