module

public import P.Framework.GaussianModels.CentralLimitModels.MeasureEqProd
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction

theorem lawLinearCombinationEq {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) (a b : ℝ) :
    bivariateGaussianTail p q r a b = bivariateGaussianTail p' q' r' a b := by
  rw [← realIdentity_2, ← realIdentity_2, measureExtOfCharFunDualEq (measureInProof_9 p q r)
    (measureInProof_9 p' q' r') fun s _ t _ => ?_]
  have e : (s * p + t * q) ^ 2 + (t * r) ^ 2 = (s * p' + t * q') ^ 2 + (t * r') ^ 2 := by
    linear_combination s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃
  rw [expIdentity_24, expIdentity_24, e]

theorem integralEqPow_3 (p q r : ℝ) : ∫ z, z.1 ^ 2 ∂measureInProof_5 p q r = p ^ 2 := by
  have h := integralEqGaussianReal p 0 0 (f := fun z => (z.1 - z.2) ^ 2) (by fun_prop)
  rw [integralEqPow] at h
  simpa [integralEqGaussianReal p q r (f := fun z => z.1 ^ 2) (by fun_prop)] using h.symm

theorem integralEqPow_2 (p q r : ℝ) :
    ∫ z, z.2 ^ 2 ∂measureInProof_5 p q r = q ^ 2 + r ^ 2 := by
  have h := integralEqGaussianReal 0 q r (f := fun z => (z.1 - z.2) ^ 2) (by fun_prop)
  rw [integralEqPow] at h
  simpa [integralEqGaussianReal p q r (f := fun z => z.2 ^ 2) (by fun_prop), ← neg_add_rev, neg_sq]
    using h.symm

theorem L2Filtration.powEqMatrix_3 {L : Type*} [CompleteRankLattice L] {x y : L2Filtration L} {p q r : ℝ}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = bivariateGaussianTail p q r a b) :
    radius x ^ 2 = p ^ 2 ∧ conePairing x y = p * q ∧ radius y ^ 2 = q ^ 2 + r ^ 2 := by
  have hPowEqMatrix := measureIdentity x y fun a b => (realIdentity_2 p q r a b).trans (h a b).symm
  have hx : radius x ^ 2 = p ^ 2 := by
    rw [powEqIntegral, ← map_fst_jointRankMeasure x y, integral_map (by fun_prop) (by fun_prop), hPowEqMatrix,
      integralEqPow_3]
  have hy : radius y ^ 2 = q ^ 2 + r ^ 2 := by
    rw [powEqIntegral, ← map_snd_jointRankMeasure x y, integral_map (by fun_prop) (by fun_prop), hPowEqMatrix,
      integralEqPow_2]
  refine ⟨hx, ?_, hy⟩
  rw [RadialMetricAction.conePairing, hx, hy, dist_sq_eq_integral_sq_sub, hPowEqMatrix, integralEqPow]
  ring

end ArithmeticProofFramework
