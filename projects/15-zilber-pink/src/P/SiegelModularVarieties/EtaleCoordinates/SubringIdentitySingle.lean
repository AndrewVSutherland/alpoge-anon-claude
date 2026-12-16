import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.ConstantZero2

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelModularVarieties.SequenceOfBlowupsCondition

private theorem derivIdentity_20 {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
    (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) (hc : AnalyticOnNhdMatrixCondition ℂ c D)
    (hdetImpl : ∀ w ∈ D, (c w).det ≠ 0) (a : ℂ → d → ℂ) (u : ℂ) (ha : AnalyticAt ℂ a u)
    (hu : a u ∈ D) :
    matrixInProof_35 ℂ (fun t => c (a t)) u 1 = (∑ i, deriv (fun t => a t i) u • subringIdentity c i (a u)) * c (a u) := by
  have hinv : (c (a u))⁻¹ * c (a u) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdetImpl _ hu))
  have hrhs : (∑ i, deriv (fun t => a t i) u • subringIdentity c i (a u)) * c (a u)
      = ∑ i, deriv (fun t => a t i) u • matrixInProof_35 ℂ c (a u) (Pi.single i 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [subringIdentity, smul_mul_assoc, mul_assoc, hinv, mul_one]
  rw [hrhs]
  have hda : DifferentiableAt ℂ a u := ha.differentiableAt
  have hvImpl : fderiv ℂ a u 1 = ∑ i, deriv (fun t => a t i) u • (Pi.single i 1 : d → ℂ) := by
    rw [fderiv_apply_one_eq_deriv]
    ext k
    rw [deriv_pi (fun i => differentiableAt_pi.1 hda i)]
    simp [Finset.sum_apply, Pi.single_apply]
  ext p q
  have hg : DifferentiableAt ℂ (fun y => c y p q) (a u) := (hc p q (a u) hu).differentiableAt
  have hcomp : (fun y => c (a y) p q) = (fun y => c y p q) ∘ a := rfl
  simp only [matrixInProof_35, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hcomp, fderiv_comp u hg hda, ContinuousLinearMap.comp_apply, hvImpl, map_sum]
  simp [map_smul]

theorem subringIdentitySingle : MatrixCondition_31 := by
  intro extInProof hU2Impl d n _ _ _ _ c D _ hc hdetImpl
  obtain ⟨h1, h2, h3⟩ := extInProof ℂ (d → ℂ) D
  have hom : ∀ i, subringIdentity c i = fun w => matrixInProof_35 ℂ c w (Pi.single i 1) * (c w)⁻¹ := fun _ => rfl
  have hDerivInProof_10 : AnalyticOnNhdMatrixCondition ℂ (fun w => (c w)⁻¹) D := (h3 n c hc).2.2 hdetImpl
  refine ⟨fun i => ?_, fun w hw i j => ?_, fun a u ha hu => derivIdentity_20 c D hc hdetImpl a u ha hu⟩
  · rw [hom]
    exact (h1 n n n _ _ (h2 n n c hc (Pi.single i 1)).1 hDerivInProof_10).1
  · have algebraMapInProof_149 : AnalyticOnNhdMatrixCondition ℂ c {w} := fun p q x hx => by
      rw [Set.mem_singleton_iff.1 hx]
      exact hc p q w hw
    have key : ∀ k l : d, matrixInProof_35 ℂ (subringIdentity c l) w (Pi.single k 1) =
        matrixInProof_35 ℂ (fun y => matrixInProof_35 ℂ c y (Pi.single l 1)) w (Pi.single k 1) * (c w)⁻¹ -
          subringIdentity c l w * subringIdentity c k w := by
      intro k l
      rw [hom l, (h1 n n n _ _ (h2 n n c hc (Pi.single l 1)).1 hDerivInProof_10).2 w hw (Pi.single k 1),
        (hU2Impl ℂ (d → ℂ) n c w (Pi.single k 1) algebraMapInProof_149 (hdetImpl w hw)).1]
      simp only [subringIdentity]
      noncomm_ring
    rw [key i j, key j i, (h2 n n c hc (Pi.single j 1)).2 w hw (Pi.single i 1)]
    noncomm_ring

end SiegelModularVarieties.SequenceOfBlowupsCondition
