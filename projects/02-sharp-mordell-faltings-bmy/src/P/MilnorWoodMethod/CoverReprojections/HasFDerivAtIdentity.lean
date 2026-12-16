import P.MilnorWoodMethod.CoverReprojections.ArithmeticCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis.TopologicalSpaceMetricTheory
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f : Fin n → X → ℂ} {h : X → ℂ}

theorem detGt_6 {A : X → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, U.MvPolynomialEvalCondition_3 fun x => A x i j) :
    U.MvPolynomialEvalCondition_3 fun x => (A x).det := by
  simp only [Matrix.det_apply']
  exact sumGt_8 fun s _ => mulGt_5 (cGt_2 _) (prodGt_33 fun i _ => hA _ _)

theorem detEqMatrix_16 (A : Space n →L[ℂ] Space n) : A.det = (Matrix.of fun i j => A (Pi.single j 1) i).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  congr 1

private theorem hasFDerivAtGtFderiv_4 {u v : Space n → ℂ} {ξ : Space n} (hu : DifferentiableAt ℂ u ξ)
    (hvImpl : DifferentiableAt ℂ v ξ) (h₀ : v ξ ≠ 0) : HasFDerivAt (fun ζ => u ζ / v ζ)
      ((v ξ)⁻¹ ^ 2 • (v ξ • fderiv ℂ u ξ - u ξ • fderiv ℂ v ξ)) ξ := by
  have h := hu.hasFDerivAt.mul ((hasDerivAt_inv h₀).comp_hasFDerivAt ξ hvImpl.hasFDerivAt)
  simp only [div_eq_mul_inv]
  refine HasFDerivAt.congr_fderiv h (ContinuousLinearMap.ext fun w => ?_)
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, Function.comp_apply]
  field_simp
  ring

theorem hasFDerivAtIdentity_3 (pa : TopologicalSpaceFderivCondition) (hU : U.MvPolynomialEvalCondition) (hf : ∀ i, U.MvPolynomialEvalCondition_3 (f i)) (hh : U.MvPolynomialEvalCondition_3 h) :
    ∃ K, U.MvPolynomialEvalCondition_3 K ∧ ∀ O σ, U.IsOpenDifferentiableOnCondition O σ → ∀ ξ ∈ O, h (σ ξ) ≠ 0 →
      (fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ).det = K (σ ξ) * (h (σ ξ))⁻¹ ^ (2 * n) := by
  choose D hD hD' using fun i => pa n X U (f i) hU (hf i)
  obtain ⟨E, hE, hEImpl⟩ := pa n X U h hU hh
  refine ⟨fun x => (Matrix.of fun i j => h x * D i j x - f i x * E j x).det,
    detGt_6 fun i j => subGt_13 (mulGt_5 hh (hD i j)) (mulGt_5 (hf i) (hE j)),
    fun O σ hσ ξ hξ h₀ => ?_⟩
  have hO := hσ.1.mem_nhds hξ
  have hd := hasFDerivAt_pi.2 fun i => hasFDerivAtGtFderiv_4 (((hf i).1 O σ hσ).differentiableAt hO)
    ((hh.1 O σ hσ).differentiableAt hO) h₀
  have e : (Matrix.of fun i j => fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ (Pi.single j 1) i) =
      (h (σ ξ))⁻¹ ^ 2 • Matrix.of fun i j => h (σ ξ) * D i j (σ ξ) - f i (σ ξ) * E j (σ ξ) := by
    ext i j
    rw [show fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ = _ from hd.fderiv]
    simp [hD' i O σ hσ ξ hξ j, hEImpl O σ hσ ξ hξ j]
  rw [detEqMatrix_16, e, Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm]

end Arithmetic.MilnorWood.BranchedCoverAnalysis.TopologicalSpaceMetricTheory
