import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.SubmatrixDet
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.SpaceEqSubmatrixDet

noncomputable section

open Matrix

namespace Arithmetic.Hyperbolic.Log.MetricBallTheory.CardConditionCondition.QuotKerEquivRangeSymmApplyImageTheory_2

open Arithmetic.Hyperbolic
open Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.VecMulVecStarTheory
open Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.ConjTransposeVecMulVecTraceVecMulTheory

private theorem spaceEqSum {N P R : ℕ} {s : Fin R → Space N} {w : Fin R → Space P}
    (hkerImpl : ∀ d : Space R, ∑ i, d i • w i = 0 → ∑ i, d i • s i = 0) :
    ∃ G : Space P →ₗ[ℂ] Space N, ∀ d : Space R, G (∑ i, d i • w i) = ∑ i, d i • s i := by
  set W := Fintype.linearCombination ℂ w with hW
  set F := Fintype.linearCombination ℂ s with hF
  have hle : LinearMap.ker W ≤ LinearMap.ker F := fun d hd => by
    simp only [LinearMap.mem_ker, hW, hF, Fintype.linearCombination_apply] at hd ⊢
    exact hkerImpl d hd
  obtain ⟨G, hG⟩ := LinearMap.exists_extend ((LinearMap.ker W).liftQ F hle ∘ₗ W.quotKerEquivRange.symm.toLinearMap)
  refine ⟨G, fun d => ?_⟩
  have h1 := LinearMap.congr_fun hG ⟨W d, LinearMap.mem_range_self W d⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply] at h1
  simpa only [hW, hF, Fintype.linearCombination_apply] using h1

private theorem distBoundIdentity_24 {N P : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin P) ℂ) (v : Space P) : distBound_4 (Gᴴ * H * G) v = distBound_4 H (G *ᵥ v) := by
  unfold distBound_4
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

private theorem matrixIdentity_1002 {N P R : ℕ} (G : Matrix (Fin N) (Fin P) ℂ) (w : Fin R → Space P)
    (h : Matrix (Fin R) (Fin R) ℂ) : G * matrixInProof_205 w h * Gᴴ = matrixInProof_205 (fun i => G *ᵥ w i) h := by
  unfold matrixInProof_205
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

theorem distBoundEqMatrix_2 {N P R n : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    {h : Matrix (Fin R) (Fin R) ℂ} {u : Space P} {s : Fin R → Space N} {w : Fin R → Space P}
    {c : Fin n → Space R} (hu : detIdentity u = 1) (hH : H.IsHermitian) (hh : h.IsHermitian)
    (hkerImpl : ∀ d : Space R, ∑ i, d i • w i = 0 → ∑ i, d i • s i = 0)
    (hu0 : ∃ d : Space R, ∑ i, d i • w i = u ∧ H *ᵥ ∑ i, d i • s i = 0)
    (hb : ∀ ξ : Space P, ξ ⬝ᵥ u = 0 → detIdentity (fun j => ξ ⬝ᵥ ∑ i, c j i • w i) = distBound_4 h fun i => ξ ⬝ᵥ w i) :
    ∑ j, distBound_4 H (∑ i, c j i • s i) = (H * matrixInProof_205 s h).trace.re := by
  classical
  obtain ⟨G, hG⟩ := spaceEqSum hkerImpl
  set subalgebraInProof_8 := LinearMap.toMatrix' G with monicInProof_33
  have hEqInProof_36 : ∀ v, subalgebraInProof_8 *ᵥ v = G v := fun v => LinearMap.toMatrix'_mulVec G v
  have submoduleInProof_679 : ∀ i, subalgebraInProof_8 *ᵥ w i = s i := fun i => by
    have := hG (Pi.single i 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    rw [hEqInProof_36, this]
  obtain ⟨d, hdu, isIntegralInProof_187⟩ := hu0
  have hHImpl : (subalgebraInProof_8ᴴ * H * subalgebraInProof_8).IsHermitian := isHermitian_conjTranspose_mul_mul subalgebraInProof_8 hH
  have hSubalgebraIdentity_78 : (subalgebraInProof_8ᴴ * H * subalgebraInProof_8) *ᵥ u = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hEqInProof_36, ← hdu, hG, isIntegralInProof_187, Matrix.mulVec_zero]
  have key := distBoundEqMatrix hu hHImpl hSubalgebraIdentity_78 hh hb
  have hL : ∀ j, distBound_4 (subalgebraInProof_8ᴴ * H * subalgebraInProof_8) (∑ i, c j i • w i) = distBound_4 H (∑ i, c j i • s i) := fun j => by
    rw [distBoundIdentity_24, hEqInProof_36, hG]
  simp only [hL] at key
  rw [key, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    matrixIdentity_1002]
  simp only [submoduleInProof_679]

end Arithmetic.Hyperbolic.Log.MetricBallTheory.CardConditionCondition.QuotKerEquivRangeSymmApplyImageTheory_2
