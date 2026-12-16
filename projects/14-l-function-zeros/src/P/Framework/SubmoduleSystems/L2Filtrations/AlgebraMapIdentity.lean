module
public import P.Framework.PointHyperplaneModels.SL2Representations.StepHz
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.AnalyticAtIdentity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.OnePointHzTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem matrixNeZero_3 (s : OnePoint K) : (toZeroMatrix s).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero

theorem smulIdentity_3 (c : TopIntSmulSubData M) (n : ℕ) : (c.smul n).z = (n : ℝ≥0) • c.z := rfl
theorem smulIdentity_2 (c : TopIntSmulSubData M) (n : ℕ) : (c.smul n).z' = (n : ℝ≥0) • c.z' := rfl

theorem natAbsIdentity_9 {n : ℕ} (hn : n ≠ 0) (x : M.F) (a : ℝ) :
    (n : ℝ≥0) • x.shift a = ((n : ℝ≥0) • x).shift (n * a) := by
  have h0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
  have h1 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  ext b
  rw [L2Filtration.stepBoundInProof h0, L2Filtration.natAbsEqStep, L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof h0]
  push_cast
  field_simp

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) {c c' : TopIntSmulSubData M}
include hg

theorem oneSmulHzEq (hz : c'.z = c.z) (hz' : c'.z' = c.z') : 𝔟.subInProof_12 g c' = 𝔟.subInProof_12 g c :=
  SaturatedFamily.submonoidEndIsomorphicEq hg 𝔟 c hg (a := 1) (one_smul _ _).symm c' 0 (by simp [hz]) (by simp [hz'])

omit hg in
theorem algebraMapIdentity_29 [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) (c : TopIntSmulSubData M) :
    (𝔟.algebraMapInProof_7 γ).subInProof_12 (toZeroMatrix s) c = 𝔟.subInProof_12 (toZeroMatrix (γ • s)) c := by
  have hValueNonneg_24 := (γ.isUnit.map Matrix.detMonoidHom).ne_zero
  have hγ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by rwa [← Matrix.det_fin_two]
  have h1 : -(γ 1 0 * γ 0 1) + γ 0 0 * γ 1 1 ≠ 0 := by rwa [neg_add_eq_sub, mul_comm (γ 1 0)]
  have h2 : -(γ 1 0 * γ 0 1) + γ 1 1 * γ 0 0 ≠ 0 := by
    rwa [neg_add_eq_sub, mul_comm (γ 1 0), mul_comm (γ 1 1)]
  obtain ⟨a, ha⟩ : ∃ a : K,
      toZeroMatrix s 0 = a • (toZeroMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 := by
    cases s with
    | infty =>
      rw [OnePoint.smul_infty_eq_ite]
      by_cases h : γ 1 0 = 0
      · have : γ 1 1 ≠ 0 := fun h' => hγ (by simp [h, h'])
        refine ⟨(γ 1 1)⁻¹, ?_⟩
        ext j
        fin_cases j <;> simp [toZeroMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h, this]
      · refine ⟨-γ 1 0 / (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0), ?_⟩
        ext j
        fin_cases j <;> simp [toZeroMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h] <;>
          field_simp
        linear_combination -(mul_inv_cancel₀ h1)
    | coe k =>
      rw [OnePoint.smul_some_eq_ite]
      by_cases h : γ 1 0 * k + γ 1 1 = 0
      · have ht : γ 1 1 = -(γ 1 0 * k) := by linear_combination h
        have : γ 1 0 ≠ 0 := fun h' => hγ (by simp [ht, h'])
        refine ⟨(γ 1 0)⁻¹, ?_⟩
        ext j
        fin_cases j <;> simp [toZeroMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two, ht, this]
      · have hk : k * γ 1 0 + γ 1 1 ≠ 0 := by rwa [mul_comm]
        refine ⟨(γ 1 0 * k + γ 1 1) / (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0), ?_⟩
        ext j
        fin_cases j <;> simp [toZeroMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h] <;>
          field_simp
        exacts [by linear_combination -(mul_inv_cancel₀ h2), by linear_combination k * mul_inv_cancel₀ h2]
  rw [← SaturatedFamily.algebraMapIdentity_29 (matrixNeZero_3 (γ • s)) 𝔟 c γ]
  exact SaturatedFamily.submonoidEndIsomorphicEq (by rw [Matrix.det_mul]; exact mul_ne_zero (matrixNeZero_3 _) hValueNonneg_24) _ c (matrixNeZero_3 s) ha c 0
    (by simp) (by simp)

end BinaryForms.OnePointHzTheory
end ArithmeticProofFramework
