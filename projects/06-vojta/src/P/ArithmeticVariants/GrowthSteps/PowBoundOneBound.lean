import P.ArithmeticVariants.GrowthSteps.ClsPrimesCondition

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_4
open Arithmetic.V.GrowthSteps
open Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3 (powBoundInProof_342 powBoundInProof_7)

namespace ArithmeticVariantsCondition_85

theorem oneBound_215 (M g : ℕ) : 1 ≤ PolynomialElimination.arithmeticInProof_13 M g := by
  unfold PolynomialElimination.arithmeticInProof_13
  exact Nat.one_le_pow _ _ (by omega)

theorem submoduleCompletionNonneg (P E submoduleCompletion H e₀ S : ℝ) (hP : 1 ≤ P) (hE : 1 ≤ E) (hH : 1 ≤ H) (he₀ : 0 ≤ e₀)
    (hS : 0 ≤ S) (hSLeSubmoduleCompletion : S ≤ submoduleCompletion * (submoduleCompletion * H)) :
    0 ≤ P * (E * (1 + S) + e₀) ∧ P * (E * (1 + S) + e₀) ≤ P * E * (1 + submoduleCompletion ^ 2) * (H + e₀) := by
  have hpreimageSub : 1 ≤ P * E := one_le_mul_of_one_le_of_one_le hP hE
  have hS' : 1 + S ≤ (1 + submoduleCompletion ^ 2) * H := by nlinarith
  have hG2Impl : 1 ≤ 1 + submoduleCompletion ^ 2 := by nlinarith
  refine ⟨by positivity, ?_⟩
  have h1 : P * E * (1 + S) ≤ P * E * ((1 + submoduleCompletion ^ 2) * H) :=
    mul_le_mul_of_nonneg_left hS' (by linarith)
  have h2 : P * e₀ ≤ P * E * (1 + submoduleCompletion ^ 2) * e₀ := by
    have : P ≤ P * E * (1 + submoduleCompletion ^ 2) := by nlinarith
    exact mul_le_mul_of_nonneg_right this he₀
  nlinarith

end ArithmeticVariantsCondition_85

open ArithmeticVariantsCondition_85 in
theorem powBoundOneBound_4 : ArithmeticVariantsCondition_85 := by
  intro a G G' h g m r s H e₀ S hs ha hH he₀ hS hSLeSubmoduleCompletion
  have hK : G g * (1 + (arithmeticVariants_17 G g m r s + 2) ^ 6 *
      PolynomialElimination.arithmeticInProof_13 (G (G (G g))) (G (G (G g))) ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g :=
    powBoundInProof_342 h g m r s hs ha
  have triMapIntCastEq := oneBound_215 (G (G (G g))) (G (G (G g)))
  have hFInProof : (1000 : ℝ) ≤ G g := by exact_mod_cast powBoundInProof_7 h.1 g
  set N := arithmeticVariants_17 G g m r s
  set eSImpl := PolynomialElimination.arithmeticInProof_13 (G (G (G g))) (G (G (G g)))
  set K : ℕ := (N + 2) ^ 6 * eSImpl ^ 3 * (1 + G g ^ 2) with derivInProof_4
  have hKr : (G g : ℝ) * (1 + K) ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast hK
  have hT : arithmeticVariants_16 G g m r s S e₀ = ((N : ℝ) + 2) ^ 6 * ((eSImpl : ℝ) ^ 3 * (1 + S) + e₀) := rfl
  obtain ⟨hT0Impl, hTK⟩ := submoduleCompletionNonneg (((N : ℝ) + 2) ^ 6) ((eSImpl : ℝ) ^ 3) (G g) H e₀ S
    (one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))
    (one_le_pow₀ (by exact_mod_cast triMapIntCastEq)) hH he₀ hS hSLeSubmoduleCompletion
  have hzeroZMOD : ((N : ℝ) + 2) ^ 6 * (eSImpl : ℝ) ^ 3 * (1 + (G g : ℝ) ^ 2) = K := by rw [derivInProof_4]; push_cast; ring
  rw [hzeroZMOD, ← hT] at hTK
  rw [← hT] at hT0Impl
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hHe : 0 ≤ H + e₀ := by linarith
  have hB : (G g : ℝ) * (1 + K) * (H + e₀) ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) :=
    mul_le_mul_of_nonneg_right hKr hHe
  refine ⟨?_, ?_, ?_⟩
  · have : (K : ℝ) * (H + e₀) ≤ G g * (1 + K) * (H + e₀) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hHe
    linarith
  · rw [abs_of_nonneg hT0Impl]
    calc (G g : ℝ) * (H + arithmeticVariants_16 G g m r s S e₀) ≤ G g * (H + K * (H + e₀)) := by gcongr
      _ ≤ G g * (1 + K) * (H + e₀) := by nlinarith
      _ ≤ _ := hB
  · have : (G g : ℝ) * H ≤ G g * (1 + K) * (H + e₀) := by nlinarith
    linarith

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_4
