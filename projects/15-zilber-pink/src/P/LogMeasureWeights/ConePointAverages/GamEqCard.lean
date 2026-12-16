module
public import P.ResidueConePoints.ProfileLinks.PowLeRange
public import P.LogMeasureWeights.WeightFamilyBounds.CardLeMatrix2
public import P.PrimeDigitModels.StableGLModPrimePower.SubmoduleMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

theorem gamEqCard (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : OnePoint (ZMod p)) :
    fibZMod p N (fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) s =
      (N.card : ℝ≥0) • labSpanRange S n (gam_5 U m (N.card : ℝ≥0)⁻¹) (gam_4 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := by
  have h3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hε2 : (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [← two_mul, mul_inv_le_iff₀ (by linarith)]
    linarith
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := le_tsub_of_add_le_left hε2
  have hSubMemPow : (N.card : ℝ≥0)⁻¹ ≤ 1 := le_trans le_self_add hε2
  apply IncludeFinTwoArrowEquivTheory.uEqW
  · rw [gamEqMeasurePrime S hW hU hUI hm hε hE]
    refine (gamLeCard S hW hU hUI hm hk hE s).trans (le_of_eq ?_)
    rw [NNReal.coe_sub hSubMemPow]
    push_cast
    field_simp
    ring
  · exact cardLeMatrix_2 S hW hU hUI hm hk hE s

end ZeroFreeHalfPlane.Cone
