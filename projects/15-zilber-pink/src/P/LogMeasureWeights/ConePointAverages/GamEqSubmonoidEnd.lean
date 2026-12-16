module
public import P.LogMeasureWeights.ConePointAverages.GamEqCard
public import P.LogMeasureWeights.ConePointAverages.CardIdentity
public import P.LogMeasureWeights.ConePointApproximation.MeasurableCondition
public import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.MeasurableSetLeTsubOfAddLeRightTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ} {N : Finset (OnePoint (ZMod p))}

theorem cardEqOne_2 (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ * N.card = 1 :=
  inv_mul_cancel₀ (by exact_mod_cast (show N.card ≠ 0 by omega))

theorem cardLeOne_2 (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ ≤ 1 := by
  have h1 : (1 : ℝ≥0) ≤ N.card := by exact_mod_cast (show 1 ≤ N.card by omega)
  calc (N.card : ℝ≥0)⁻¹ = (N.card : ℝ≥0)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (N.card : ℝ≥0)⁻¹ * N.card := by gcongr
    _ = 1 := cardEqOne_2 hk

theorem cardBound_83 (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
  have h3 : (3 : ℝ≥0) ≤ N.card := by exact_mod_cast hk
  have h : (N.card : ℝ≥0)⁻¹ * 3 ≤ 1 := by
    calc (N.card : ℝ≥0)⁻¹ * 3 ≤ (N.card : ℝ≥0)⁻¹ * N.card := by gcongr
      _ = 1 := cardEqOne_2 hk
  apply le_tsub_of_add_le_right
  calc (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ (N.card : ℝ≥0)⁻¹ * 3 := by
        rw [mul_comm, show (3 : ℝ≥0) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
        exact le_add_of_nonneg_right zero_le'
    _ ≤ 1 := h

theorem powBoundInProof_190 {m : ℕ} {f g : ℕ → ℝ → ℝ≥0} {x₀ x₁ y₀ y₁ : ℝ≥0}
    (hf : ∀ i, f i = (if i < m then x₀ else if i = m then x₁ else 0 : ℝ≥0) • gam U)
    (hg : ∀ i, g i = (if i < m then y₀ else if i = m then y₁ else 0 : ℝ≥0) • gam U) (h₀ : x₀ ≤ y₀) (h₁ : x₁ ≤ y₁) :
    ∀ i μ, f i μ ≤ g i μ := by
  intro i μ
  rw [hf, hg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  split_ifs
  · exact h₀
  · exact h₁
  · exact le_rfl

variable {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n m : ℕ} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

theorem matrixEqCard_11 (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) :
    conePairing (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v)
             (labSpanRange S n (gam_5 U m (N.card : ℝ≥0)⁻¹) (gam_4 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) =
      (2 * m + 1 - (N.card : ℝ)⁻¹) * weightInner p (gam U) (gam U) := by
  have hSubMemPow := cardLeOne_2 hk
  have hb := measurableCondition_14 hU hUI hm 1 le_rfl (gamIdentity_12 (U := U) m)
  have he := measurableCondition_14 hU hUI hm 0 (zero_le') (gamIdentity_8 (U := U) m)
  have hB := measurableCondition_14 hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (gamIdentity_13 (U := U) m _)
  have hEImpl := measurableCondition_14 hU hUI hm (N.card : ℝ≥0)⁻¹ hSubMemPow (gamIdentity_11 (U := U) m _)
  have h1 := powBoundInProof_190 (gamIdentity_8 (U := U) m) (gamIdentity_12 (U := U) m) le_rfl (zero_le')
  have h2 := powBoundInProof_190 (gamIdentity_11 (U := U) m (N.card : ℝ≥0)⁻¹) (gamIdentity_13 (U := U) m _) le_rfl (cardBound_83 hk)
  rw [matrixEqAdd_2 S hb hB he hEImpl (fun i μ _ => h1 i μ) (fun i μ _ => h2 i μ) hE,
    rangeIdentity_25 hUI n _ _ (gamIdentity_12 m) (gamIdentity_13 m _), rangeIdentity_25 hUI n _ _ (gamIdentity_8 m) (gamIdentity_11 m _),
    rangeEqAdd_3 hm, rangeEqAdd_3 hm, NNReal.coe_sub hSubMemPow]
  push_cast
  ring

theorem cardIdentity_48 (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : OnePoint (ZMod p)) :
    radius (labSpanRange S n (gam_5 U m (N.card : ℝ≥0)⁻¹) (gam_4 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ^ 2 =
      (2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * weightInner p (gam U) (gam U) := by
  have hSubMemPow := cardLeOne_2 hk
  have hB := measurableCondition_14 hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (gamIdentity_13 (U := U) m _)
  have hEImpl := measurableCondition_14 hU hUI hm (N.card : ℝ≥0)⁻¹ hSubMemPow (gamIdentity_11 (U := U) m _)
  have h2 := powBoundInProof_190 (gamIdentity_11 (U := U) m (N.card : ℝ≥0)⁻¹) (gamIdentity_13 (U := U) m _) le_rfl (cardBound_83 hk)
  rw [← matrixEqPow, matrixEqAdd_2 S hB hB hEImpl hEImpl (fun i μ _ => h2 i μ) (fun i μ _ => h2 i μ) hE,
    rangeIdentity_25 hUI n _ _ (gamIdentity_13 m _) (gamIdentity_13 m _), rangeIdentity_25 hUI n _ _ (gamIdentity_11 m _) (gamIdentity_11 m _),
    rangeEqAdd_3 hm, rangeEqAdd_3 hm, NNReal.coe_sub hSubMemPow]
  push_cast
  ring

theorem gamGt_6 (hW : IooCondition) (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) :
    (subfieldInvFun N fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v).ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p v) = (N.card : ℝ≥0) • labSpanRange S n (gam_5 U m (N.card : ℝ≥0)⁻¹) (gam_4 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v := by
  rw [subfieldSubmoduleIdentity, gamEqCard S hW hU hUI hm hk hE v]

theorem gamEqCard_2 (hW : IooCondition) (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) :
    radius (subfieldInvFun N fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) ^ 2 = (N.card : ℝ) ^ 2 *
      ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * weightInner p (gam U) (gam U)) := by
  rw [← submonoidEnd.matrixIdentityMatrixEq _ (onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))), gamGt_6 S hW hU hUI hm hk hE,
    valuationIdentity_3, mul_pow, cardIdentity_48 S hU hUI hm hk hE]
  push_cast
  ring

theorem submonoidEnd_8 (hW : IooCondition) (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) :
    submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) (subfieldInvFun N fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) ≤
      (N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * weightInner p (gam U) (gam U)) := by
  refine (submonoidEnd.matrixBound_3 _ _ _).trans (le_of_eq ?_)
  rw [gamGt_6 S hW hU hUI hm hk hE, matrixIdentity_2, matrixEqCard_11 S hU hUI hm hk hE]
  push_cast
  ring

theorem gamEqSubmonoidEnd :
    (subfieldInvFun N fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v).ringHomEqSupport = ∑ v ∈ N, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) (subfieldInvFun N fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) - radius (subfieldInvFun N fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) ^ 2 := by
  have h := (submonoidEnd_4 N fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v).eq
  unfold submonoidEnd.TotalDegreeTopCondition at h
  rw [Finset.sum_map] at h
  simp only [OnePointMeasurableRealToNNRealTheory.invFunEqU] at h
  linarith

end ZeroFreeHalfPlane.Cone.MeasurableSetLeTsubOfAddLeRightTheory
