module
public import P.LogMeasureWeights.ConePointAverages.MatrixLeSubmonoidEnd
public import P.LogMeasureWeights.ConePointAverages.SubmonoidEndBound2
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition
public import P.LogMeasureWeights.ConePointAverages.MatrixEqRange
public import P.LogMeasureWeights.ConePointAverages.GamLeMatrix
public import P.LogMeasureWeights.ConePointAverages.MeasurePrimeLeSubmonoidEnd

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms
open ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

theorem measurePrimeLeSubmonoidEnd (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {lo hi : ℝ} (hlo : 0 < lo)
    (hUSubsetIcc : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂))
    {v : OnePoint (ZMod p)} (hvImpl : v ∉ N) {L L' : MixedSampleSpace → ZMod (p ^ n)} (hF : MatrixCondition_2 E₁ E₂ v L L') {r : ℝ → ℝ≥0} (hr : Measurable r) (depGt_2 : ∃ B : ℝ≥0, ∀ μ, r μ ≤ B) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) (htrImpl : ∀ μ ∈ U, t ≤ r μ) :
    m * weightInner p (ZeroFreeHalfPlane.aevalEqRange p r) (gam U) + t * weightMass p (gam U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (spanRange S n (coneInProof_2 n r) L) (cardGam S n N U m E₁ E₂) := by
  exact measurePrimeLeSubmonoidEnd_4 S hW hU hUI hlo hUSubsetIcc hm hk hE hvImpl hF hr depGt_2 ht htrImpl

theorem gamLeSubmonoidEnd_2 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {lo hi : ℝ} (hlo : 0 < lo)
    (hUSubsetIcc : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂))
    {v : OnePoint (ZMod p)} (hvImpl : v ∉ N) {L L' : MixedSampleSpace → ZMod (p ^ n)} (hF : MatrixCondition_2 E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (hac : ∀ i, ∀ μ ∈ windowRange p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (hToNNRealLeSub : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    cardEqT p n a (coneInProof_2 m (gam U)) + cardEqT p n c (coneInProof_2 (m + 1) (gam U)) +
        θ * weightInner p (gam U) (gam U) * (1 - (2 * n + 2) * (N.card : ℝ)⁻¹) ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (spanRange S n a L ⊞₂ spanRange S n c L') (cardGam S n N U m E₁ E₂) := by
  classical
  set ξ := cardGam S n N U m E₁ E₂ with intermediateFieldMemAdjoinSimple_2
  set κ := weightInner p (gam U) (gam U) with hLogIdentity_6
  set Φ := fun w => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w with depInProof_147
  set u := labSpanRange S n (gam_5 U m (N.card : ℝ≥0)⁻¹) (gam_4 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with hudef
  set sumMemSubmodule_2 := spanRange S n (fun i μ => a i μ - θ * coneInProof_2 (m + 1) (gam U) i μ) L ⊞₂
    spanRange S n (fun i μ => c i μ - θ * coneInProof_2 m (gam U) i μ) L' with hDep_9
  set G := cardEqT p n a (coneInProof_2 m (gam U)) + cardEqT p n c (coneInProof_2 (m + 1) (gam U)) with hGdef
  have hNpos : 0 < N.card := by omega
  have inlInr : (0 : ℝ) < N.card := by exact_mod_cast hNpos
  have hε0 : (0 : ℝ) < (N.card : ℝ)⁻¹ := inv_pos.mpr inlInr
  have hSubMemPow : (N.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hValueNonneg_22 : 0 ≤ κ := by
    rw [hLogIdentity_6]
    exact integral_nonneg fun μ => by positivity
  have hsplit := measurableConditionEqMin S hW hU hUI hm hk hE hF ha hc hac hθ hToNNRealLeSub
  have prodMulDistribHprod := submonoidEnd.addBound_8 (ξ := ξ) (s := onePointEmbedding (K := PrimeFieldClosure p) p v) (z := θ • Φ v) (z' := sumMemSubmodule_2)
  have hlip := submonoidEnd.subLeDist (ξ := ξ) (s := onePointEmbedding (K := PrimeFieldClosure p) p v) (z := θ • u) (z' := θ • Φ v)
  have hSLeUniv := cardGamLeSubmonoidEnd S hW hU hUI hm hk hE hvImpl θ hθ
  have hgen := cardLeMatrix S hW hU hUI hm hk hE sumMemSubmodule_2
  have sqrtLog_7 := powEqCard_2 S hW hU hUI hm hk hE
  have hRoundEqAbsNonneg := distLeCard_12 S hW hU hUI hm hk hE v
  have hdist : dist (θ • u) (θ • Φ v) ≤ θ * (2 * (N.card : ℝ)⁻¹ * √κ) := by
    rw [RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left hRoundEqAbsNonneg θ.2
  have hsum : (N.card : ℝ) * (G - 2 * θ * m * κ) ≤ ∑ w ∈ N, conePairing sumMemSubmodule_2 (Φ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => conePairing sumMemSubmodule_2 (Φ w)) (G - 2 * θ * m * κ)
      (fun w hw => gamLeMatrix S hW hU hUI hm hk hE hF ha hc hac hθ hToNNRealLeSub (fun h => hvImpl (h ▸ hw)))
    simpa [nsmul_eq_mul] using h
  have hgen' : G - 2 * θ * m * κ ≤ conePairing (submonoidEnd.coeffEqSupport _ sumMemSubmodule_2) ξ := by
    have : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * (G - 2 * θ * m * κ)) ≤ (N.card : ℝ)⁻¹ * ∑ w ∈ N, conePairing sumMemSubmodule_2 (Φ w) :=
      mul_le_mul_of_nonneg_left hsum hε0.le
    rw [← mul_assoc, inv_mul_cancel₀ inlInr.ne', one_mul] at this
    exact this.trans hgen
  set r := radius ξ with maxInProof_116
  have hr0 : 0 ≤ r := dist_nonneg
  set s := √κ with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = κ := Real.sq_sqrt hValueNonneg_22
  have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  set ε := (N.card : ℝ)⁻¹ with univErase_21
  have hX : (2 * m + 1 - 2 * ε + 2 * ε ^ 2) ≤ ((n : ℝ) + ε) ^ 2 := by nlinarith
  have hr : r ≤ ((n : ℝ) + ε) * s := by
    have h2 : r ^ 2 ≤ (((n : ℝ) + ε) * s) ^ 2 := by
      rw [sqrtLog_7, mul_pow, hss]
      exact mul_le_mul_of_nonneg_right hX hValueNonneg_22
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq hr0, Real.sqrt_sq (mul_nonneg (by positivity) hs0)] at h3
  have hValuePos_26 : (0 : ℝ) ≤ θ := θ.2
  have hmainImpl : G + θ * κ * (1 - (2 * n + 2) * ε) ≤
      θ * r ^ 2 - θ * (2 * ε * s) * r + (G - 2 * θ * m * κ) := by
    rw [sqrtLog_7]
    have key : (θ : ℝ) * (2 * ε * s) * (((n : ℝ) + ε) * s) = θ * κ * (2 * ε * n + 2 * ε ^ 2) := by
      rw [← hss]; ring
    have : θ * (2 * ε * s) * r ≤ θ * (2 * ε * s) * (((n : ℝ) + ε) * s) :=
      mul_le_mul_of_nonneg_left hr (mul_nonneg hValuePos_26 (mul_nonneg (mul_nonneg (by norm_num) hε0.le) hs0))
    linarith [key, this]
  rw [hsplit]
  have hdr := mul_le_mul_of_nonneg_right hdist hr0
  linarith [prodMulDistribHprod, hlip, hSLeUniv, hgen', hmainImpl, hdr]

end ZeroFreeHalfPlane.Cone
