module
public import P.LogMeasureWeights.ConePointAverages.MatrixLeSubmonoidEnd
public import P.LogMeasureWeights.ConePointAverages.SubmoduleMatrix
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Frame
public import P.LogMeasureWeights.ConePointAverages.SumEqCard

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.ToNNRealLeIffLeCoeMeasurableRealToTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}
variable {ι : Type} [Fintype ι]

def spanRange_12 (S : PrimePowerFiltrationSystem D) (n : ℕ) (N' : Finset (OnePoint (ZMod p))) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0)
    (φ : ℕ → ℝ → ℝ≥0) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) : MonotoneCharZeroCondition p W.M :=
  boxSum (Finset.range n ×ˢ Finset.univ) (fun q : ℕ × ι => γ q.1 q.2 • cardGam S n N' (U q.2) q.1 E₁ E₂) ⊞₂
    submonoidEnd.coeffEqSupport _ (labSpanRange S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))

def gam_6 (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m μ => ∑ i, γ m i * gam (U i) μ

def rangeFilter_2 (n : ℕ) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun j μ => φ j μ + ∑ m ∈ (Finset.range n).filter (j < ·), gam_6 U γ m μ


private theorem matrixBound_207 {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) {U U' : Set ℝ} (hU : MeasurableSet U) (hU' : MeasurableSet U') (hUI : U ⊆ windowRange p)
    (hSubset : U' ⊆ windowRange p) {m m' : ℕ} (hm : m < n) (hm' : m' < n) (hNeInProof : m ≠ m' ∨ weightInner p (gam U) (gam U') = 0)
    (s : OnePoint (ZMod p)) :
    conePairing (labSpanRange S n (gam_5 U m (N'.card : ℝ≥0)⁻¹) (gam_4 U m (N'.card : ℝ≥0)⁻¹) E₁ E₂ s)
             (labSpanRange S n (gam_5 U' m' (N'.card : ℝ≥0)⁻¹) (gam_4 U' m' (N'.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      conePairing (cardGam S n N' U m E₁ E₂) (cardGam S n N' U' m' E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with univErase_21
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have subgroupInProof_124 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have hNNRealIdentity_7 : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [univErase_21, NNReal.coe_inv, NNReal.coe_natCast]
  have hPowEqMinLeRight : (ε : ℝ) ≤ 3⁻¹ := by rw [hNNRealIdentity_7]; exact inv_anti₀ (by norm_num) subgroupInProof_124
  have hSubMemPow : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have hMatrixIdentity_4 : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right hSubMemPow]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  have hle : ∀ (V : Set ℝ) (j : ℕ), ∀ i, ∀ μ ∈ windowRange p, coneInProof_2 j (gam V) i μ ≤ coneInProof_2 (j + 1) (gam V) i μ := by
    intro V j i μ _
    unfold coneInProof_2
    split_ifs <;> first | omega | simp
  have hbSImpl := ToNNRealLeIffLeCoeMeasurableRealToTheory.measurableConditionGt hU hUI (show m + 1 ≤ n by omega)
  have triMapIntCastEq := ToNNRealLeIffLeCoeMeasurableRealToTheory.measurableConditionGt hU hUI hm.le
  have hHUIdentity_5 := ToNNRealLeIffLeCoeMeasurableRealToTheory.measurableConditionGt hU' hSubset (show m' + 1 ≤ n by omega)
  have hCoeffIdentity_26 := ToNNRealLeIffLeCoeMeasurableRealToTheory.measurableConditionGt hU' hSubset hm'.le
  rw [matrixEqAdd_2 S (measurableCondition_16 hU hUI hm) (measurableCondition_16 hU' hSubset hm') (measurableCondition_18 hU hUI hm hSubMemPow)
    (measurableCondition_18 hU' hSubset hm' hSubMemPow) (fun i μ _ => unfoldLeRflLe hMatrixIdentity_4 i μ)
    (fun i μ _ => unfoldLeRflLe hMatrixIdentity_4 i μ) hE s]
  simp only [cardGam]
  rw [matrixIdentity_9]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (matrixBound_45 N' _ _) (by positivity))
  rw [sumEqCard_4 N' _ (cardEqT p n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 (m' + 1) (gam U')) +
      cardEqT p n (coneInProof_2 m (gam U)) (coneInProof_2 m' (gam U')))
    (cardEqT p n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m' (gam U')) + cardEqT p n (coneInProof_2 m (gam U)) (coneInProof_2 (m' + 1) (gam U')))
    (fun v _ => matrixEqAdd_2 S hbSImpl hHUIdentity_5 triMapIntCastEq hCoeffIdentity_26 (hle U m) (hle U' m') hE v)
    (fun v _ w _ hvw => matrixEqAdd_4 S hbSImpl hHUIdentity_5 triMapIntCastEq hCoeffIdentity_26 (hle U m) (hle U' m') hE hvw)]
  simp only [gamIdentity_19, gamIdentity_14, unfoldGe, rangeIdentity_25, gamIdentity hUI, gamIdentity hSubset]
  rcases hNeInProof with hNeInProof | hP
  · have hs : (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else if k = m then 1 - ε else 0 : ℝ≥0) : ℝ) *
          ((if k < m' then (1 : ℝ≥0) else if k = m' then 1 - ε else 0 : ℝ≥0) : ℝ)) +
        (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else if k = m then ε else 0 : ℝ≥0) : ℝ) *
          ((if k < m' then (1 : ℝ≥0) else if k = m' then ε else 0 : ℝ≥0) : ℝ)) =
        (ε : ℝ) * ((∑ k ∈ Finset.range n, ((if k < m + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ)) +
          (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ))) +
        (1 - ε) * ((∑ k ∈ Finset.range n, ((if k < m + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ)) +
          (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> first | omega | ((try simp only [NNReal.coe_sub hSubMemPow, NNReal.coe_one, NNReal.coe_zero]); ring)
    have key : ∀ A B : ℝ, (K : ℝ)⁻¹ * (K : ℝ)⁻¹ * (K * A + K * (K - 1) * B) = (K : ℝ)⁻¹ * A + (1 - (K : ℝ)⁻¹) * B := by
      intro A B
      field_simp
    rw [hNNRealIdentity_7] at hs ⊢
    rw [key]
    apply le_of_eq
    linear_combination (weightInner p (gam U) (gam U')) * hs
  · rw [hP]
    simp

private theorem matrixBound_180 (hW : IooCondition) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n)
    {φ : ℕ → ℝ → ℝ≥0} (hφ : MeasurableCondition n φ) (s : OnePoint (ZMod p)) :
    conePairing (labSpanRange S n φ φ E₁ E₂ s) (labSpanRange S n (gam_5 U m (N'.card : ℝ≥0)⁻¹) (gam_4 U m (N'.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      conePairing (submonoidEnd.coeffEqSupport _ (labSpanRange S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) (cardGam S n N' U m E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with univErase_21
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have subgroupInProof_124 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have hNNRealIdentity_7 : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [univErase_21, NNReal.coe_inv, NNReal.coe_natCast]
  have hPowEqMinLeRight : (ε : ℝ) ≤ 3⁻¹ := by rw [hNNRealIdentity_7]; exact inv_anti₀ (by norm_num) subgroupInProof_124
  have hSubMemPow : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have hMatrixIdentity_4 : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right hSubMemPow]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  have hbSImpl := ToNNRealLeIffLeCoeMeasurableRealToTheory.measurableConditionGt hU hUI (show m + 1 ≤ n by omega)
  have triMapIntCastEq := ToNNRealLeIffLeCoeMeasurableRealToTheory.measurableConditionGt hU hUI hm.le
  have hle : ∀ i, ∀ μ ∈ windowRange p, coneInProof_2 m (gam U) i μ ≤ coneInProof_2 (m + 1) (gam U) i μ := by
    intro i μ _
    unfold coneInProof_2
    split_ifs <;> first | omega | simp
  refine le_trans (le_of_eq ?_) (cardLeMatrix S hW hU hUI hm hk hE _)
  have hsum : ∀ w ∈ N', conePairing (labSpanRange S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))
      (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w) =
        cardEqT p n φ (coneInProof_2 (m + 1) (gam U)) + cardEqT p n φ (coneInProof_2 m (gam U)) := by
    intro w _
    rw [← zModIdentity_31 S hφ hE w]
    exact matrixEqAdd_2 S hφ hbSImpl hφ triMapIntCastEq (fun _ _ _ => le_rfl) hle hE w
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hK0.ne',
    matrixEqAdd_2 S hφ (measurableCondition_16 hU hUI hm) hφ (measurableCondition_18 hU hUI hm hSubMemPow) (fun _ _ _ => le_rfl)
      (fun i μ _ => unfoldLeRflLe hMatrixIdentity_4 i μ) hE s]
  simp only [gamIdentity_19, gamIdentity_14, unfoldGe, rangeIdentity_45, gamIdentity hUI]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> first | omega | ((try simp only [NNReal.coe_sub hSubMemPow, NNReal.coe_one, NNReal.coe_zero]) <;> ring)

omit [Fact p.Prime] in
private theorem rangeIdentity_104 (j : ℕ) (τ : ℕ → ℝ≥0) (hτ : n ≤ j → τ j = 0) (c : ℝ≥0) :
    ∑ m ∈ Finset.range n, (if j < m then τ m else if j = m then c * τ m else 0) =
      ∑ m ∈ (Finset.range n).filter (j < ·), τ m + c * τ j := by
  classical
  rw [Finset.sum_ite, Finset.sum_ite_eq]
  congr 1
  by_cases hj : j < n
  · simp [hj]
  · simp [hj, hτ (by omega)]

omit [Fact p.Prime] in
private theorem rangeEqRangeFilter {U : ι → Set ℝ} {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0)
    (φ : ℕ → ℝ → ℝ≥0) {ε : ℝ≥0} (hε : ε ≤ 1) :
    (∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 • gam_5 (U q.2) q.1 ε) + φ =
      fun m μ => rangeFilter_2 n U γ φ m μ + gam_6 U γ m μ - ε * gam_6 U γ m μ := by
  funext j μ
  have hτ : n ≤ j → gam_6 U γ j μ = 0 := fun h => by simp [gam_6, hγ j h]
  have h1 : ∀ m, ∑ i, γ m i * gam_5 (U i) m ε j μ =
      if j < m then gam_6 U γ m μ else if j = m then (1 - ε) * gam_6 U γ m μ else 0 := by
    intro m
    unfold gam_5 gam_6
    split_ifs <;> simp [Finset.mul_sum, mul_left_comm]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_product, h1]
  rw [rangeIdentity_104 j _ hτ, tsub_mul, one_mul]
  simp only [rangeFilter_2]
  rw [add_tsub_assoc_of_le (mul_le_of_le_one_left zero_le hε)]
  ring

omit [Fact p.Prime] in
private theorem rangeEqRangeFilter_2 {U : ι → Set ℝ} {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0)
    (φ : ℕ → ℝ → ℝ≥0) (ε : ℝ≥0) :
    (∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 • gam_4 (U q.2) q.1 ε) + φ =
      fun m μ => rangeFilter_2 n U γ φ m μ + ε * gam_6 U γ m μ := by
  funext j μ
  have hτ : n ≤ j → gam_6 U γ j μ = 0 := fun h => by simp [gam_6, hγ j h]
  have h1 : ∀ m, ∑ i, γ m i * gam_4 (U i) m ε j μ =
      if j < m then gam_6 U γ m μ else if j = m then ε * gam_6 U γ m μ else 0 := by
    intro m
    unfold gam_4 gam_6
    split_ifs <;> simp [Finset.mul_sum, mul_left_comm]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_product, h1]
  rw [rangeIdentity_104 j _ hτ]
  simp only [rangeFilter_2]
  ring

theorem spanRangeSubmoduleMatrix (hW : IooCondition) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card) (hE : IsUniformLocal (pairVariables E₁ E₂))
    {U : ι → Set ℝ} (measurableSetInProof_34 : ∀ i, MeasurableSet (U i)) (hUdImpl : Pairwise (Function.onFun Disjoint U))
    (hUI : ∀ i, U i ⊆ windowRange p) (γ : ℕ → ι → ℝ≥0) (hγ : ∀ m, n ≤ m → γ m = 0) {φ : ℕ → ℝ → ℝ≥0} (hφ : MeasurableCondition n φ) :
    (spanRange_12 S n N' U γ φ E₁ E₂).MatrixSubmonoidEndCondition ∧ (∀ s', IsFixedByStabilizer (pairVariables E₁ E₂) ((spanRange_12 S n N' U γ φ E₁ E₂).ringHomBound s')) ∧
      (∀ s : OnePoint (ZMod p), (spanRange_12 S n N' U γ φ E₁ E₂).ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s) =
        labSpanRange S n (fun m μ => rangeFilter_2 n U γ φ m μ + gam_6 U γ m μ - (N'.card : ℝ≥0)⁻¹ * gam_6 U γ m μ)
          (fun m μ => rangeFilter_2 n U γ φ m μ + (N'.card : ℝ≥0)⁻¹ * gam_6 U γ m μ) E₁ E₂ s) ∧
      ∀ (N : Finset (OnePoint (PrimeFieldClosure p))) (z : OnePoint (PrimeFieldClosure p) → W.M.F),
        (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) * submonoidEnd.TotalDegreeTopCondition N z (cardGam S n N' (U q.2) q.1 E₁ E₂)) +
            submonoidEnd.TotalDegreeTopCondition N z (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (labSpanRange S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) ≤
          submonoidEnd.TotalDegreeTopCondition N z (spanRange_12 S n N' U γ φ E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with univErase_21
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have subgroupInProof_124 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have hNNRealIdentity_7 : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [univErase_21, NNReal.coe_inv, NNReal.coe_natCast]
  have hPowEqMinLeRight : (ε : ℝ) ≤ 3⁻¹ := by rw [hNNRealIdentity_7]; exact inv_anti₀ (by norm_num) subgroupInProof_124
  have hSubMemPow : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have hMatrixIdentity_4 : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right hSubMemPow]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℕ × ι → MonotoneCharZeroCondition p W.M, ξ = fun q => γ q.1 q.2 • cardGam S n N' (U q.2) q.1 E₁ E₂ :=
    ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : MonotoneCharZeroCondition p W.M,
      c₀ = submonoidEnd.coeffEqSupport _ (labSpanRange S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) := ⟨_, rfl⟩
  have mvPolynomialInProof_1029 : ∀ q, ξ q = γ q.1 q.2 • cardGam S n N' (U q.2) q.1 E₁ E₂ := fun q => by rw [hξ]
  have hsum : spanRange_12 S n N' U γ φ E₁ E₂ = boxSum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀ := by
    rw [hξ, hc₀]
    rfl
  have hMLeIntermediateField : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hfin : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (ξ q).MatrixSubmonoidEndCondition := fun q hq => by
    rw [mvPolynomialInProof_1029]
    exact (unfoldSubmodule S hW (measurableSetInProof_34 q.2) (hUI q.2) (hMLeIntermediateField q hq) hk hE).smul _
  have hByIdentity_293 : c₀.MatrixSubmonoidEndCondition := by
    rw [hc₀]
    exact CosSinDistCondition.submonoidEndValuationBound _
  have hCardinalIdentity : (boxSum (Finset.range n ×ˢ Finset.univ) ξ).MatrixSubmonoidEndCondition := (spanLeSubmonoidEnd _ ξ hfin ∅ fun _ => 0).1
  refine ⟨hsum ▸ hCardinalIdentity.box hByIdentity_293, ?_, ?_, ?_⟩
  · intro s' g hg
    have algebraMapInProof_147 : ∀ y : W.M.F, FiniteMassSubmoduleSystem.mapFiltration (W.act.hom g) (W.rank_act g Unit) y = g • y := fun y => rfl
    have hPolynomialMembership : submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) (boxSum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀) =
        boxSum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀ := by
      rw [coneIdentityDistEqEq, appSubmonoidEnd]
      congr 1
      · refine IndepIsDenseTheory.spanIdentity fun q hq => ?_
        rw [mvPolynomialInProof_1029, cardGam, subfieldInvFun, mvPolynomialIdentity_2, mvPolynomialIdentity_2, ← appSubmodule]
        have hz : (fun v => FiniteMassSubmoduleSystem.mapFiltration (W.act.hom g) (W.rank_act g Unit)
            (labSpanRange S n (coneInProof_2 (q.1 + 1) (gam (U q.2))) (coneInProof_2 q.1 (gam (U q.2))) E₁ E₂
              (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))) =
            fun v => labSpanRange S n (coneInProof_2 (q.1 + 1) (gam (U q.2))) (coneInProof_2 q.1 (gam (U q.2))) E₁ E₂
              (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) := by
          funext v
          rw [algebraMapInProof_147]
          exact OnePointConeTheory.submoduleMatrix_2.submoduleMatrix_66 S (ToNNRealLeIffLeCoeMeasurableRealToTheory.measurableConditionGt (measurableSetInProof_34 q.2) (hUI q.2) (hMLeIntermediateField q hq))
            (ToNNRealLeIffLeCoeMeasurableRealToTheory.measurableConditionGt (measurableSetInProof_34 q.2) (hUI q.2) (hMLeIntermediateField q hq).le) hE _ g hg
        rw [hz]
      · refine submonoidEnd.submonoidEndStepEq _ _ fun t => ?_
        rw [submonoidEnd.appIdentity_5, hc₀, submonoidEnd.zIdentity_3, algebraMapInProof_147]
        exact OnePointConeTheory.submoduleMatrix_2.submoduleMatrix_66 S hφ hφ hE _ g hg
    rw [hsum]
    calc g • (boxSum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).ringHomBound s' =
        FiniteMassSubmoduleSystem.mapFiltration (W.act.hom g) (W.rank_act g Unit) ((boxSum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).ringHomBound s') :=
          (algebraMapInProof_147 _).symm
      _ = (submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) (boxSum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀)).ringHomBound s' :=
          (submonoidEnd.appIdentity_5 _ _ _ _).symm
      _ = (boxSum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).ringHomBound s' := by rw [hPolynomialMembership]
  · intro s
    obtain ⟨ℒ, coneInProof_45, hmem⟩ := existsMeasurableCondition S hE s
    have logHeightInProof_8 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), MeasurableCondition n (gam_5 (U q.2) q.1 ε) :=
      fun q hq => measurableCondition_16 (measurableSetInProof_34 q.2) (hUI q.2) (hMLeIntermediateField q hq)
    have hpreimageSub : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), MeasurableCondition n (gam_4 (U q.2) q.1 ε) :=
      fun q hq => measurableCondition_18 (measurableSetInProof_34 q.2) (hUI q.2) (hMLeIntermediateField q hq) hSubMemPow
    have hfq : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (ξ q).ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s) =
        γ q.1 q.2 • labSpanRange S n (gam_5 (U q.2) q.1 ε) (gam_4 (U q.2) q.1 ε) E₁ E₂ s := by
      intro q hq
      rw [mvPolynomialInProof_1029, submonoidEnd.matrixMatrixIdentityEq, subfieldCard S hW (measurableSetInProof_34 q.2) (hUI q.2) (hMLeIntermediateField q hq) hk hE s]
    have hIdealEqBy_7 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        γ q.1 q.2 • labSpanRange S n (gam_5 (U q.2) q.1 ε) (gam_4 (U q.2) q.1 ε) E₁ E₂ s ∈ ℒ :=
      fun q hq => coneInProof_45.smul _ _ (hmem _ _ (logHeightInProof_8 q hq) (hpreimageSub q hq))
    have hB : (boxSum (Finset.range n ×ˢ Finset.univ) ξ).ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s) =
        boxSum (Finset.range n ×ˢ Finset.univ) fun q =>
          γ q.1 q.2 • labSpanRange S n (gam_5 (U q.2) q.1 ε) (gam_4 (U q.2) q.1 ε) E₁ E₂ s := by
      rw [spanIdentity_71 _ ξ _ ⟨ℒ, coneInProof_45, fun q hq => (hfq q hq).symm ▸ hIdealEqBy_7 q hq⟩ ?_]
      · exact IndepIsDenseTheory.spanIdentity hfq
      · intro q hq q' hq' hNeInProof
        rw [hfq q hq, hfq q' hq', mvPolynomialInProof_1029, mvPolynomialInProof_1029, matrixIdentity_9, matrixIdentity_9]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine matrixBound_207 S hk hE (measurableSetInProof_34 q.2) (measurableSetInProof_34 q'.2) (hUI q.2) (hUI q'.2) (hMLeIntermediateField q hq) (hMLeIntermediateField q' hq') ?_ s
        by_cases hmm : q.1 = q'.1
        · exact Or.inr (measurePrimeEqZero_2 (hUdImpl fun h => hNeInProof (Prod.ext hmm h)))
        · exact Or.inl hmm
    have hr : c₀.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s) = labSpanRange S n φ φ E₁ E₂ s := by
      rw [hc₀, submonoidEnd.zIdentity_3, zModIdentity_31 S hφ hE s]
    have hcondImpl : conePairing ((boxSum (Finset.range n ×ˢ Finset.univ) ξ).ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s))
        (c₀.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s)) ≤ conePairing (boxSum (Finset.range n ×ˢ Finset.univ) ξ) c₀ := by
      rw [hB, hr, matrixIdentity, IndepIsDenseTheory.matrixIdentity_40 coneInProof_45 (hmem _ _ hφ hφ) hIdealEqBy_7,
        matrixIdentity (boxSum (Finset.range n ×ˢ Finset.univ) ξ) c₀]
      refine le_trans (Finset.sum_le_sum fun q hq => ?_) (matrixBound_11 c₀ _ ξ)
      rw [mvPolynomialInProof_1029, matrixIdentity_2, matrixIdentity_2, hc₀]
      exact mul_le_mul_of_nonneg_left (matrixBound_180 S hW hk hE (measurableSetInProof_34 q.2) (hUI q.2) (hMLeIntermediateField q hq) hφ s)
        (by positivity)
    rw [hsum, submonoidEnd.antisymmMatrixBoundEq_2 _ _ _ hcondImpl, hB, hr, spanEqSum_3 S hE s _ _ _ _ logHeightInProof_8 hpreimageSub,
      ← addIdentity_69 S (measurableConditionMembership _ fun q hq => measurableCondition_2 (logHeightInProof_8 q hq) _) hφ
        (measurableConditionMembership _ fun q hq => measurableCondition_2 (hpreimageSub q hq) _) hφ hE s,
      rangeEqRangeFilter hγ φ hSubMemPow, rangeEqRangeFilter_2 hγ φ]
  · intro N z
    have h1 := (spanLeSubmonoidEnd _ ξ hfin N z).2
    have h2 := submonoidEnd.addBound_18 N z hCardinalIdentity hByIdentity_293
    have h3 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), submonoidEnd.TotalDegreeTopCondition N z (ξ q) =
        (γ q.1 q.2 : ℝ) * submonoidEnd.TotalDegreeTopCondition N z (cardGam S n N' (U q.2) q.1 E₁ E₂) := fun q _ => by
      rw [mvPolynomialInProof_1029]
      exact submonoidEnd.mulIdentity_38 N z _ _
    rw [Finset.sum_congr rfl h3] at h1
    rw [hc₀] at h2
    rw [hsum, hc₀]
    linarith

end ZeroFreeHalfPlane.Cone
