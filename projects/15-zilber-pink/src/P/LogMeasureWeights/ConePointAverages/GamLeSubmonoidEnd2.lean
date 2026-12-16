module
public import P.LogMeasureWeights.ConePointAverages.GamLeSubmonoidEnd
public import P.LogMeasureWeights.ConePointAverages.MatrixEqRange
public import P.LogMeasureWeights.ConePointAverages.GamLeMatrix
public import P.LogMeasureWeights.ConePointAverages.TsubSelfMeasurableSet

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

theorem gamLeSubmonoidEnd_3 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {lo hi : ℝ} (hlo : 0 < lo)
    (hUSubsetIcc : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂))
    {v : OnePoint (ZMod p)} (hvImpl : v ∉ N) {L L' : MixedSampleSpace → ZMod (p ^ n)} (hF : MatrixCondition_2 E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) {r : ℝ≥0}
    (hr : (r : ℝ) ≤ hi) (hra : ∀ μ ∈ windowRange p, r ≤ a (n - 1) μ) (hcrImpl : ∀ μ ∈ U, c m μ + r ≤ a m μ) :
    cardEqT p n (a + c) (coneInProof_2 m (gam U)) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c m)) (gam U) +
        r * weightMass p (gam U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (spanRange S n a L ⊞₂ spanRange S n c L') (cardGam S n N U m E₁ E₂) := by
  classical
  have hlength := AntitoneNatOfSuccLeHantiTheory.MatrixCondition_2.finTwoArrowEquivLinearIndependent hE hF
  have hL : IsUniformLocal L := IsUniformLocal.computableGt hlength
  have hL' : IsUniformLocal L' := IsUniformLocal.snd hlength
  have hi : Indep L L' := IsUniformLocal.pEqZero hlength
  have hβ := LeTsubOfAddLeRightZeroTsubTheory.measurableConditionGt_2 n r
  have ha' := LeTsubOfAddLeRightZeroTsubTheory.measurableCondition_31 ha r
  have hb := AntitoneNatOfSuccLeHantiTheory.measurableConditionGam (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := AntitoneNatOfSuccLeHantiTheory.measurableConditionGam (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ windowRange p, coneInProof_2 m (gam U) i μ ≤ coneInProof_2 (m + 1) (gam U) i μ ∧
      coneInProof_2 (m + 1) (gam U) (i + 1) μ ≤ coneInProof_2 m (gam U) i μ := by
    intro i μ _
    simp only [coneInProof_2]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have hA : spanRange S n a L = spanRange S n (coneInProof_2 n (fun _ : ℝ => r)) L ⊞₂ spanRange S n (LeTsubOfAddLeRightZeroTsubTheory.coneInProof_19 n r a) L := by
    rw [← addEqCastAdd S hβ ha' hL]
    exact congrFun (spanRangeIdentity_7 S fun i μ hμ => LeTsubOfAddLeRightZeroTsubTheory.addIdentity_225 ha hra i μ hμ) L
  have hz0Impl : MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have fx := (S.coneMatrixCondition hL).2 _ (coneSpanRange S hβ (E := L))
  have fx' := (S.coneMatrixCondition hL).2 _ (coneSpanRange S ha' (E := L))
  have hFxInProof := (S.coneMatrixCondition hL).2 _ (coneSpanRange S ha (E := L))
  have xEqZero := (S.coneMatrixCondition hL').2 _ (coneSpanRange S hz0Impl (E := L'))
  have closeInProof := (S.coneMatrixCondition hL').2 _ (coneSpanRange S hc (E := L'))
  rw [hA] at hFxInProof
  have hassoc := (distIdentity_2 hi fx.1 fx'.1 hFxInProof.1 fx.2 fx'.2 xEqZero.2 closeInProof.2).2.2
  rw [valueEqZero_37 S hL', boxEqTop, xIdentity] at hassoc
  have hsplit : spanRange S n a L ⊞₂ spanRange S n c L' = spanRange S n (coneInProof_2 n (fun _ : ℝ => r)) L ⊞₂
      (spanRange S n (LeTsubOfAddLeRightZeroTsubTheory.coneInProof_19 n r a) L ⊞₂ spanRange S n c L') := by
    rw [hA, hassoc]
  have prodMulDistribHprod := submonoidEnd.addBound_8 (ξ := cardGam S n N U m E₁ E₂) (s := onePointEmbedding (K := PrimeFieldClosure p) p v)
    (z := spanRange S n (coneInProof_2 n (fun _ : ℝ => r)) L) (z' := spanRange S n (LeTsubOfAddLeRightZeroTsubTheory.coneInProof_19 n r a) L ⊞₂ spanRange S n c L')
  have hAddBound_18 := measurePrimeLeSubmonoidEnd S hW hU hUI hlo hUSubsetIcc hm hk hE hvImpl hF (r := fun _ : ℝ => r) measurable_const
    ⟨r, fun _ => le_rfl⟩ (t := r) hr (fun _ _ => le_rfl)
  have hgen := cardLeMatrix S hW hU hUI hm hk hE (spanRange S n (LeTsubOfAddLeRightZeroTsubTheory.coneInProof_19 n r a) L ⊞₂ spanRange S n c L')
  have hNpos : 0 < N.card := by omega
  have inlInr : (0 : ℝ) < N.card := by exact_mod_cast hNpos
  have hsum : (N.card : ℝ) * (cardEqT p n (LeTsubOfAddLeRightZeroTsubTheory.coneInProof_19 n r a + c) (coneInProof_2 m (gam U)) +
      ∑ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (LeTsubOfAddLeRightZeroTsubTheory.coneInProof_19 n r a i ⊓ c i))
        (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 (m + 1) (gam U) i - coneInProof_2 m (gam U) i))) ≤
      ∑ w ∈ N, conePairing (spanRange S n (LeTsubOfAddLeRightZeroTsubTheory.coneInProof_19 n r a) L ⊞₂ spanRange S n c L')
        (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => conePairing (spanRange S n (LeTsubOfAddLeRightZeroTsubTheory.coneInProof_19 n r a) L ⊞₂ spanRange S n c L')
        (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w)) _
      (fun w _ => rangeLeMatrix_2 S ha' hc hb he hint hE hF w)
    rw [nsmul_eq_mul] at h
    exact h
  have hgen' := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr inlInr).le
  rw [← mul_assoc, inv_mul_cancel₀ inlInr.ne', one_mul] at hgen'
  have hcongInProof_3 := LeTsubOfAddLeRightZeroTsubTheory.gamEqMeasurePrime_2 hW hU hUI ha hc hm hra hcrImpl
  rw [hsplit]
  linarith [prodMulDistribHprod, hAddBound_18, hgen, hgen', hcongInProof_3]


theorem gamLeSubmonoidEnd (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {lo hi : ℝ} (hlo : 0 < lo)
    (hUSubsetIcc : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂))
    {v : OnePoint (ZMod p)} (hvImpl : v ∉ N) {L L' : MixedSampleSpace → ZMod (p ^ n)} (hF : MatrixCondition_2 E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (hac : ∀ i, ∀ μ ∈ windowRange p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (hToNNRealLeSub : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    cardEqT p n (a + c) (coneInProof_2 m (gam U)) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c m)) (gam U) +
        θ * weightInner p (gam U) (gam U) * (1 - (2 * n + 2) * (N.card : ℝ)⁻¹) ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (spanRange S n a L ⊞₂ spanRange S n c L') (cardGam S n N U m E₁ E₂) := by
  rw [LeTsubOfAddLeRightZeroTsubTheory.gamIdentity_17 hW hU hUI ha hc hm]
  exact gamLeSubmonoidEnd_2 S hW hU hUI hlo hUSubsetIcc hm hk hE hvImpl hF ha hc hac hθ hToNNRealLeSub


end ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory
