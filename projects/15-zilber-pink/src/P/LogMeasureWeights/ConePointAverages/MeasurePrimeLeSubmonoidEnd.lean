module
public import P.LogMeasureWeights.ConePointAverages.GamLeMatrix
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield
public import P.LogMeasureWeights.ConePointAverages.MeasurePrimeLeSubmonoidEnd2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

private theorem measurableCondition_21 : MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [W.IsDense] in
private theorem measurePrimeIdentity_25 {f x y : ℝ → ℝ≥0} (θ : ℝ≥0) (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hx : Measurable x) (hxb : ∃ B : ℝ≥0, ∀ μ, x μ ≤ B) (hy : Measurable y) (hyb : ∃ B : ℝ≥0, ∀ μ, y μ ≤ B)
    (hle : ∀ μ, θ * x μ ≤ f μ) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p (f - θ • x)) (ZeroFreeHalfPlane.aevalEqRange p y) + θ * weightInner p (ZeroFreeHalfPlane.aevalEqRange p x) (ZeroFreeHalfPlane.aevalEqRange p y) =
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (ZeroFreeHalfPlane.aevalEqRange p y) := by
  have hd : Measurable (f - θ • x) := hf.sub (hx.const_smul θ)
  have hdb : ∃ B : ℝ≥0, ∀ μ, (f - θ • x) μ ≤ B := by
    obtain ⟨B, hB⟩ := hfb
    exact ⟨B, fun μ => tsub_le_self.trans (hB μ)⟩
  have i1Impl := integrableGtMeasure (p := p) (filterInProof_7 (p := p) hd hdb).1 (filterInProof_7 (p := p) hy hyb).1
  have i2Impl := integrableGtMeasure (p := p) (filterInProof_7 (p := p) hx hxb).1 (filterInProof_7 (p := p) hy hyb).1
  unfold weightInner
  rw [← integral_const_mul, ← integral_add i1Impl (i2Impl.const_mul _)]
  congr 1
  funext μ
  by_cases hμ : μ ∈ windowRange p
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [NNReal.coe_sub (hle μ)]
    push_cast
    ring
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]

omit [W.IsDense] in
private theorem measurePrimeIdentity_42 {U : Set ℝ} (hUI : U ⊆ windowRange p) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p (U.indicator 1)) (ZeroFreeHalfPlane.aevalEqRange p (gam U)) = weightMass p (gam U) := by
  unfold weightInner weightMass
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ U
  · simp [ZeroFreeHalfPlane.aevalEqRange, gam, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · simp [ZeroFreeHalfPlane.aevalEqRange, gam, Set.indicator_of_notMem hμ]


theorem measurePrimeLeSubmonoidEnd_4 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {lo hi : ℝ} (hlo : 0 < lo)
    (hUSubsetIcc : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂))
    {v : OnePoint (ZMod p)} (hvImpl : v ∉ N) {L L' : MixedSampleSpace → ZMod (p ^ n)} (hF : MatrixCondition_2 E₁ E₂ v L L') {r : ℝ → ℝ≥0} (hr : Measurable r) (depGt_2 : ∃ B : ℝ≥0, ∀ μ, r μ ≤ B) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) (htrImpl : ∀ μ ∈ U, t ≤ r μ) :
    m * weightInner p (ZeroFreeHalfPlane.aevalEqRange p r) (gam U) + t * weightMass p (gam U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (spanRange S n (coneInProof_2 n r) L) (cardGam S n N U m E₁ E₂) := by
  classical
  have hlength := MatrixCondition_2.finTwoArrowEquivLinearIndependent hE hF
  have hL : IsUniformLocal L := IsUniformLocal.computableGt hlength
  have hL' : IsUniformLocal L' := IsUniformLocal.snd hlength
  have hgm : Measurable (gam U) := (measurable_real_toNNReal).indicator hU
  have hgb : ∃ B : ℝ≥0, ∀ μ, gam U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [gam, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (hUSubsetIcc hμ).2
    · simp [gam, Set.indicator_of_notMem hμ]⟩
  have hMeasurableConstIdentity : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hle : ∀ μ, t * U.indicator (1 : ℝ → ℝ≥0) μ ≤ r μ := fun μ => by
    by_cases hμ : μ ∈ U
    · simpa [hμ] using htrImpl μ hμ
    · simp [hμ]
  set d : ℝ → ℝ≥0 := r - t • U.indicator 1 with vecMulVecInProof_2
  have hdm : Measurable d := hr.sub (hMeasurableConstIdentity.const_smul t)
  have hdb : ∃ B : ℝ≥0, ∀ μ, d μ ≤ B := by
    obtain ⟨B, hB⟩ := depGt_2
    exact ⟨B, fun μ => tsub_le_self.trans (hB μ)⟩
  have hx := measurableCondition_19 (n := n) hMeasurableConstIdentity h1b
  have hxt : MeasurableCondition n (t • coneInProof_2 n (U.indicator (1 : ℝ → ℝ≥0))) := by
    obtain ⟨hm', ⟨B, hB⟩, hd', hz⟩ := hx
    refine ⟨fun i => (hm' i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hd' i μ) zero_le
    · simp [hz i hi]
  have hd := measurableCondition_19 (n := n) hdm hdb
  have hsplit : coneInProof_2 n r = t • coneInProof_2 n (U.indicator 1) + coneInProof_2 n d := by
    funext i μ
    simp only [coneInProof_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · simp only [vecMulVecInProof_2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_tsub_cancel_of_le (hle μ)]
    · simp
  have hb := measurableConditionGam (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := measurableConditionGam (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ windowRange p, coneInProof_2 m (gam U) i μ ≤ coneInProof_2 (m + 1) (gam U) i μ ∧
      coneInProof_2 (m + 1) (gam U) (i + 1) μ ≤ coneInProof_2 m (gam U) i μ := by
    intro i μ _
    simp only [coneInProof_2]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have hrestImpl : ∀ w, (m : ℝ) * (weightInner p (ZeroFreeHalfPlane.aevalEqRange p r) (gam U) - t * weightMass p (gam U)) ≤
      conePairing (spanRange S n (coneInProof_2 n d) L)
        (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w) := by
    intro w
    have h := rangeLeMatrix_2 S hd measurableCondition_21 hb he hint hE hF w
    rw [valueEqZero_37 S hL', boxEqTop, add_zero] at h
    have hz : ∀ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 n d i ⊓ (0 : ℕ → ℝ → ℝ≥0) i))
        (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 (m + 1) (gam U) i - coneInProof_2 m (gam U) i)) = 0 := by
      intro i _
      have h0 : coneInProof_2 n d i ⊓ (0 : ℕ → ℝ → ℝ≥0) i = 0 := by
        funext μ
        simp
      rw [h0, valueEqZero_118, measurePrimeIdentity_2, measurePrimeEqZero]
    rw [Finset.sum_eq_zero hz, add_zero] at h
    refine le_trans (le_of_eq ?_) h
    have hsub := measurePrimeIdentity_25 (p := p) t hr depGt_2 hMeasurableConstIdentity h1b hgm hgb hle
    rw [measurePrimeIdentity_42 hUI, gamIdentity_9 hUI] at hsub
    unfold cardEqT
    have hs : ∀ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 n d i)) (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 m (gam U) i)) =
        if i < m then weightInner p (ZeroFreeHalfPlane.aevalEqRange p d) (gam U) else 0 := by
      intro i hi
      have hinImpl : i < n := Finset.mem_range.1 hi
      simp only [coneInProof_2, hinImpl, ite_true]
      split_ifs
      · rw [gamIdentity_9 hUI]
      · rw [valueEqZero_118, measurePrimeEqZero]
    rw [Finset.sum_congr rfl hs, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hf : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range, vecMulVecInProof_2]
    rw [← hsub]
    ring
  set ξ := cardGam S n N U m E₁ E₂ with intermediateFieldMemAdjoinSimple_2
  have hNpos : 0 < N.card := by omega
  have inlInr : (0 : ℝ) < N.card := by exact_mod_cast hNpos
  have hsum : (N.card : ℝ) * ((m : ℝ) * (weightInner p (ZeroFreeHalfPlane.aevalEqRange p r) (gam U) - t * weightMass p (gam U))) ≤
      ∑ w ∈ N, conePairing (spanRange S n (coneInProof_2 n d) L)
        (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => conePairing (spanRange S n (coneInProof_2 n d) L)
        (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w)) _ (fun w _ => hrestImpl w)
    simpa [nsmul_eq_mul] using h
  have hgen := cardLeMatrix S hW hU hUI hm hk hE (spanRange S n (coneInProof_2 n d) L)
  have hgen' : (m : ℝ) * (weightInner p (ZeroFreeHalfPlane.aevalEqRange p r) (gam U) - t * weightMass p (gam U)) ≤
      conePairing (submonoidEnd.coeffEqSupport _ (spanRange S n (coneInProof_2 n d) L)) ξ := by
    have h2 : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((m : ℝ) * (weightInner p (ZeroFreeHalfPlane.aevalEqRange p r) (gam U) - t * weightMass p (gam U)))) ≤
        (N.card : ℝ)⁻¹ * ∑ w ∈ N, conePairing (spanRange S n (coneInProof_2 n d) L)
          (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w) :=
      mul_le_mul_of_nonneg_left hsum (inv_pos.mpr inlInr).le
    rw [← mul_assoc, inv_mul_cancel₀ inlInr.ne', one_mul] at h2
    exact h2.trans hgen
  have polynomialPadicAlgCl_2 := ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.measurePrimeLeSubmonoidEnd_3 S hW hU hUI hlo hUSubsetIcc hm hk hE hvImpl hF ht
  have prodMulDistribHprod := submonoidEnd.addBound_8 ξ (onePointEmbedding (K := PrimeFieldClosure p) p v) (t • spanRange S n (coneInProof_2 n (U.indicator 1)) L)
    (spanRange S n (coneInProof_2 n d) L)
  rw [hsplit, addEqCastAdd S hxt hd hL, matrixMatrixMembershipMem S hx t hL]
  nlinarith [prodMulDistribHprod, hgen', polynomialPadicAlgCl_2]

end ZeroFreeHalfPlane.Cone
