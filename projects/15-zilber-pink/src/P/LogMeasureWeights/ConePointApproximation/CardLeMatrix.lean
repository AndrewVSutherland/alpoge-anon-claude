module
public import P.LogMeasureWeights.ConePointAverages.GamLeSubmonoidEnd2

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
  {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem tBound_16 {U : Set ℝ} {f : ℝ → ℝ≥0} {t : ℝ} (ht : 0 ≤ t) (h : ∀ μ ∈ U, (f μ : ℝ) ≤ t) :
    ((⨅ μ : U, f μ : ℝ≥0) : ℝ) ≤ t := by
  rcases isEmpty_or_nonempty U with hU | ⟨⟨μ, hμ⟩⟩
  · rw [NNReal.iInf_empty]
    simpa using ht
  · exact (NNReal.coe_le_coe.2 (ciInf_le (OrderBot.bddBelow _) (⟨μ, hμ⟩ : U))).trans (h μ hμ)

omit [Fact p.Prime] in
theorem ciInfLeOrderBotLe {U : Set ℝ} {f : ℝ → ℝ≥0} {μ : ℝ} (hμ : μ ∈ U) : (⨅ μ : U, f μ : ℝ≥0) ≤ f μ :=
  ciInf_le (OrderBot.bddBelow _) (⟨μ, hμ⟩ : U)

theorem isFiniteMeasureMeasure_2 : IsFiniteMeasure (logMeasure p) := by
  constructor
  unfold logMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
        setLIntegral_mono' measurableSet_Ico fun a ha =>
          ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
    _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
    _ < ⊤ := by simp [Real.volume_Ico]

theorem integrableMeasure {f : ℝ → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ μ, |f μ| ≤ B) :
    Integrable f (logMeasure p) :=
  haveI := isFiniteMeasureMeasure_2 (p := p)
  (integrable_const B).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun μ => by rw [Real.norm_eq_abs]; exact hB μ)

theorem measurePrimeBound_4 {U : Set ℝ} (hU : MeasurableSet U) {lo δ' : ℝ} (hlo : 0 < lo) (hLe_2 : 0 ≤ δ')
    (hUSubsetIcc : U ⊆ Set.Icc lo ((1 + δ') * lo)) {r : ℝ} (hr : 0 ≤ r) :
    r * weightMass p (gam U) * (1 - δ') ≤ r / ((1 + δ') * lo) * weightInner p (gam U) (gam U) ∧
      r / ((1 + δ') * lo) * weightInner p (gam U) (gam U) ≤ r * weightMass p (gam U) := by
  have hhi : 0 < (1 + δ') * lo := by positivity
  have hg : Measurable fun μ => (gam U μ : ℝ) := (measurable_real_toNNReal.indicator hU).coe_nnreal_real
  have hb : ∀ μ, (gam U μ : ℝ) ≤ (1 + δ') * lo := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp only [gam, Set.indicator_of_mem hμ]
      rw [Real.coe_toNNReal _ (by linarith [(hUSubsetIcc hμ).1])]
      exact (hUSubsetIcc hμ).2
    · simp only [gam, Set.indicator_of_notMem hμ, NNReal.coe_zero]
      exact hhi.le
  have hI1 : Integrable (fun μ => (gam U μ : ℝ)) (logMeasure p) :=
    integrableMeasure hg _ fun μ => by rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact hb μ
  have hI2 : Integrable (fun μ => (gam U μ : ℝ) * gam U μ) (logMeasure p) :=
    integrableMeasure (hg.mul hg) (((1 + δ') * lo) * ((1 + δ') * lo)) fun μ => by
      rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
      exact mul_le_mul (hb μ) (hb μ) (NNReal.coe_nonneg _) hhi.le
  have e1 : r * weightMass p (gam U) * (1 - δ') = ∫ μ, r * (gam U μ : ℝ) * (1 - δ') ∂logMeasure p := by
    rw [integral_mul_const, integral_const_mul]
    rfl
  have e2 : r / ((1 + δ') * lo) * weightInner p (gam U) (gam U) =
      ∫ μ, r / ((1 + δ') * lo) * ((gam U μ : ℝ) * gam U μ) ∂logMeasure p := by
    rw [integral_const_mul]
    rfl
  have e3Impl : r * weightMass p (gam U) = ∫ μ, r * (gam U μ : ℝ) ∂logMeasure p := by
    rw [integral_const_mul]
    rfl
  rw [e1, e2, e3Impl]
  constructor
  · refine integral_mono ((hI1.const_mul r).mul_const _) (hI2.const_mul _) fun μ => ?_
    by_cases hμ : μ ∈ U
    · simp only [gam, Set.indicator_of_mem hμ]
      have hLam_4 := (hUSubsetIcc hμ).1
      rw [Real.coe_toNNReal _ (by linarith)]
      have h1 : (1 - δ') * ((1 + δ') * lo) ≤ μ := by nlinarith [mul_nonneg (mul_self_nonneg δ') hlo.le]
      rw [div_mul_eq_mul_div, le_div_iff₀ hhi]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hr (by linarith : (0 : ℝ) ≤ μ))]
    · simp [gam, Set.indicator_of_notMem hμ]
  · refine integral_mono (hI2.const_mul _) (hI1.const_mul r) fun μ => ?_
    by_cases hμ : μ ∈ U
    · simp only [gam, Set.indicator_of_mem hμ]
      have hLam_4 := (hUSubsetIcc hμ).1
      have hLam_2 := (hUSubsetIcc hμ).2
      rw [Real.coe_toNNReal _ (by linarith)]
      rw [div_mul_eq_mul_div, div_le_iff₀ hhi]
      nlinarith [mul_le_mul_of_nonneg_left hLam_2 (mul_nonneg hr (by linarith : (0 : ℝ) ≤ μ))]
    · simp [gam, Set.indicator_of_notMem hμ]

theorem cardLeMatrix_2 (hW : IooCondition) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {lo δ' : ℝ} (hlo : 0 < lo)
    (hLe_2 : 0 ≤ δ') (hUSubsetIcc : U ⊆ Set.Icc lo ((1 + δ') * lo)) {m : ℕ} (hm : m < n) {v : OnePoint (ZMod p)}
    (hvImpl : v ∉ N') {L L' : MixedSampleSpace → ZMod (p ^ n)} (hF : MatrixCondition_2 E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0}
    (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) {hZeroGe_6 : ℝ → ℝ≥0} (realInProof_127 : ∀ μ ∈ U, (hZeroGe_6 μ : ℝ) ≤ μ)
    (hCBound_4 : ∀ μ ∈ U, c m μ + hZeroGe_6 μ ≤ a m μ)
    (flatAlgebraMap : (∃ t : ℝ≥0, ∀ μ ∈ windowRange p, hZeroGe_6 μ ≤ t ∧ t ≤ a (n - 1) μ) ∨
      ∀ i, ∀ μ ∈ windowRange p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) :
    cardEqT p n (a + c) (coneInProof_2 m (gam U)) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c m)) (gam U) +
        ((⨅ μ : U, hZeroGe_6 μ : ℝ≥0) : ℝ) * weightMass p (gam U) *
          (1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ') ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (spanRange S n a L ⊞₂ spanRange S n c L') (cardGam S n N' U m E₁ E₂) := by
  set r : ℝ≥0 := ⨅ μ : U, hZeroGe_6 μ with aevalCoeff_6
  set hi : ℝ := (1 + δ') * lo with coeNonneg_3
  have hhi : 0 < hi := by positivity
  have hLoLeHi_2 : lo ≤ hi := by nlinarith
  have hTBoundIdentity : (r : ℝ) ≤ hi := tBound_16 hhi.le fun μ hμ => (realInProof_127 μ hμ).trans (hUSubsetIcc hμ).2
  have hℓ : 0 ≤ weightMass p (gam U) := integral_nonneg fun μ => NNReal.coe_nonneg _
  have hMeasurePrimeEqMulNonneg : 0 ≤ (r : ℝ) * weightMass p (gam U) := mul_nonneg r.coe_nonneg hℓ
  have hn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  have hε : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
  rcases flatAlgebraMap with ⟨t, ht⟩ | hint
  · have hra : ∀ μ ∈ windowRange p, r ≤ a (n - 1) μ := by
      intro μ hμ
      refine le_trans ?_ (ht μ hμ).2
      have h := tBound_16 (U := U) (f := hZeroGe_6) t.coe_nonneg fun μ' hμ' =>
        NNReal.coe_le_coe.2 (ht μ' (hUI hμ')).1
      exact_mod_cast h
    have hcrImpl : ∀ μ ∈ U, c m μ + r ≤ a m μ := fun μ hμ =>
      (add_le_add le_rfl (ciInfLeOrderBotLe (f := hZeroGe_6) hμ)).trans (hCBound_4 μ hμ)
    refine le_trans ?_ (gamLeSubmonoidEnd_3 S hW hU hUI hlo hUSubsetIcc hm hk hE hvImpl hF ha hc hTBoundIdentity hra hcrImpl)
    have h1 : 0 ≤ 1 - lo / hi := by
      rw [sub_nonneg, div_le_one hhi]
      exact hLoLeHi_2
    have h2 : 1 - lo / hi ≤ δ' := by
      rw [sub_le_comm, le_div_iff₀ hhi]
      nlinarith [mul_nonneg (mul_self_nonneg δ') hlo.le]
    have key : 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ' ≤
        1 - 3 * (N'.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * m + 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * n + 3 - (2 * m + 1)) hLe_2,
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * n + 2 - 3) hε]
    nlinarith [mul_le_mul_of_nonneg_left key hMeasurePrimeEqMulNonneg]
  · set θ : ℝ≥0 := r / hi.toNNReal with hpqInProof
    have hPolynomialEqZero_3 : (θ : ℝ) = r / hi := by
      rw [hpqInProof, NNReal.coe_div, Real.coe_toNNReal _ hhi.le]
    have hθ : θ ≤ 1 := by
      rw [← NNReal.coe_le_coe, hPolynomialEqZero_3, NNReal.coe_one, div_le_one hhi]
      exact hTBoundIdentity
    have hToNNRealLeSub : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ := by
      intro μ hμ
      have hLam_4 := (hUSubsetIcc hμ).1
      have hLam_2 := (hUSubsetIcc hμ).2
      have h1 : θ * μ.toNNReal ≤ r := by
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, hPolynomialEqZero_3, Real.coe_toNNReal _ (by linarith)]
        rw [div_mul_eq_mul_div, div_le_iff₀ hhi]
        exact mul_le_mul_of_nonneg_left hLam_2 r.coe_nonneg
      exact h1.trans ((ciInfLeOrderBotLe hμ).trans (le_tsub_of_add_le_left (hCBound_4 μ hμ)))
    refine le_trans ?_ (gamLeSubmonoidEnd S hW hU hUI hlo hUSubsetIcc hm hk hE hvImpl hF ha hc hint hθ hToNNRealLeSub)
    obtain ⟨hX1, hX2⟩ := measurePrimeBound_4 (p := p) hU hlo hLe_2 hUSubsetIcc r.coe_nonneg
    rw [← coeNonneg_3, ← hPolynomialEqZero_3] at hX1 hX2
    set F : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ with spaceCircleMap
    have hF1Impl : F ≤ 1 := by nlinarith
    have hd : 0 ≤ (r : ℝ) * weightMass p (gam U) * ((2 * n + 3) * δ') := mul_nonneg hMeasurePrimeEqMulNonneg (by positivity)
    have e : (r : ℝ) * weightMass p (gam U) * (F - (2 * n + 3) * δ') =
        (r : ℝ) * weightMass p (gam U) * F - (r : ℝ) * weightMass p (gam U) * ((2 * n + 3) * δ') := by ring
    rw [e]
    by_cases hF0 : 0 ≤ F
    · have h3 := mul_le_mul_of_nonneg_right hX1 hF0
      have h4 : (r : ℝ) * weightMass p (gam U) * δ' * F ≤ (r : ℝ) * weightMass p (gam U) * δ' :=
        mul_le_of_le_one_right (mul_nonneg hMeasurePrimeEqMulNonneg hLe_2) hF1Impl
      have h5 : (r : ℝ) * weightMass p (gam U) * δ' ≤ (r : ℝ) * weightMass p (gam U) * ((2 * n + 3) * δ') :=
        mul_le_mul_of_nonneg_left (by nlinarith) hMeasurePrimeEqMulNonneg
      nlinarith
    · have h3 := mul_le_mul_of_nonpos_right hX2 (le_of_lt (not_le.1 hF0))
      nlinarith

end ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory
