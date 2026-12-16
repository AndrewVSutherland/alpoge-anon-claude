module
public import P.LogMeasureWeights.ConePointAverages.CardIdentity
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition
public import P.LogMeasureWeights.ConePointAverages.RangeFilter
public import P.LogMeasureWeights.ConePointAverages.MeasurableConditionIdentity
public import P.LogMeasureWeights.ConePointAverages.MeasurableSetEqIcc
public import P.LogMeasureWeights.ConePointAverages.GamLeSubmonoidEnd
public import P.LogMeasureWeights.ConePointAverages.MatrixLeSubmonoidEnd
public import P.LogMeasureWeights.ConePointAverages.DistLeCard
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield
public import P.PrimeDigitModels.WeightApproximation.HUIoo
public import P.PrimeDigitModels.WeightApproximation.SubmoduleMatrixCondition
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.CoeMinMeasurableCoeNnrealRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : MixedSampleSpace → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : MixedSampleSpace → ZMod (p ^ n)}


theorem integrableMeasure_2 {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ, |f μ| ≤ C) :
    Integrable f (logMeasure p) :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun μ => by simpa [Real.norm_eq_abs] using hC μ)

theorem integrableGtMeasure_6 {f : ℝ → ℝ≥0} (hf : Measurable f) {C : ℝ} (hC : ∀ μ ∈ windowRange p, (f μ : ℝ) ≤ C) :
    Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ)) (logMeasure p) := by
  refine integrableMeasure_2 (p := p) (measurable_coe_nnreal_real.comp (hf.indicator measurableSetInProof)) (max C 0)
    fun μ => ?_
  by_cases hμ : μ ∈ windowRange p
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, NNReal.abs_eq]
    exact (hC μ hμ).trans (le_max_left _ _)
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]

theorem measurableGam_4 {U : Set ℝ} (hU : MeasurableSet U) : Measurable (gam U) :=
  measurable_real_toNNReal.indicator hU

omit [Fact p.Prime] in
theorem multiplicativeIff (hW : IooCondition) {U : Set ℝ} (hUI : U ⊆ windowRange p) (μ : ℝ) : (gam U μ : ℝ) ≤ p := by
  by_cases hμ : μ ∈ U
  · have h := hUI hμ
    rw [hW.1 p] at h
    simp only [gam, Set.indicator_of_mem hμ, Real.coe_toNNReal _ (by linarith [h.1] : (0 : ℝ) ≤ μ)]
    exact h.2.le
  · simp [gam, Set.indicator_of_notMem hμ]

theorem integrableGtGam (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) :
    Integrable (fun μ => (gam U μ : ℝ)) (logMeasure p) :=
  integrableMeasure_2 (p := p) (measurable_coe_nnreal_real.comp (measurableGam_4 hU)) p fun μ => by
    rw [NNReal.abs_eq]; exact multiplicativeIff hW hUI μ

omit [Fact p.Prime] in
theorem gamEqZero_4 {U : Set ℝ} (hUI : U ⊆ windowRange p) {μ : ℝ} (hμ : μ ∉ windowRange p) : gam U μ = 0 := by
  have : μ ∉ U := fun h => hμ (hUI h)
  simp [gam, Set.indicator_of_notMem this]

theorem nNRealCoeSubDef (x y x' y' : ℝ≥0) :
    |((x - y : ℝ≥0) : ℝ) - ((x' - y' : ℝ≥0) : ℝ)| ≤ |(x : ℝ) - x'| + |(y : ℝ) - y'| := by
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
  rcases le_total ((x : ℝ) - y) 0 with h1 | h1 <;> rcases le_total ((x' : ℝ) - y') 0 with h2 | h2 <;>
    simp only [max_eq_right h1, max_eq_left h1, max_eq_right h2, max_eq_left h2] <;>
    cases abs_cases ((x : ℝ) - x') <;> cases abs_cases ((y : ℝ) - y') <;> cases abs_cases (((x : ℝ) - y) - (x' - y')) <;>
    first | (rw [abs_of_nonneg (by linarith)]; linarith) | (rw [abs_of_nonpos (by linarith)]; linarith) | linarith



theorem matrixIsUnitIffIsUnitDet {L₁ L₂ : MixedSampleSpace → ZMod (p ^ n)} (hF : MatrixCondition_2 E₁ E₂ v L₁ L₂) (hE : IsUniformLocal (pairVariables E₁ E₂)) :
    IsUniformLocal (pairVariables L₁ L₂) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact LevelLift.zModGt_6 hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

omit [W.IsDense] in
theorem measurableConditionCone {γ : ℝ → ℝ≥0} (hm : Measurable γ) (hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) {j : ℕ}
    (hj : j ≤ n) : MeasurableCondition n (coneInProof_2 j γ) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · unfold coneInProof_2; split_ifs
    · exact hm
    · exact measurable_const
  · unfold coneInProof_2; split_ifs
    · exact hB μ
    · simp
  · unfold coneInProof_2; split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (Nat.lt_of_succ_lt h1) h2
    · simp
    · exact le_rfl
  · unfold coneInProof_2; funext μ; simp [show ¬ m < j by omega]

theorem spanRangeIdentity_24 {L₁ : MixedSampleSpace → ZMod (p ^ n)} (hW : IooCondition) (hL : IsUniformLocal L₁) (t : ℝ≥0) :
    t • entropyFiltration W L₁ = spanRange S n (coneInProof_2 n fun _ => t) L₁ := by
  have h1 := tendstoGtSingle S hW (le_refl n) hL
  have hred : lowDigits p n ∘ L₁ = L₁ := by funext ω; simp [lowDigits]
  rw [hred] at h1
  have hs := matrixMatrixMembershipMem S (measurableConditionCone (n := n) (γ := fun _ => (1 : ℝ≥0)) measurable_const
    ⟨1, fun _ => le_rfl⟩ le_rfl) t hL
  have he : t • coneInProof_2 n (fun _ => (1 : ℝ≥0)) = coneInProof_2 n (fun _ => t) := by
    funext i μ
    simp only [coneInProof_2, Pi.smul_apply]
    split_ifs <;> simp
  rw [he] at hs
  rw [hs, ← h1]
  rfl

theorem mulLeMatrix_10 {φ : ℕ → ℝ → ℝ≥0} (hφ : MeasurableCondition n φ) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (hF : MatrixCondition_2 E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : MixedSampleSpace → Δ'} (hZ' : Indep L Z') :
    t * eNNRealLeMetric p n φ ≤ conePairing (t • entropyFiltration W (pairVariables L Z')) (labSpanRange S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) := by
  rw [← zModIdentity_31 S hφ hE v, spanRangeIdentity_6 S hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE hF]
  have hlength := matrixIsUnitIffIsUnitDet hF hE
  have h1 := matrixBound (t • entropyFiltration W (pairVariables L Z')) (spanRange S n φ L) (spanRange S n φ L')
  rw [matrixIdentity_4, matrixIdentity_4, matrixIdentity_72 S hφ hlength.computableGt hZ'] at h1
  have hu : SubmoduleMatrixSubmoduleSize (entropyFiltration W (pairVariables L Z')) := (submoduleMatrix_3 (Loc.evalEqZero hZ'.1 hZ'.2.1)).impMono (Loc.evalEqZero hZ'.1 hZ'.2.1)
  have h2 := valuePos_11 S hφ hlength.snd hu
  rw [matrixIdentity] at h2
  have ht : (0 : ℝ) ≤ t := t.2
  nlinarith

theorem measurePrimeIdentity_38 {U : Set ℝ} (hUI : U ⊆ windowRange p) (t : ℝ≥0) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p fun _ => t) (gam U) = t * weightMass p (gam U) := by
  unfold weightInner weightMass
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ U
  · simp [ZeroFreeHalfPlane.aevalEqRange, gam, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · simp [gam, Set.indicator_of_notMem hμ]

theorem matrixNonneg_42 {Δ' : Type} {Z' : MixedSampleSpace → Δ'} (hZ' : Loc Z') (t : ℝ≥0) {b e : ℕ → ℝ → ℝ≥0}
    (hb : MeasurableCondition n b) (he : MeasurableCondition n e) (hE : IsUniformLocal (pairVariables E₁ E₂)) (w : OnePoint (ZMod p)) :
    0 ≤ conePairing (t • entropyFiltration W Z') (labSpanRange S n b e E₁ E₂ w) := by
  have hl := (zModInfty (p := p) hE w).1
  have hu : SubmoduleMatrixSubmoduleSize (entropyFiltration W Z') := (submoduleMatrix_3 hZ').impMono hZ'
  have h1 := matrixBound (t • entropyFiltration W Z') (spanRange S n b (onePointZMod E₁ E₂ w)) (spanRange S n e (onePointZMod_2 E₁ E₂ w))
  have h2 := valuePos_11 S hb hl.computableGt hu
  have h3 := valuePos_11 S he hl.snd hu
  rw [matrixIdentity] at h2 h3
  rw [matrixIdentity_4, matrixIdentity_4] at h1
  have ht : (0 : ℝ) ≤ t := t.2
  have : 0 ≤ (t : ℝ) * conePairing (entropyFiltration W Z') (spanRange S n b (onePointZMod E₁ E₂ w)) +
      t * conePairing (entropyFiltration W Z') (spanRange S n e (onePointZMod_2 E₁ E₂ w)) := by positivity
  exact this.trans h1

theorem measurePrimeLeSubmonoidEnd_2 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (hUSubsetIcc : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (hvImpl : v ∉ N) (hF : MatrixCondition_2 E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : MixedSampleSpace → Δ'}
    (hZ' : Indep L Z') :
    m * (t * weightMass p (gam U)) + ((min t hi.toNNReal : ℝ≥0) : ℝ) * weightMass p (gam U) *
        (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (t • entropyFiltration W (pairVariables L Z')) (cardGam S n N U m E₁ E₂) := by
  have hlength := matrixIsUnitIffIsUnitDet hF hE
  rw [(entropyFiltration_pair_and_orthogonal_of_indep hZ').1, boxIdentity, spanRangeIdentity_24 S hW hlength.computableGt t]
  have hb := submonoidEnd.addBound_8 (cardGam S n N U m E₁ E₂) (onePointEmbedding (K := PrimeFieldClosure p) p v)
    (spanRange S n (coneInProof_2 n fun _ => t) L) (t • entropyFiltration W Z')
  have hgb : ∃ B : ℝ≥0, ∀ μ, gam U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [gam, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (hUSubsetIcc hμ).2
    · simp [gam, Set.indicator_of_notMem hμ]⟩
  have hg := cardLeMatrix S hW hU hUI hm hk hE (t • entropyFiltration W Z')
  have hpos : 0 ≤ (N.card : ℝ)⁻¹ * ∑ w ∈ N, conePairing (t • entropyFiltration W Z')
      (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => ?_)
    exact matrixNonneg_42 S hZ'.2.1 t (measurableConditionCone (measurableGam_4 hU) hgb (by omega))
      (measurableConditionCone (measurableGam_4 hU) hgb (by omega)) hE w
  have hpb := measurePrimeLeSubmonoidEnd S hW hU hUI hlo hUSubsetIcc hm hk hE hvImpl hF (r := fun _ => t) measurable_const
    ⟨t, fun _ => le_rfl⟩ (t := min t hi.toNNReal)
    (by rw [NNReal.coe_min, Real.coe_toNNReal _ hhi]; exact min_le_right _ _) (fun _ _ => min_le_left _ _)
  rw [measurePrimeIdentity_38 hUI] at hpb
  linarith


theorem measurableInProof_11 {d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (m : ℕ) (hd : ∀ w, Measurable (d w m)) :
    Measurable (toNNRealMin N d m) := by
  unfold toNNRealMin
  refine Measurable.real_toNNReal ((Finset.measurable_sum _ fun w _ => ?_).sub (measurable_const.mul measurable_id))
  exact (measurable_const.mul ((measurable_coe_nnreal_real.comp (hd w)).min measurable_id)).sub
    (measurable_coe_nnreal_real.comp (hd w))

omit [Fact p.Prime] in
theorem cardBound_93 (hW : IooCondition) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ}
    (hμ : μ ∈ windowRange p) : (toNNRealMin N d m μ : ℝ) ≤ N.card * p := by
  rw [hW.1 p] at hμ
  have hμ0 : 0 < μ := by linarith [hμ.1]
  have hμp : μ ≤ p := hμ.2.le
  unfold toNNRealMin
  rw [Real.coe_toNNReal']
  refine max_le ?_ (by positivity)
  have hs : ∑ w ∈ N, (2 * min (d w m μ : ℝ) μ - d w m μ) ≤ ∑ w ∈ N, (p : ℝ) :=
    Finset.sum_le_sum fun w _ => by
      have h1 := min_le_left (d w m μ : ℝ) μ
      have h2 := min_le_right (d w m μ : ℝ) μ
      linarith
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  linarith

theorem cardSumLeSum {a₁ c₁ a₂ c₂ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {δ : ℝ} (m : ℕ) (μ : ℝ)
    (hclImpl : ∀ w, |(a₁ w m μ : ℝ) - a₂ w m μ| ≤ δ ∧ |(c₁ w m μ : ℝ) - c₂ w m μ| ≤ δ) :
    |(toNNRealMin N (a₁ - c₁) m μ : ℝ) - toNNRealMin N (a₂ - c₂) m μ| ≤ N.card * (2 * δ) := by
  refine (coeToNNRealAbsMaxSubMaxLeAbs (N := N) (a₁ - c₁) (a₂ - c₂) m μ).trans ?_
  have : ∑ v ∈ N, |((a₁ - c₁) v m μ : ℝ) - (a₂ - c₂) v m μ| ≤ ∑ v ∈ N, 2 * δ :=
    Finset.sum_le_sum fun v _ => by
      simp only [Pi.sub_apply]
      have := nNRealCoeSubDef (a₁ v m μ) (c₁ v m μ) (a₂ v m μ) (c₂ v m μ)
      linarith [(hclImpl v).1, (hclImpl v).2]
  rw [Finset.sum_const, nsmul_eq_mul] at this
  exact this

theorem cardAbsNonneg {a₁ c₁ a₂ c₂ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {δ : ℝ} (m : ℕ) (μ : ℝ)
    (hclImpl : ∀ w, |(a₁ w m μ : ℝ) - a₂ w m μ| ≤ δ ∧ |(c₁ w m μ : ℝ) - c₂ w m μ| ≤ δ) :
    |(coneInProof_7 N a₁ c₁ m μ : ℝ) - coneInProof_7 N a₂ c₂ m μ| ≤ N.card * (2 * δ) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hclImpl OnePoint.infty).1
  by_cases hμ : μ ∈ windowRange p
  · simp only [coneInProof_7, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_ofNat]
    have hg := cardSumLeSum (N := N) m μ hclImpl
    have hS : |((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) - ((∑ v ∈ N, (a₂ v m μ + c₂ v m μ) : ℝ≥0) : ℝ)| ≤
        N.card * (2 * δ) := by
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∑ v ∈ N, |((a₁ v m μ : ℝ) + c₁ v m μ) - (a₂ v m μ + c₂ v m μ)| ≤ ∑ v ∈ N, 2 * δ :=
        Finset.sum_le_sum fun v _ => by
          have h1 := (hclImpl v).1
          have h2 := (hclImpl v).2
          calc |((a₁ v m μ : ℝ) + c₁ v m μ) - (a₂ v m μ + c₂ v m μ)|
              = |((a₁ v m μ : ℝ) - a₂ v m μ) + (c₁ v m μ - c₂ v m μ)| := by ring_nf
            _ ≤ |(a₁ v m μ : ℝ) - a₂ v m μ| + |(c₁ v m μ : ℝ) - c₂ v m μ| := abs_add_le _ _
            _ ≤ 2 * δ := by linarith
      rw [Finset.sum_const, nsmul_eq_mul] at this
      exact this
    have ht := nNRealCoeSubDef (∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) (toNNRealMin N (a₁ - c₁) m μ)
      (∑ v ∈ N, (a₂ v m μ + c₂ v m μ)) (toNNRealMin N (a₂ - c₂) m μ)
    rw [← sub_div, abs_div, abs_two]
    linarith
  · simp only [coneInProof_7, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero, abs_zero]
    positivity

theorem measurePrimeBound_2 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {subringMvPolynomial_2 expSym D : ℝ}
    (hCf : ∀ μ ∈ windowRange p, (f μ : ℝ) ≤ subringMvPolynomial_2) (hExpSymNonneg : ∀ μ ∈ windowRange p, (g μ : ℝ) ≤ expSym) (hD : 0 ≤ D)
    (h : ∀ μ ∈ windowRange p, (f μ : ℝ) ≤ g μ + D) :
    weightMass p (ZeroFreeHalfPlane.aevalEqRange p f) ≤ weightMass p (ZeroFreeHalfPlane.aevalEqRange p g) + D * (logMeasure p).real Set.univ := by
  unfold weightMass
  have hi := (integrableGtMeasure_6 hg hExpSymNonneg).add (integrable_const D)
  calc ∫ μ, (ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ) ∂logMeasure p ≤ ∫ μ, ((ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) + D) ∂logMeasure p := by
        refine integral_mono (integrableGtMeasure_6 hf hCf) hi fun μ => ?_
        by_cases hμ : μ ∈ windowRange p
        · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]; exact h μ hμ
        · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, hD]
    _ = ∫ μ, (ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) ∂logMeasure p + D * (logMeasure p).real Set.univ := by
        rw [integral_add (integrableGtMeasure_6 hg hExpSymNonneg) (integrable_const D), integral_const, smul_eq_mul, mul_comm]

theorem measurePrimeBound {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {subringMvPolynomial_2 expSym D : ℝ}
    (hCf : ∀ μ ∈ windowRange p, (f μ : ℝ) ≤ subringMvPolynomial_2) (hExpSymNonneg : ∀ μ ∈ windowRange p, (g μ : ℝ) ≤ expSym) (hD : 0 ≤ D)
    (h : ∀ μ ∈ windowRange p, (f μ : ℝ) ≤ g μ + D) (t : ℝ≥0) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal) ≤
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p g) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal) + D * t * (logMeasure p).real Set.univ := by
  unfold weightInner
  have hw : Measurable fun μ : ℝ => min t μ.toNNReal := measurable_const.min measurable_real_toNNReal
  have hwb : ∀ μ, (ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) ≤ t := fun μ => by
    by_cases hμ : μ ∈ windowRange p
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, NNReal.coe_min]; exact min_le_left _ _
    · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
  have hwmImpl : Measurable fun μ => (ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) :=
    measurable_coe_nnreal_real.comp (hw.indicator measurableSetInProof)
  have hprodImpl : ∀ {F : ℝ → ℝ≥0} (hF : Measurable F) {C : ℝ} (hC : ∀ μ ∈ windowRange p, (F μ : ℝ) ≤ C),
      Integrable (fun μ => ((ZeroFreeHalfPlane.aevalEqRange p F μ * ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ)) (logMeasure p) := by
    intro F hF C hC
    refine integrableMeasure_2 (p := p) ?_ (max C 0 * t) fun μ => ?_
    · simp only [NNReal.coe_mul]
      exact (measurable_coe_nnreal_real.comp (hF.indicator measurableSetInProof)).mul hwmImpl
    · simp only [NNReal.coe_mul, abs_mul, NNReal.abs_eq]
      refine mul_le_mul ?_ (hwb μ) (by positivity) (by positivity)
      by_cases hμ : μ ∈ windowRange p
      · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]; exact (hC μ hμ).trans (le_max_left _ _)
      · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
  have hi := (hprodImpl hg hExpSymNonneg).add (integrable_const (D * t))
  calc ∫ μ, ((ZeroFreeHalfPlane.aevalEqRange p f μ * ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ) ∂logMeasure p
        ≤ ∫ μ, (((ZeroFreeHalfPlane.aevalEqRange p g μ * ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ) + D * t) ∂logMeasure p := by
        refine integral_mono (hprodImpl hf hCf) hi fun μ => ?_
        simp only [NNReal.coe_mul]
        have hw0 : (0 : ℝ) ≤ ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => min t μ.toNNReal) μ := NNReal.coe_nonneg _
        by_cases hμ : μ ∈ windowRange p
        · have e1 : (ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ) = f μ := by simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
          have e2 : (ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) = g μ := by simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
          rw [e1, e2]
          have := h μ hμ
          have := hwb μ
          nlinarith
        · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
          positivity
    _ = _ := by
        rw [integral_add (hprodImpl hg hExpSymNonneg) (integrable_const _), integral_const, smul_eq_mul]
        simp only [NNReal.coe_mul]
        ring



theorem measurableLeC {a₁ c₁ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ w, MeasurableCondition n (a₁ w))
    (hc : ∀ w, MeasurableCondition n (c₁ w)) (m : ℕ) :
    Measurable (coneInProof_7 N a₁ c₁ m) ∧ ∃ C : ℝ, ∀ μ ∈ windowRange p, (coneInProof_7 N a₁ c₁ m μ : ℝ) ≤ C := by
  choose MatrixFrameConeData hOneLePow using fun w => (ha w).2.1
  choose Bc hBc using fun w => (hc w).2.1
  have hg := measurableInProof_11 (N := N) (d := a₁ - c₁) m fun w => ((ha w).1 m).sub ((hc w).1 m)
  refine ⟨?_, ⟨∑ w ∈ N, ((MatrixFrameConeData w : ℝ) + Bc w), fun μ hμ => ?_⟩⟩
  · unfold coneInProof_7
    refine Measurable.indicator ?_ measurableSetInProof
    have hs : Measurable fun μ => ∑ v ∈ N, (a₁ v m μ + c₁ v m μ) :=
      Finset.measurable_sum N fun w _ => ((ha w).1 m).add ((hc w).1 m)
    exact (hs.sub hg).div_const 2
  · simp only [coneInProof_7, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_ofNat]
    have h1 : ((((∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) - toNNRealMin N (a₁ - c₁) m μ : ℝ≥0)) : ℝ) ≤
        ((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 tsub_le_self
    have h2 : ((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) ≤ ∑ w ∈ N, ((MatrixFrameConeData w : ℝ) + Bc w) := by
      push_cast
      exact Finset.sum_le_sum fun w _ => add_le_add (NNReal.coe_le_coe.2 (hOneLePow w m μ))
        (NNReal.coe_le_coe.2 (hBc w m μ))
    have h3 : (0 : ℝ) ≤ ((((∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) - toNNRealMin N (a₁ - c₁) m μ : ℝ≥0)) : ℝ) :=
      NNReal.coe_nonneg _
    linarith


end ZeroFreeHalfPlane.CoeMinMeasurableCoeNnrealRealTheory
