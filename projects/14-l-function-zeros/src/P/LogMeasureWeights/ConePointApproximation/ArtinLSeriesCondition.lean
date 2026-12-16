module
public import P.LogMeasureWeights.ConePointApproximation.ExistsOnePointSubfield
public import P.LogMeasureWeights.ConePointAverages.DistLeCard
public import P.LogMeasureWeights.WeightFamilyBounds.RangeToNNReal
public import P.LogMeasureWeights.ConePointApproximation.SpanRangeEqZero
public import P.PrimeDigitModels.WeightApproximation.CardGam
public import P.LogMeasureWeights.ConePointApproximation.ConeRange

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.BoxTileEstimates.LeCardSdiffZeroTsubTheory
open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense]

theorem subfieldSubmonoidEnd_2 (N : Finset (OnePoint (ZMod p))) (z ℓ : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, SubmoduleMatrixSubmoduleSize e ∧ z v = ℓ v ⊞₂ e) (η : MonotoneCharZeroCondition p W.M) (hfin : η.MatrixSubmonoidEndCondition)
    (hMatrixNonneg_4 : ∀ u : W.M.F, SubmoduleMatrixSubmoduleSize u → 0 ≤ conePairing (submonoidEnd.coeffEqSupport _ u) η) (s : OnePoint (ZMod p)) (x : W.M.F) {d : ℝ}
    (hd : dist (η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s)) x ≤ d) :
    submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => ℓ (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) η -
        radius (fibZMod p N z s) * d ≤ conePairing (fibZMod p N z s) x := by
  have h1 : submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => ℓ (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) η ≤
      submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) η := by
    unfold submonoidEnd.TotalDegreeTopCondition
    rw [Finset.sum_map, Finset.sum_map]
    simp only [OnePointMeasurableRealToNNRealTheory.invFunEqU]
    refine sub_le_sub_right (Finset.sum_le_sum fun v hvImpl => ?_) _
    obtain ⟨e, he, hSubringMemDep⟩ := hz v hvImpl
    rw [hSubringMemDep]
    have hb := submonoidEnd.addBound_8 η (onePointEmbedding (K := PrimeFieldClosure p) p v) (ℓ v) e
    linarith [hMatrixNonneg_4 e he]
  have h2 := (submonoidEnd_4 N z).le η hfin
  have h3 := submonoidEnd.matrixBound_5 η (subfieldInvFun N z) (onePointEmbedding (K := PrimeFieldClosure p) p s)
  rw [subfieldSubmoduleIdentity] at h3
  have h4 := (le_abs_self _).trans (ArithmeticProofFramework.RadialMetricAction.matrixLeDist_2 (fibZMod p N z s) (η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s)) x)
  have h5 := mul_le_mul_of_nonneg_left hd (valueNonneg (fibZMod p N z s))
  have h6Impl := matrixIdentity (η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s)) (fibZMod p N z s)
  linarith

open ArtinLSeries.BoxTileEstimates.ClauseZeroTsubTheory

variable {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

theorem fIffLeMatrix (hW : IooCondition) {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (hac : ∀ m, ∀ μ ∈ windowRange p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (ha1Impl : ∀ m μ, a m μ ≤ 1)
    {σ lo hi : ℝ≥0} (hσ : σ ≤ lo) (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : IsUniformLocal (pairVariables E₁ E₂)) (hn : 0 < n)
    (N : Finset (OnePoint (ZMod p))) (fIff : OnePoint (ZMod p) → Fin 3)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, SubmoduleMatrixSubmoduleSize e ∧
      z v = labSpanRange S n (coneInProof_21 n σ lo hi a (fIff v)) (artinLSeries_38 σ c (fIff v)) E₁ E₂ v ⊞₂ e)
    (s : OnePoint (ZMod p)) (hhs : 8 * √(n : ℝ) * radius (fibZMod p N z s) ≤ p) :
    ∑ v ∈ N, coneRange_2 p n σ lo hi a c (fIff v) -
        ∑ m ∈ Finset.range n, ∫ μ in windowRange p, ((a m μ : ℝ) - c m μ) * μ ∂logMeasure p - 2 ≤
      conePairing (fibZMod p N z s) (labSpanRange S n a c E₁ E₂ s) := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hLeTransIdentity_25 : (1 : ℝ) ≤ hi := by exact_mod_cast hlo.trans hlh
  have hk0Impl : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have hP : 16 * ((N.card : ℝ) + 1) ≤ p := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h2 : 16 * ((N.card : ℝ) + 1) ≤ 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi := by
      have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * hi := by nlinarith
      nlinarith
    linarith
  set N' : Finset (OnePoint (ZMod p)) :=
    (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p))) \ N with hN'
  have hCardEqBy_57 : (p : ℝ) - N.card ≤ N'.card := by
    have h1 : (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p))).card = p := by
      rw [Finset.card_image_of_injective _ OnePoint.coe_injective, Finset.card_univ, ZMod.card]
    have h2 := Finset.le_card_sdiff N (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p)))
    rw [h1] at h2
    have h3 : (p : ℝ) - N.card ≤ ((p - N.card : ℕ) : ℝ) := by
      rcases le_total N.card p with hkp | hkp
      · rw [Nat.cast_sub hkp]
      · have : (p : ℝ) ≤ N.card := by exact_mod_cast hkp
        linarith [Nat.cast_nonneg (α := ℝ) (p - N.card)]
    calc (p : ℝ) - N.card ≤ ((p - N.card : ℕ) : ℝ) := h3
      _ ≤ N'.card := by exact_mod_cast h2
  have hCardIdentity_58 : (0 : ℝ) < N'.card := by linarith
  have hCardEqBy_52 : 3 ≤ N'.card := by
    have : (3 : ℝ) ≤ N'.card := by linarith
    exact_mod_cast this
  set δ : ℝ := 1 / (4 * ((N.card : ℝ) + 1) * (radius (fibZMod p N z s) + 1)) with hAddIdentity_8
  have sqrtLog_7 := valueNonneg (fibZMod p N z s)
  have hδ : 0 < δ := by positivity
  have hz0Impl : MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have haJ : ∀ j, MeasurableCondition n (coneInProof_21 n σ lo hi a j) := by
    intro j
    fin_cases j
    · exact ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.measurableCondition_7 σ ha
    · exact MeasurableSetConeTheory.LeTsubOfAddLeRightZeroTsubTheory.measurableConditionGt_2 n lo
    · exact MeasurableSetConeTheory.LeTsubOfAddLeRightZeroTsubTheory.measurableConditionGt_2 n hi
  have hcJ : ∀ j, MeasurableCondition n (artinLSeries_38 σ c j) := by
    intro j
    fin_cases j
    · exact ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.measurableCondition_7 σ hc
    · exact hz0Impl
    · exact hz0Impl
  have hρ : ∀ j m, Measurable (minToNNReal σ lo hi a c j m) ∧
      ∀ μ ∈ windowRange p, (minToNNReal σ lo hi a c j m μ : ℝ) ≤ μ := by
    intro j m
    refine ⟨measurableInProof_14 ha hc j m, fun μ hμ => ?_⟩
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
      have h := hμ
      unfold windowRange at h
      exact h
    have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
    fin_cases j
    · show ((σ * (a m μ - c m μ) : ℝ≥0) : ℝ) ≤ μ
      by_cases h0 : a m μ = 0
      · rw [h0, zero_tsub, mul_zero, NNReal.coe_zero]
        exact hμ0
      · have h1 := (hsupp m μ h0).1
        have h2 : σ * (a m μ - c m μ) ≤ lo :=
          (mul_le_of_le_one_right zero_le (tsub_le_self.trans (ha1Impl m μ))).trans hσ
        have h3 : ((σ * (a m μ - c m μ) : ℝ≥0) : ℝ) ≤ lo := by exact_mod_cast h2
        linarith
    · show ((min lo μ.toNNReal : ℝ≥0) : ℝ) ≤ μ
      calc ((min lo μ.toNNReal : ℝ≥0) : ℝ) ≤ (μ.toNNReal : ℝ) := by exact_mod_cast min_le_right _ _
        _ = μ := Real.coe_toNNReal _ hμ0
    · show ((min hi μ.toNNReal : ℝ≥0) : ℝ) ≤ μ
      calc ((min hi μ.toNNReal : ℝ≥0) : ℝ) ≤ (μ.toNNReal : ℝ) := by exact_mod_cast min_le_right _ _
        _ = μ := Real.coe_toNNReal _ hμ0
  have continuousInProof_99 : ∀ j m, ∀ μ ∈ windowRange p, c m μ < a m μ →
      artinLSeries_38 σ c j m μ + minToNNReal σ lo hi a c j m μ ≤ coneInProof_21 n σ lo hi a j m μ := by
    intro j m μ _ hlt
    have hmn : m < n := by
      by_contra hmn
      have h0 : a m μ = 0 := by rw [ha.2.2.2 m (not_lt.1 hmn)]; rfl
      rw [h0] at hlt
      exact (not_lt.2 zero_le) hlt
    fin_cases j
    · show σ * c m μ + σ * (a m μ - c m μ) ≤ σ * a m μ
      rw [← mul_add, add_tsub_cancel_of_le hlt.le]
    · show (0 : ℝ≥0) + min lo μ.toNNReal ≤ coneInProof_2 n (fun _ => lo) m μ
      simp [coneInProof_2, hmn]
    · show (0 : ℝ≥0) + min hi μ.toNNReal ≤ coneInProof_2 n (fun _ => hi) m μ
      simp [coneInProof_2, hmn]
  have flatAlgebraMap : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ windowRange p, minToNNReal σ lo hi a c j m μ ≤ t ∧
      t ≤ coneInProof_21 n σ lo hi a j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ windowRange p, artinLSeries_38 σ c j m μ ≤ coneInProof_21 n σ lo hi a j m μ ∧
        coneInProof_21 n σ lo hi a j (m + 1) μ ≤ artinLSeries_38 σ c j m μ := by
    intro j
    fin_cases j
    · right
      intro m μ hμ
      exact ⟨mul_le_mul_of_nonneg_left (hac m μ hμ).1 zero_le, mul_le_mul_of_nonneg_left (hac m μ hμ).2 zero_le⟩
    · left
      refine ⟨lo, fun m μ _ => ⟨min_le_left _ _, ?_⟩⟩
      show lo ≤ coneInProof_2 n (fun _ => lo) (n - 1) μ
      simp [coneInProof_2, show n - 1 < n by omega]
    · left
      refine ⟨hi, fun m μ _ => ⟨min_le_left _ _, ?_⟩⟩
      show hi ≤ coneInProof_2 n (fun _ => hi) (n - 1) μ
      simp [coneInProof_2, show n - 1 < n by omega]
  obtain ⟨η, hfin, -, hSLeUniv, -, hMatrixNonneg_4, -, -, hdegImpl⟩ := existsOnePointSubfield S hW hCardEqBy_52 ha hc hac hE hδ
    (coneInProof_21 n σ lo hi a) (artinLSeries_38 σ c) (minToNNReal σ lo hi a c) haJ hcJ hρ continuousInProof_99 flatAlgebraMap
  have hD := hdegImpl N Finset.disjoint_sdiff fIff (fun v => onePointZMod E₁ E₂ v) (fun v => onePointZMod_2 E₁ E₂ v)
    (fun v _ => ZeroFreeHalfPlane.matrixCondition_28 E₁ E₂ v)
  have hC := subfieldSubmonoidEnd_2 N z (fun v => labSpanRange S n (coneInProof_21 n σ lo hi a (fIff v)) (artinLSeries_38 σ c (fIff v)) E₁ E₂ v) hz
    η hfin hMatrixNonneg_4 s (labSpanRange S n a c E₁ E₂ s) (hSLeUniv s)
  have hC' : submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => spanRange S n (coneInProof_21 n σ lo hi a
        (fIff (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))) (onePointZMod E₁ E₂ (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) ⊞₂
      spanRange S n (artinLSeries_38 σ c (fIff (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)))
        (onePointZMod_2 E₁ E₂ (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))) η -
      radius (fibZMod p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * cardEqT p n (a - c) (a - c)) + δ) ≤
      conePairing (fibZMod p N z s) (labSpanRange S n a c E₁ E₂ s) := hC
  have hclImpl : ∑ v ∈ N, (coneRange_2 p n σ lo hi a c (fIff v) - 4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) ≤
      ∑ v ∈ N, (cardEqT p n (coneInProof_21 n σ lo hi a (fIff v) + artinLSeries_38 σ c (fIff v)) c +
        ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (artinLSeries_38 σ c (fIff v) m + minToNNReal σ lo hi a c (fIff v) m))
          (ZeroFreeHalfPlane.aevalEqRange p (a m - c m)) -
        4 * n * (N'.card : ℝ)⁻¹ *
          ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (minToNNReal σ lo hi a c (fIff v) m)) (ZeroFreeHalfPlane.aevalEqRange p (a m - c m))) :=
    Finset.sum_le_sum fun v _ => coneRangeLeRange ha hc hac ha1Impl hσ hlo hlh hhi hsupp (fIff v) (by positivity)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hclImpl
  have hG := subLeN (p := p) ha hc ha1Impl hlo hlh hhi hsupp
  have e1 : (N.card : ℝ) * (4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) ≤ 1 / 2 := by
    have h1 : (N.card : ℝ) * (4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) = 4 * ((n : ℝ) ^ 2 * hi * N.card) / N'.card := by
      field_simp
    rw [h1, div_le_iff₀ hCardIdentity_58]
    have h2 : 0 ≤ (n : ℝ) ^ 2 * hi := by positivity
    linarith
  have e2 : (N.card : ℝ) * δ ≤ 1 / 4 := by
    rw [hAddIdentity_8, mul_one_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ radius (fibZMod p N z s) + 1 by linarith)
      (show (0 : ℝ) ≤ (N.card : ℝ) + 1 by linarith)]
  have e3Impl : radius (fibZMod p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * cardEqT p n (a - c) (a - c)) + δ) ≤ 5 / 8 := by
    have hs1 : √(2 * cardEqT p n (a - c) (a - c)) ≤ √2 * √(n : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hs2Impl : √(2 : ℝ) ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hsn := Real.sqrt_nonneg (n : ℝ)
    have hEquivIdentity : √(2 * cardEqT p n (a - c) (a - c)) ≤ 3 / 2 * √(n : ℝ) :=
      hs1.trans (mul_le_mul_of_nonneg_right hs2Impl hsn)
    have h4 : radius (fibZMod p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * cardEqT p n (a - c) (a - c))) ≤
        3 / 2 * (radius (fibZMod p N z s) * √(n : ℝ)) / N'.card := by
      rw [le_div_iff₀ hCardIdentity_58]
      have h5 := mul_le_mul_of_nonneg_left hEquivIdentity sqrtLog_7
      have h6Impl : radius (fibZMod p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * cardEqT p n (a - c) (a - c))) * N'.card =
          radius (fibZMod p N z s) * √(2 * cardEqT p n (a - c) (a - c)) := by
        field_simp
      rw [h6Impl]
      linarith
    have h7 : 3 / 2 * (radius (fibZMod p N z s) * √(n : ℝ)) / N'.card ≤ 3 / 8 := by
      rw [div_le_iff₀ hCardIdentity_58]
      linarith
    have h8Impl : radius (fibZMod p N z s) * δ ≤ 1 / 4 := by
      rw [hAddIdentity_8, mul_one_div, div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (N.card : ℝ) + 1 by linarith)
        (show (0 : ℝ) ≤ radius (fibZMod p N z s) + 1 by linarith)]
    rw [mul_add]
    linarith
  linarith

end ArtinLSeries.BoxTileEstimates.LeCardSdiffZeroTsubTheory

namespace ArtinLSeries.BoxTileEstimates
open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

def artinLSeries_11 (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ := cardEqT p n a a + cardEqT p n c c

def rangeMeasure_2 (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in windowRange p, ((a m μ : ℝ) - c m μ) * μ ∂logMeasure p

def ArtinLSeriesCondition_16 (a c : ℕ → ℝ → ℝ≥0) (σ : ℝ≥0) (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → W.M.F) : Prop :=
  ∀ v ∈ N, ∃ e : W.M.F, SubmoduleMatrixSubmoduleSize e ∧ z v = labSpanRange S n (σ • a) (σ • c) E₁ E₂ v ⊞₂ e

theorem onePointZMod_38 (hW : IooCondition) {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (hac : ∀ m, ∀ μ ∈ windowRange p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (ha1Impl : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (hOnePointNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ArtinLSeriesCondition_16 S (E₁ := E₁) (E₂ := E₂) a c σ N z) (s : OnePoint (ZMod p)) (hs : s ∉ N)
    (hhs : 8 * √(n : ℝ) * radius (fibZMod p N z s) ≤ p) :
    N.card * σ * artinLSeries_11 p n a c - rangeMeasure_2 p n a c - 2 ≤ conePairing (fibZMod p N z s) (labSpanRange S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : labSpanRange S 0 a c E₁ E₂ s = 0 := by
      unfold labSpanRange lab
      rw [ZeroFreeHalfPlane.Cone.MeasurableConstEqvTheory.spanRangeEqZero_2, ZeroFreeHalfPlane.Cone.MeasurableConstEqvTheory.spanRangeEqZero_2, boxEqTop]
    rw [hl]
    simp [artinLSeries_11, rangeMeasure_2, cardEqT]
  · have hp' : 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi ≤ p := by
      have : 0 ≤ 16 * (n : ℝ) ^ 2 * hi := by positivity
      nlinarith
    have h := LeCardSdiffZeroTsubTheory.fIffLeMatrix S hW ha hc hac ha1Impl hσ hlo hlh hhi hsupp hE hn N (fun _ => 0) hp' z
      (fun v hvImpl => hz v hvImpl) s hhs
    rw [Finset.sum_const, nsmul_eq_mul] at h
    have hg : ClauseZeroTsubTheory.coneRange_2 p n σ lo hi a c 0 = σ * artinLSeries_11 p n a c := rfl
    rw [hg] at h
    unfold rangeMeasure_2
    linarith

open Classical in
theorem zModOnePoint_7 (hW : IooCondition) {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (hac : ∀ m, ∀ μ ∈ windowRange p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (ha1Impl : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (hOnePointNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ArtinLSeriesCondition_16 S (E₁ := E₁) (E₂ := E₂) a c σ N z) (v₀ : ZMod p) (hv₀ : (v₀ : OnePoint (ZMod p)) ∉ N)
    (hz₀ : ∃ e : W.M.F, SubmoduleMatrixSubmoduleSize e ∧
      z v₀ = labSpanRange S n (coneInProof_2 n fun _ => lo) 0 E₁ E₂ v₀ ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert (v₀ : OnePoint (ZMod p)) N)
    (hhs : 8 * √(n : ℝ) * radius (fibZMod p (insert (v₀ : OnePoint (ZMod p)) N) z s) ≤ p) :
    N.card * σ * artinLSeries_11 p n a c - rangeMeasure_2 p n a c + lo * eNNRealLeMetric p n a - 2 ≤
      conePairing (fibZMod p (insert (v₀ : OnePoint (ZMod p)) N) z s) (labSpanRange S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : labSpanRange S 0 a c E₁ E₂ s = 0 := by
      unfold labSpanRange lab
      rw [ZeroFreeHalfPlane.Cone.MeasurableConstEqvTheory.spanRangeEqZero_2, ZeroFreeHalfPlane.Cone.MeasurableConstEqvTheory.spanRangeEqZero_2, boxEqTop]
    rw [hl]
    simp [artinLSeries_11, rangeMeasure_2, cardEqT, ZeroFreeHalfPlane.Cone.eNNRealLeMetric]
  · have hcard : (insert (v₀ : OnePoint (ZMod p)) N).card = N.card + 1 := Finset.card_insert_of_notMem hv₀
    have hp' : 16 * (n : ℝ) ^ 2 * ((insert (v₀ : OnePoint (ZMod p)) N).card + 1) * hi ≤ p := by
      rw [hcard]
      push_cast
      linarith
    obtain ⟨fIff, hOneBound_32⟩ : ∃ fIff : OnePoint (ZMod p) → Fin 3, ∀ v, fIff v = if v = (v₀ : OnePoint (ZMod p)) then 1 else 0 :=
      ⟨_, fun _ => rfl⟩
    have hz' : ∀ v ∈ insert (v₀ : OnePoint (ZMod p)) N, ∃ e : W.M.F, SubmoduleMatrixSubmoduleSize e ∧
        z v = labSpanRange S n (ClauseZeroTsubTheory.coneInProof_21 n σ lo hi a (fIff v)) (ClauseZeroTsubTheory.artinLSeries_38 σ c (fIff v)) E₁ E₂ v ⊞₂ e := by
      intro v hvImpl
      rcases Finset.mem_insert.1 hvImpl with rfl | hNMembership
      · rw [hOneBound_32, if_pos rfl]
        exact hz₀
      · have hNeInProof : v ≠ (v₀ : OnePoint (ZMod p)) := fun h => hv₀ (h ▸ hNMembership)
        rw [hOneBound_32, if_neg hNeInProof]
        exact hz v hNMembership
    have h := LeCardSdiffZeroTsubTheory.fIffLeMatrix S hW ha hc hac ha1Impl hσ hlo hlh hhi hsupp hE hn
      (insert (v₀ : OnePoint (ZMod p)) N) fIff hp' z hz' s hhs
    rw [Finset.sum_insert hv₀] at h
    have hs : ∑ v ∈ N, ClauseZeroTsubTheory.coneRange_2 p n σ lo hi a c (fIff v) = ∑ _v ∈ N, ClauseZeroTsubTheory.coneRange_2 p n σ lo hi a c 0 :=
      Finset.sum_congr rfl fun v hNMembership => by rw [hOneBound_32, if_neg (fun h : v = (v₀ : OnePoint (ZMod p)) => hv₀ (h ▸ hNMembership))]
    have h0 : ClauseZeroTsubTheory.coneRange_2 p n σ lo hi a c 0 = σ * artinLSeries_11 p n a c := rfl
    have h1 : ClauseZeroTsubTheory.coneRange_2 p n σ lo hi a c (fIff (v₀ : OnePoint (ZMod p))) = lo * ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n a := by
      rw [hOneBound_32, if_pos rfl]
      rfl
    rw [hs, Finset.sum_const, nsmul_eq_mul, h0, h1] at h
    unfold rangeMeasure_2
    linarith

open Classical in
theorem onePointInfty_9 (hW : IooCondition) {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (hac : ∀ m, ∀ μ ∈ windowRange p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (ha1Impl : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (hOnePointNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ArtinLSeriesCondition_16 S (E₁ := E₁) (E₂ := E₂) a c σ N z)
    (hzi : ∃ e : W.M.F, SubmoduleMatrixSubmoduleSize e ∧
      z OnePoint.infty = labSpanRange S n (coneInProof_2 n fun _ => hi) 0 E₁ E₂ OnePoint.infty ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert OnePoint.infty N)
    (hhs : 8 * √(n : ℝ) * radius (fibZMod p (insert OnePoint.infty N) z s) ≤ p) :
    N.card * σ * artinLSeries_11 p n a c + hi * eNNRealLeMetric p n c - 2 ≤
      conePairing (fibZMod p (insert OnePoint.infty N) z s) (labSpanRange S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : labSpanRange S 0 a c E₁ E₂ s = 0 := by
      unfold labSpanRange lab
      rw [ZeroFreeHalfPlane.Cone.MeasurableConstEqvTheory.spanRangeEqZero_2, ZeroFreeHalfPlane.Cone.MeasurableConstEqvTheory.spanRangeEqZero_2, boxEqTop]
    rw [hl]
    simp [artinLSeries_11, rangeMeasure_2, cardEqT, ZeroFreeHalfPlane.Cone.eNNRealLeMetric]
  · have hcard : (insert OnePoint.infty N).card = N.card + 1 := Finset.card_insert_of_notMem hOnePointNotMemN
    have hp' : 16 * (n : ℝ) ^ 2 * ((insert OnePoint.infty N).card + 1) * hi ≤ p := by
      rw [hcard]
      push_cast
      linarith
    obtain ⟨fIff, hOneBound_32⟩ : ∃ fIff : OnePoint (ZMod p) → Fin 3, ∀ v, fIff v = if v = OnePoint.infty then 2 else 0 :=
      ⟨_, fun _ => rfl⟩
    have hz' : ∀ v ∈ insert OnePoint.infty N, ∃ e : W.M.F, SubmoduleMatrixSubmoduleSize e ∧
        z v = labSpanRange S n (ClauseZeroTsubTheory.coneInProof_21 n σ lo hi a (fIff v)) (ClauseZeroTsubTheory.artinLSeries_38 σ c (fIff v)) E₁ E₂ v ⊞₂ e := by
      intro v hvImpl
      rcases Finset.mem_insert.1 hvImpl with rfl | hNMembership
      · rw [hOneBound_32, if_pos rfl]
        exact hzi
      · have hNeInProof : v ≠ OnePoint.infty := fun h => hOnePointNotMemN (h ▸ hNMembership)
        rw [hOneBound_32, if_neg hNeInProof]
        exact hz v hNMembership
    have h := LeCardSdiffZeroTsubTheory.fIffLeMatrix S hW ha hc hac ha1Impl hσ hlo hlh hhi hsupp hE hn
      (insert OnePoint.infty N) fIff hp' z hz' s hhs
    rw [Finset.sum_insert hOnePointNotMemN] at h
    have hs : ∑ v ∈ N, ClauseZeroTsubTheory.coneRange_2 p n σ lo hi a c (fIff v) = ∑ _v ∈ N, ClauseZeroTsubTheory.coneRange_2 p n σ lo hi a c 0 :=
      Finset.sum_congr rfl fun v hNMembership => by rw [hOneBound_32, if_neg (fun h : v = OnePoint.infty => hOnePointNotMemN (h ▸ hNMembership))]
    have h0 : ClauseZeroTsubTheory.coneRange_2 p n σ lo hi a c 0 = σ * artinLSeries_11 p n a c := rfl
    have h1 : ClauseZeroTsubTheory.coneRange_2 p n σ lo hi a c (fIff OnePoint.infty) =
        hi * ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n c + ∑ m ∈ Finset.range n, ∫ μ in windowRange p, ((a m μ : ℝ) - c m μ) * μ ∂logMeasure p := by
      rw [hOneBound_32, if_pos rfl]
      rfl
    rw [hs, Finset.sum_const, nsmul_eq_mul, h0, h1] at h
    linarith

end ArtinLSeries.BoxTileEstimates
