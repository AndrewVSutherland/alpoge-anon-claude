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
public import P.LogMeasureWeights.ConePointAverages.MeasurableLeC
public import P.LogMeasureWeights.ConePointAverages.MeasurePrimeLeMin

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


def rangeInProof_6 (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, weightMass p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N (a - c) m))

set_option maxHeartbeats 800000 in
theorem existsOnePointZMod (hW : IooCondition) (ha : ∀ w, MeasurableCondition n (a w)) (hc : ∀ w, MeasurableCondition n (c w))
    (hac : ∀ w m, ∀ μ ∈ windowRange p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ) (hk : 3 ≤ N.card)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (hvImpl : v ∉ N) (hF : MatrixCondition_2 E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : MixedSampleSpace → Δ'}
    (hZ' : Indep L Z') :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ)
      (a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0),
      (∀ i, MeasurableSet (U i)) → Pairwise (Function.onFun Disjoint U) → (⋃ i, U i) = windowRange p →
      (∀ i, ∃ lo : ℝ, 0 < lo ∧ U i ⊆ Set.Icc lo ((1 + δ) * lo)) →
      (∀ w, MeasurableCondition n (a' w) ∧ MeasurableCondition n (c' w)) →
      (∀ w m, ∀ μ ∈ windowRange p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ) →
      (∀ w m, ∀ μ ∈ windowRange p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ) →
      (∀ m, n ≤ m → γ m = 0) → MeasurableCondition n φ →
      (∀ m, ∀ μ ∈ windowRange p, (1 - 2 * (N.card : ℝ≥0)⁻¹) * gam_6 U γ m μ = toNNRealMin N (a' - c') m μ ∧
        rangeFilter_2 n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * gam_6 U γ m μ = coneInProof_7 N a' c' m μ) →
      t * eNNRealLeMetric p n (coneInProof_7 N a c) +
          ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N (a - c) m)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal) +
          N.card * t * conePairing (entropyFiltration W (pairVariables L Z')) y₀ - 3 * t * rangeInProof_6 p n N a c / (N.card - 2) - K * δ ≤
        ∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
            submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (t • entropyFiltration W (pairVariables L Z')) (cardGam S n N (U q.2) q.1 E₁ E₂) +
          conePairing (t • entropyFiltration W (pairVariables L Z')) (labSpanRange S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) +
          conePairing (t • entropyFiltration W (pairVariables L Z')) ((N.card : ℝ≥0) • y₀) := by
  classical
  set k : ℝ := (N.card : ℝ) with hLogHeight_12
  set Λ : ℝ := (logMeasure p).real Set.univ with expInProof_162
  set G : ℝ := rangeInProof_6 p n N a c with hGdef
  have hk3 : (3 : ℝ) ≤ k := by rw [hLogHeight_12]; exact_mod_cast hk
  have hValueNonneg_23 : 0 ≤ Λ := measureReal_nonneg
  have ht0Impl : (0 : ℝ) ≤ t := t.2
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨10 * t * n * k * Λ + t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ), ?_⟩
  intro δ hδ hδ1 ι _ U a' c' γ φ measurableSetInProof_34 hUdImpl hUc hLogEqBy_26 hst hAddLeA hclImpl hγ hφ hrel
  have hUI : ∀ i, U i ⊆ windowRange p := fun i => hUc ▸ Set.subset_iUnion U i
  choose lo hLoNonneg_2 hlo using hLogEqBy_26
  have ha' : ∀ w, MeasurableCondition n (a' w) := fun w => (hst w).1
  have hc' : ∀ w, MeasurableCondition n (c' w) := fun w => (hst w).2
  set e : ℝ := k⁻¹ with hedef
  have he0 : 0 ≤ e := by positivity
  have mvPolynomialOptionEquivPolynomial : e * k = 1 := by rw [hedef]; field_simp
  have hExpIdentity_2 : 3 * e ≤ 1 := by
    have : e * 3 ≤ e * k := mul_le_mul_of_nonneg_left hk3 he0
    linarith
  have heR : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = e := by simp [hedef, hLogHeight_12]
  have h2InProof_5 : 2 * (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; rw [← hLogHeight_12, ← hedef]; linarith
  have hcR : ((1 - 2 * (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 - 2 * e := by
    rw [NNReal.coe_sub h2InProof_5]; push_cast; rw [← hLogHeight_12, ← hedef]
  set hi : ι → ℝ := fun i => (1 + δ) * lo i with sumProduct_2
  set ℓ : ι → ℝ := fun i => weightMass p (gam (U i)) with contDiffAtInProof_19
  set tiImpl : ι → ℝ := fun i => ((min t (hi i).toNNReal : ℝ≥0) : ℝ) with minToNNReal_3
  have hValueNonneg_25 : ∀ i, 0 ≤ ℓ i := fun i => integral_nonneg fun μ => NNReal.coe_nonneg _
  have hti : ∀ i, 0 ≤ tiImpl i ∧ tiImpl i ≤ t := fun i => ⟨NNReal.coe_nonneg _, by
    simp only [minToNNReal_3, NNReal.coe_min]; exact min_le_left _ _⟩
  have hMem_28 : ∀ i, ∀ μ ∈ U i, μ ≤ hi i := fun i μ hμ => (hlo i hμ).2
  have hHiNonneg : ∀ i, 0 ≤ hi i := fun i => by simp only [sumProduct_2]; nlinarith [hLoNonneg_2 i]
  have hρ : ∀ i, 0 ≤ 1 - lo i / hi i ∧ 1 - lo i / hi i ≤ δ := fun i => by
    have hl := hLoNonneg_2 i
    have hq : lo i / hi i = 1 / (1 + δ) := by
      simp only [sumProduct_2]; field_simp
    rw [hq]
    constructor
    · rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · have h1 : 1 - δ ≤ 1 / (1 + δ) := by rw [le_div_iff₀ (by linarith)]; nlinarith
      linarith
  set x : W.M.F := t • entropyFiltration W (pairVariables L Z') with hxdef
  have hpiece : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (γ q.1 q.2 : ℝ) * (q.1 * t * ℓ q.2 + tiImpl q.2 * ℓ q.2 * (1 - 3 * e)) -
          (γ q.1 q.2 : ℝ) * (t * ℓ q.2 * (2 * n + 1) * δ) ≤
        (γ q.1 q.2 : ℝ) * submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) x (cardGam S n N (U q.2) q.1 E₁ E₂) := by
    intro q hq
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    have h := measurePrimeLeSubmonoidEnd_2 S (N := N) hW (measurableSetInProof_34 q.2) (hUI q.2) (hLoNonneg_2 q.2) (hHiNonneg q.2) (hlo q.2) hm hk hE hvImpl hF t hZ'
    rw [← hLogHeight_12, ← hedef] at h
    have hValueNonneg_24 : (0 : ℝ) ≤ γ q.1 q.2 := (γ q.1 q.2).2
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hValueNonneg_24
    have hm' : (q.1 : ℝ) + 1 ≤ n := by exact_mod_cast hm
    have hb : tiImpl q.2 * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2)) ≤ t * ℓ q.2 * (2 * n + 1) * δ := by
      have h1 : (2 * (q.1 : ℝ) + 1) * (1 - lo q.2 / hi q.2) ≤ (2 * n + 1) * δ :=
        mul_le_mul (by linarith) (hρ q.2).2 (hρ q.2).1 (by linarith)
      have h2 : 0 ≤ (2 * (q.1 : ℝ) + 1) * (1 - lo q.2 / hi q.2) := mul_nonneg (by positivity) (hρ q.2).1
      calc tiImpl q.2 * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2))
          ≤ t * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hti q.2).2 (hValueNonneg_25 q.2)) h2
        _ ≤ t * ℓ q.2 * ((2 * n + 1) * δ) := mul_le_mul_of_nonneg_left h1 (mul_nonneg ht0Impl (hValueNonneg_25 q.2))
        _ = t * ℓ q.2 * (2 * n + 1) * δ := by ring
    simp only [contDiffAtInProof_19, minToNNReal_3] at h hb ⊢
    linarith
  have hSummableNormMulPowIdentity := Finset.sum_le_sum hpiece
  rw [Finset.sum_sub_distrib] at hSummableNormMulPowIdentity
  set Q := Finset.range n ×ˢ (Finset.univ : Finset ι) with hQ
  set subringInProof_5 : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (q.1 * ℓ q.2) with subringInProof_517
  set S0 : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * ℓ q.2 with eraseInProof_19
  set St : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * tiImpl q.2 * ℓ q.2 with sumProduct
  have hP1 : ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (q.1 * t * ℓ q.2 + tiImpl q.2 * ℓ q.2 * (1 - 3 * e)) =
      t * subringInProof_5 + (1 - 3 * e) * St := by
    rw [subringInProof_517, sumProduct, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hP2 : ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (t * ℓ q.2 * (2 * n + 1) * δ) = t * (2 * n + 1) * δ * S0 := by
    rw [eraseInProof_19, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hP1, hP2] at hSummableNormMulPowIdentity
  have hSumNonnegIdentity_5 : 0 ≤ S0 := Finset.sum_nonneg fun q _ => mul_nonneg (γ q.1 q.2).2 (hValueNonneg_25 q.2)
  have hMulEqBy_112 : St ≤ t * S0 := by
    rw [sumProduct, eraseInProof_19, Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => by
      have h1 := mul_le_mul_of_nonneg_right (hti q.2).2 (hValueNonneg_25 q.2)
      have hValueNonneg_24 : (0 : ℝ) ≤ γ q.1 q.2 := (γ q.1 q.2).2
      have h2 := mul_le_mul_of_nonneg_left h1 hValueNonneg_24
      linarith
  have hτ : ∀ m, weightMass p (gam_6 U γ m) = ∑ i, (γ m i : ℝ) * ℓ i := fun m => (integrableEqMeasurePrime hW measurableSetInProof_34 hUI γ m).2
  have hValuationIdentity_2 : ∑ m ∈ Finset.range n, (m : ℝ) * weightMass p (gam_6 U γ m) = subringInProof_5 := by
    rw [subringInProof_517, hQ, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hτ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hRangeIdentity_6 : ∑ m ∈ Finset.range n, weightMass p (gam_6 U γ m) = S0 := by
    rw [eraseInProof_19, hQ, Finset.sum_product]
    exact Finset.sum_congr rfl fun m _ => hτ m
  have hENNRealGt_2 : eNNRealLeMetric p n (coneInProof_7 N a' c') = eNNRealLeMetric p n φ + subringInProof_5 + e * S0 := by
    rw [rangeIdentity_63 hW measurableSetInProof_34 hUI γ hφ ((N.card : ℝ≥0)⁻¹) (C := coneInProof_7 N a' c') fun m μ hμ => (hrel m μ hμ).2, heR]
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hValuationIdentity_2, hRangeIdentity_6]
    ring
  have hG' : rangeInProof_6 p n N a' c' = (1 - 2 * e) * S0 := by
    unfold rangeInProof_6
    rw [← hRangeIdentity_6, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [measurePrimeIdentity_11 hUI γ m _ fun μ hμ => (hrel m μ hμ).1, hcR]
  have hRangeBound_3 : ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N (a' - c') m)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal) ≤
      (1 - 2 * e) * St := by
    rw [sumProduct, hQ, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have h := measurePrimeLeMin hW measurableSetInProof_34 hUI γ m _ (fun μ hμ => (hrel m μ hμ).1) t hMem_28
    rw [hcR] at h
    exact h
  set D' : ℝ := n * (k * (2 * δ)) * Λ with imagePlace_2
  have hD0 : 0 ≤ k * (2 * δ) := by positivity
  have hMeasurable : eNNRealLeMetric p n (coneInProof_7 N a c) ≤ eNNRealLeMetric p n (coneInProof_7 N a' c') + D' := by
    have hscImpl : ∑ _j ∈ Finset.range n, k * (2 * δ) * Λ = D' := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, imagePlace_2]; ring
    unfold ZeroFreeHalfPlane.Cone.eNNRealLeMetric
    rw [← hscImpl, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨hm1, C1, hcomapImpl⟩ := measurableLeC (N := N) ha hc j
    obtain ⟨hm2Impl, C2Impl, submoduleMatrix_8⟩ := measurableLeC (N := N) ha' hc' j
    refine measurePrimeBound_2 hm1 hm2Impl hcomapImpl submoduleMatrix_8 hD0 fun μ hμ => ?_
    have := cardAbsNonneg (N := N) j μ fun w => hclImpl w j μ hμ
    rw [← hLogHeight_12] at this
    linarith [le_abs_self ((coneInProof_7 N a c j μ : ℝ) - coneInProof_7 N a' c' j μ)]
  have hgm : ∀ (a₁ c₁ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0), (∀ w, MeasurableCondition n (a₁ w)) → (∀ w, MeasurableCondition n (c₁ w)) →
      ∀ m, Measurable (toNNRealMin N (a₁ - c₁) m) := fun a₁ c₁ h1 h2 m =>
    measurableInProof_11 m fun w => ((h1 w).1 m).sub ((h2 w).1 m)
  have hRangeBound_4 : ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N (a - c) m)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal) ≤
      ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N (a' - c') m)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal) +
        D' * t := by
    have hscImpl : ∑ _j ∈ Finset.range n, k * (2 * δ) * t * Λ = D' * t := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, imagePlace_2]; ring
    rw [← hscImpl, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    have h := measurePrimeBound (hgm a c ha hc m) (hgm a' c' ha' hc' m) (fun μ hμ => cardBound_93 (N := N) hW _ m hμ)
      (fun μ hμ => cardBound_93 (N := N) hW _ m hμ) hD0 (fun μ hμ => by
        have := cardSumLeSum (N := N) m μ fun w => hclImpl w m μ hμ
        rw [← hLogHeight_12] at this
        linarith [le_abs_self ((toNNRealMin N (a - c) m μ : ℝ) - toNNRealMin N (a' - c') m μ)]) t
    exact h
  have hRangeEqBy_17 : rangeInProof_6 p n N a' c' ≤ G + D' := by
    rw [hGdef]
    have hscImpl : ∑ _j ∈ Finset.range n, k * (2 * δ) * Λ = D' := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, imagePlace_2]; ring
    unfold rangeInProof_6
    rw [← hscImpl, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    refine measurePrimeBound_2 (hgm a' c' ha' hc' m) (hgm a c ha hc m) (fun μ hμ => cardBound_93 (N := N) hW _ m hμ)
      (fun μ hμ => cardBound_93 (N := N) hW _ m hμ) hD0 fun μ hμ => ?_
    have := cardSumLeSum (N := N) m μ fun w => hclImpl w m μ hμ
    rw [← hLogHeight_12] at this
    linarith [neg_abs_le ((toNNRealMin N (a - c) m μ : ℝ) - toNNRealMin N (a' - c') m μ)]
  have hMvPolynomialEqMkQ := mulLeMatrix_10 S hφ hE hF t hZ'
  have hy : conePairing x ((N.card : ℝ≥0) • y₀) = k * t * conePairing (entropyFiltration W (pairVariables L Z')) y₀ := by
    rw [hxdef, matrixIdentity_9, NNReal.coe_natCast, ← hLogHeight_12]; ring
  have hk2Impl : 1 ≤ k - 2 := by linarith
  have he2Impl : 1 - 2 * e = e * (k - 2) := by linarith [mvPolynomialOptionEquivPolynomial]
  have h8Impl : 3 * t * rangeInProof_6 p n N a' c' / (k - 2) = 3 * t * e * S0 := by
    rw [hG', he2Impl]; field_simp
  have hdivImpl : 3 * t * rangeInProof_6 p n N a' c' / (k - 2) ≤ 3 * t * G / (k - 2) + 3 * t * D' := by
    have e1 : 3 * t * rangeInProof_6 p n N a' c' / (k - 2) - 3 * t * G / (k - 2) =
        3 * t * (rangeInProof_6 p n N a' c' - G) / (k - 2) := by ring
    have e2 : 3 * t * (rangeInProof_6 p n N a' c' - G) / (k - 2) ≤ 3 * t * D' / (k - 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hRangeEqBy_17]) (by positivity : (0 : ℝ) ≤ 3 * t))
        (by linarith)
    have e3Impl : 3 * t * D' / (k - 2) ≤ 3 * t * D' := div_le_self (by positivity) hk2Impl
    linarith
  have hAddEqBy_65 : S0 ≤ 3 * (G + 2 * k * n * Λ) := by
    have h1 : (1 - 2 * e) * S0 ≤ G + D' := hG' ▸ hRangeEqBy_17
    have h2 : D' ≤ 2 * k * n * Λ := by
      rw [imagePlace_2]
      have : n * (k * (2 * δ)) * Λ = 2 * k * n * Λ * δ := by ring
      rw [this]
      have h0 : 0 ≤ 2 * k * n * Λ := by positivity
      have := mul_le_mul_of_nonneg_left hδ1 h0
      linarith
    have h3 : S0 ≤ 3 * ((1 - 2 * e) * S0) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * (1 - 2 * e) - 1) hSumNonnegIdentity_5
      linarith
    linarith
  have hMulIdentity_188 : D' = 2 * n * k * Λ * δ := by rw [imagePlace_2]; ring
  have hFinrankEqSubmodule : t * (2 * n + 1) * δ * S0 ≤ t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ) * δ := by
    have h0 : 0 ≤ t * (2 * n + 1) * δ := by positivity
    calc t * (2 * n + 1) * δ * S0 ≤ t * (2 * n + 1) * δ * (3 * (G + 2 * k * n * Λ)) :=
          mul_le_mul_of_nonneg_left hAddEqBy_65 h0
      _ = t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ) * δ := by ring
  have hfin2 : t * D' + D' * t + 3 * t * D' ≤ 10 * t * n * k * Λ * δ :=
    le_of_eq (by rw [hMulIdentity_188]; ring)
  have hMulIdentity_174 : 0 ≤ t * e * S0 := by positivity
  have hMulEqBy_65 : e * St ≤ t * e * S0 := by
    have := mul_le_mul_of_nonneg_left hMulEqBy_112 he0
    linarith
  have hA1 : t * eNNRealLeMetric p n (coneInProof_7 N a c) ≤ t * (eNNRealLeMetric p n φ + subringInProof_5 + e * S0 + D') :=
    mul_le_mul_of_nonneg_left (by linarith [hMeasurable, hENNRealGt_2]) ht0Impl
  rw [← hxdef] at hMvPolynomialEqMkQ
  linarith [hSummableNormMulPowIdentity, hMvPolynomialEqMkQ, hy, hRangeBound_4, hRangeBound_3, hdivImpl, h8Impl, hFinrankEqSubmodule, hfin2, hMulEqBy_65, hMulIdentity_174, hA1]


end ZeroFreeHalfPlane.CoeMinMeasurableCoeNnrealRealTheory
