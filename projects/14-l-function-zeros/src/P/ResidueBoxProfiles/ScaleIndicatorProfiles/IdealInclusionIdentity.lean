module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.ConeRevSpan
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.NNRealCoeNonneg2
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.Indicator
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.EquivsRev
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.SpanIdentity
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Both

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles.MeasurableSetNNRealTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts ArtinLSeries.IndicatorProfiles

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem indicatorBound_3 (L : PolynomialAPosMeasurableCondition p n) {FlipCondition : FinSignTypeAttributeData r}
    (hFlipConditionBound : ∀ i j μ, μ ∈ artinLSeries_5 L.a → indicatorMatrixZMod r L.a L.b L.c i j μ ≤ FlipCondition i j μ) :
    ∀ i j, ∀ μ ∈ windowRange p, indicatorMatrixZMod r L.a L.b L.c i j μ ≤ indicatorInProof_6 (artinLSeries_5 L.a) FlipCondition i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ artinLSeries_5 (L.a : ℝ)
  · simpa [indicatorInProof_6, Set.indicator_of_mem hμ] using hFlipConditionBound i j μ hμ
  · simp [indicatorMatrixZMod, Set.indicator_apply, hμ]

theorem valueNeZero_495 (L : PolynomialAPosMeasurableCondition p n) {B : Set ℝ} (hB : MeasurableSetPolynomialCondition L B) {j : ℕ} {μ : ℝ} (hArtinLSeriesNotMem : μ ∉ artinLSeries_5 L.a)
    (hμB : μ ∈ B) (hj : j < L.polynomialInProof_4) : L.c 0 μ ≠ 0 := by
  intro h0
  have hb : L.b 0 μ = 1 := by rw [hB.2 0 μ hArtinLSeriesNotMem, if_pos ⟨by omega, hμB⟩]
  have h := L.hAddBound_12 0 μ
  rw [hb, h0] at h
  exact absurd h (not_le.2 (zero_lt_one.trans_le le_self_add))

theorem depIndicatorLeIndicator (L : PolynomialAPosMeasurableCondition p n) {B : Set ℝ} (hB : MeasurableSetPolynomialCondition L B) {FlipCondition : FinSignTypeAttributeData r}
    (hMc : ∀ i j μ, μ ∉ artinLSeries_5 L.a → FlipCondition i j μ = FlipCondition 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (polynomialInProof_121 : ∀ j μ, μ ∉ artinLSeries_5 L.a → j < L.polynomialInProof_4 → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ FlipCondition 0 j μ)
    (e : ℕ) : ∀ i j, ∀ μ ∈ windowRange p, depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ ≤ indicatorInProof_6 (depInProof_20 L.a B e) FlipCondition i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ depInProof_20 (L.a : ℝ) B e
  · have hμB : μ ∈ B := hμ.1.1
    have hArtinLSeriesNotMem : μ ∉ artinLSeries_5 (L.a : ℝ) := hμ.1.2
    have hlt : |(L.a : ℝ) - e * μ| < μ / 3 := hμ.2
    have hpos : 0 < μ := by linarith [abs_nonneg ((L.a : ℝ) - e * μ)]
    simp only [depIndicator, indicatorInProof_6, Set.indicator_of_mem hμ]
    split_ifs with hj
    · rw [Real.toNNReal_le_iff_le_coe, hMc i j μ hArtinLSeriesNotMem]
      have hM := polynomialInProof_121 j μ hArtinLSeriesNotMem hj (valueNeZero_495 L hB hArtinLSeriesNotMem hμB hj)
      have hg0 : 0 ≤ continuousLinearMapProj_3 L.a e μ := le_max_left _ _
      have hDisjointLeftIdentity : continuousLinearMapProj_3 L.a e μ ≤ μ :=
        max_le hpos.le (by linarith [abs_nonneg ((L.a : ℝ) - e * μ)])
      have hInrIdentity_3 : ProjectiveLineCones.matrixZMod r i ≤ r / 2 := by
        simp only [ProjectiveLineCones.matrixZMod]
        have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hgr : continuousLinearMapProj_3 L.a e μ * ProjectiveLineCones.matrixZMod r i ≤ μ * r / 2 := by
        calc continuousLinearMapProj_3 L.a e μ * ProjectiveLineCones.matrixZMod r i ≤ continuousLinearMapProj_3 L.a e μ * (r / 2) := mul_le_mul_of_nonneg_left hInrIdentity_3 hg0
          _ ≤ μ * (r / 2) := mul_le_mul_of_nonneg_right hDisjointLeftIdentity (by positivity)
          _ = μ * r / 2 := by ring
      have h1 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2) ≤ 3 * L.a * (c₀ + r / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hc₀ j μ]) (by positivity)
      linarith
    · exact zero_le
  · simp [depIndicator, Set.indicator_apply, hμ]

theorem indicatorBound_4 (L : PolynomialAPosMeasurableCondition p n) {B : Set ℝ} {FlipCondition : FinSignTypeAttributeData r}
    (hMc : ∀ i j μ, μ ∉ artinLSeries_5 L.a → FlipCondition i j μ = FlipCondition 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (polynomialInProof_121 : ∀ j μ, μ ∉ artinLSeries_5 L.a → j < L.polynomialInProof_4 → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ FlipCondition 0 j μ) :
    ∀ i j, ∀ μ ∈ windowRange p, indicatorToNNReal_2 r L.a L.lo L.b L.c B i j μ ≤ indicatorInProof_6 (rangeFilterDep L.a L.lo B) FlipCondition i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ rangeFilterDep (L.a : ℝ) L.lo B
  · have hArtinLSeriesNotMem : μ ∉ artinLSeries_5 (L.a : ℝ) := fun h => hμ (Set.mem_union_left _ h)
    simp only [indicatorToNNReal_2, indicatorInProof_6, Set.indicator_of_mem hμ]
    have hb0Impl : ∀ {m}, L.c m μ = 0 → L.b m μ = 0 := fun {m} h =>
      le_antisymm ((le_self_add.trans (L.hAddBound_12 m μ)).trans_eq h) zero_le
    by_cases hc : L.c 0 μ = 0
    · have hanti : L.c j μ ≤ L.c 0 μ :=
        antitone_nat_of_succ_le (f := fun m => L.c m μ) (fun m => L.measurableConditionPolynomial.2.2.1 m μ) (Nat.zero_le j)
      have hcj : L.c j μ = 0 := le_antisymm (hanti.trans_eq hc) zero_le
      simp [hcj, hb0Impl hcj]
    · by_cases hj : j < L.polynomialInProof_4
      · rw [Real.toNNReal_le_iff_le_coe, hMc i j μ hArtinLSeriesNotMem]
        have hM := polynomialInProof_121 j μ hArtinLSeriesNotMem hj hc
        have hpos : 0 < μ := by linarith [L.hLoBound_2, (L.hLoStrictBound_2 0 μ hc).1]
        have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.hOneBound_5 j μ
        have depGt_2 : (r : ℝ) * L.b j μ ≤ r := mul_le_of_le_one_right (Nat.cast_nonneg r) hb1
        have h1 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * L.b j μ / 2) ≤ 3 * L.a * (c₀ + r / 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hc₀ j μ]) (by positivity)
        have h2 : 0 ≤ μ * r / 2 := by positivity
        linarith
      · have hcj : L.c j μ = 0 := by rw [L.measurableConditionPolynomial.2.2.2 j (by omega)]; rfl
        simp [hcj, hb0Impl hcj]
  · simp [indicatorToNNReal_2, Set.indicator_apply, hμ]

end ArtinLSeries.IndicatorProfiles.MeasurableSetNNRealTheory

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArtinLSeries.IndicatorProfiles

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

theorem idealInclusionIdentity_22 (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : PolynomialAPosMeasurableCondition p n)
    {N : Finset (OnePoint (ZMod p))} {Z₁ : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hGt_19 : IsUniformLocal fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : MeasurableSetPolynomialCondition L B) {FlipCondition : FinSignTypeAttributeData r}
    (flipCondition_12 : MeasurableConditionCondition n FlipCondition) (hFlipConditionBound : ∀ i j μ, μ ∈ artinLSeries_5 L.a → indicatorMatrixZMod r L.a L.b L.c i j μ ≤ FlipCondition i j μ)
    (hMc : ∀ i j μ, μ ∉ artinLSeries_5 L.a → FlipCondition i j μ = FlipCondition 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (polynomialInProof_121 : ∀ j μ, μ ∉ artinLSeries_5 L.a → j < L.polynomialInProof_4 → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ FlipCondition 0 j μ)
    (s : SpecAlgebraicClosureCarrier) (u : ℕ → SpecAlgebraicClosureCarrier) :
    (coneRevSpan S L B Z s u ⊞₂ fibZMod p N (fun _ => (0 : W.M.F)) (s.idealInclusion p)) ⊞₂ coneRev S n FlipCondition Z₁ s =
      (coneRevSpan S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ fibZMod p N (fun _ => (0 : W.M.F)) (s.idealInclusion p)) ⊞₂ coneRev S n FlipCondition Z₁ s := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hMatrixBound_2 : MeasurableSet B := hB.1
  have hZ' : IsUniformLocal fun ω => (Z ω + Z₁ ω, Z₁ ω) := RenamingSupportSingleSubsetTheory.updateGt (A := Z) (B := Z₁) hGt_19
  have hlowImpl : ∀ e ∈ rangeFilter_14 L.a L.lo,
      coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z (u e) ⊞₂ coneRev S n (MeasurableSetNNRealTheory.indicatorInProof_6 (depInProof_20 L.a B e) FlipCondition) Z₁ (u e) =
        coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) (fun ω => Z ω + Z₁ ω) (u e) ⊞₂
          coneRev S n (MeasurableSetNNRealTheory.indicatorInProof_6 (depInProof_20 L.a B e) FlipCondition) Z₁ (u e) := fun e _ =>
    MeasurableSetNNRealTheory.coneRevIdentity_7 S (ValRevAeRestrictMemTheory.depIndicatorPolynomial L hMatrixBound_2 e)
      (MeasurableSetNNRealTheory.indicatorInProof_7 (MeasurableSetNNRealTheory.measurableSetDep hMatrixBound_2 e) flipCondition_12)
      (MeasurableSetNNRealTheory.depIndicatorLeIndicator L hB hMc hc₀ polynomialInProof_121 e) hGt_19 (u e)
  rw [OnePointMeasurableRealToNNRealTheory.valueEqZero_38, RadialMetricAction.boxEqTop, RadialMetricAction.boxEqTop,
    MeasurableSetNNRealTheory.spanIdentity_112 S hW hn L hB flipCondition_12 hMc hGt_19 s u,
    MeasurableSetNNRealTheory.spanIdentity_112 S hW hn L hB flipCondition_12 hMc hZ' s u,
    MeasurableSetNNRealTheory.coneRevIdentity_7 S (ValRevAeRestrictMemTheory.artinLSeries_23 L)
      (MeasurableSetNNRealTheory.indicatorInProof_7 (MeasurableSetNNRealTheory.measurableSetInProof_7 _) flipCondition_12) (MeasurableSetNNRealTheory.indicatorBound_3 L hFlipConditionBound) hGt_19 s,
    MeasurableSetNNRealTheory.coneRevIdentity_7 S (ValRevAeRestrictMemTheory.nNRealCoeNonneg L hMatrixBound_2)
      (MeasurableSetNNRealTheory.indicatorInProof_7 (MeasurableSetNNRealTheory.measurableSetInProof_6 hMatrixBound_2) flipCondition_12)
      (MeasurableSetNNRealTheory.indicatorBound_4 L hMc hc₀ polynomialInProof_121) hGt_19 s,
    spanIdentity hlowImpl]

end ArtinLSeries.IndicatorProfiles
