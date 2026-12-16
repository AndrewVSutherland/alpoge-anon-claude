module
public import P.LogMeasureWeights.ConePointApproximation.ArtinLSeriesCondition
public import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.BoxTileEstimates.IntegralIndicatorCoeDivTheory
open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

omit [W.IsDense] in
theorem spanRangeIdentity_28 {a b : ℕ → ℝ → ℝ≥0} (h : ∀ m, ∀ μ ∈ windowRange p, a m μ = b m μ) (E : MixedSampleSpace → ZMod (p ^ n)) :
    spanRange S n a E = spanRange S n b E := by
  unfold spanRange
  congr 1
  funext m
  congr 1
  funext μ
  simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator]
  split_ifs with hμ
  · simp [h m μ hμ, h (m + 1) μ hμ]
  · rfl

omit [W.IsDense] in
theorem spanRangeEq_2 {a b c e : ℕ → ℝ → ℝ≥0} (hab : ∀ m, ∀ μ ∈ windowRange p, a m μ = b m μ)
    (hce : ∀ m, ∀ μ ∈ windowRange p, c m μ = e m μ) (v : OnePoint (ZMod p)) :
    labSpanRange S n a c E₁ E₂ v = labSpanRange S n b e E₁ E₂ v := by
  have h1 : spanRange S n a = spanRange S n b := funext (spanRangeIdentity_28 S hab)
  have h2 : spanRange S n c = spanRange S n e := funext (spanRangeIdentity_28 S hce)
  simp only [labSpanRange, h1, h2]

theorem integralIdentity_56 {m : Measure ℝ} {A C B₁ B₂ T F : ℝ → ℝ} (κ : ℝ)
    (hIntegrableGtMul_2 : Integrable (fun μ => A μ * A μ) m) (hIntegrableGtMul : Integrable (fun μ => C μ * C μ) m)
    (hB₁ : Integrable (fun μ => B₁ μ * B₁ μ) m) (hB₂ : Integrable (fun μ => B₂ μ * B₂ μ) m)
    (hTT : Integrable (fun μ => T μ * T μ) m) (hF : Integrable F m)
    (h : ∀ μ, κ ^ 2 * (B₁ μ * B₁ μ + B₂ μ * B₂ μ) =
      κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ + 2 * κ ^ 2 * (T μ * T μ)) :
    κ ^ 2 * ((∫ μ, B₁ μ * B₁ μ ∂m) + ∫ μ, B₂ μ * B₂ μ ∂m) =
      κ ^ 2 * ((∫ μ, A μ * A μ ∂m) + ∫ μ, C μ * C μ ∂m) - 2 * κ * (∫ μ, F μ ∂m) +
        2 * κ ^ 2 * ∫ μ, T μ * T μ ∂m := by
  have e : ∫ μ, κ ^ 2 * (B₁ μ * B₁ μ + B₂ μ * B₂ μ) ∂m =
      ∫ μ, (κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ + 2 * κ ^ 2 * (T μ * T μ)) ∂m :=
    integral_congr_ae (Filter.Eventually.of_forall h)
  have i1Impl : Integrable (fun μ => κ ^ 2 * (A μ * A μ + C μ * C μ)) m := (hIntegrableGtMul_2.add hIntegrableGtMul).const_mul _
  have i2Impl : Integrable (fun μ => 2 * κ * F μ) m := hF.const_mul _
  have oneBound_20 : Integrable (fun μ => κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ) m := i1Impl.sub i2Impl
  have i3Impl : Integrable (fun μ => 2 * κ ^ 2 * (T μ * T μ)) m := hTT.const_mul _
  rw [integral_add oneBound_20 i3Impl, integral_sub i1Impl i2Impl] at e
  simp only [integral_const_mul] at e
  rw [integral_add hB₁ hB₂, integral_add hIntegrableGtMul_2 hIntegrableGtMul] at e
  linear_combination e

omit [W.IsDense] in
theorem measurableCondition_75 {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (t : ℝ≥0) : MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) t.2
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem powEqCard_5 (hW : IooCondition) {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (hac : ∀ m, ∀ μ ∈ windowRange p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (N : Finset (OnePoint (ZMod p)))
    (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ windowRange p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : OnePoint (ZMod p)) :
    radius (fibZMod p N (fun v => labSpanRange S n a c E₁ E₂ v) s) ^ 2 =
      (N.card : ℝ) ^ 2 * artinLSeries_11 p n a c - 2 * N.card * rangeMeasure_2 p n a c +
        2 * (N.card : ℝ) ^ 2 * cardEqT p n (toNNRealInProof_6 N.card a c) (toNNRealInProof_6 N.card a c) := by
  have hZImpl : Indep (pairVariables E₁ E₂) (fun _ : MixedSampleSpace => ()) := AbsSubLeExpectEqSumDivCardTheory.indepGt hE.1
  have hy : ∀ v ∈ N, IsFixedByStabilizer (fun _ : MixedSampleSpace => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => by
    intro g _
    have h := smul_comm g (0 : ℝ≥0) (0 : W.M.F)
    simpa only [RadialMetricAction.valueEqZero_3] using h
  have hs := cardIdentity_9 S hW ha hc hac hk hd hE hZImpl hy s
  simp only [RadialMetricAction.boxEqTop, OnePointMeasurableRealToNNRealTheory.valueEqZero_38] at hs
  rw [hs, RadialMetricAction.valuationIdentity_3, mul_pow]
  set k : ℝ≥0 := (N.card : ℝ≥0) with hLogHeight_12
  set t := toNNRealInProof_6 N.card a c with htdef
  have hk0Impl : k ≠ 0 := by
    rw [hLogHeight_12]
    exact_mod_cast (by omega : N.card ≠ 0)
  obtain ⟨-, hAC⟩ := cardIdentity_15 (N := N) hW ha hc hac hk hd
  have hA := measurableCondition_6 (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have hC := measurableCondition_5 (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  set b₁ := k⁻¹ • coneInProof_8 N (fun _ => a) (fun _ => c) with hb₁
  set b₂ := k⁻¹ • coneInProof_7 N (fun _ => a) (fun _ => c) with hb₂
  have hB₁ : MeasurableCondition n b₁ := measurableCondition_75 hA _
  have hB₂ : MeasurableCondition n b₂ := measurableCondition_75 hC _
  have e₁ : ∀ i, ∀ μ ∈ windowRange p, b₁ i μ = a i μ - t i μ := fun i μ hμ => by
    simp only [hb₁, Pi.smul_apply, smul_eq_mul]
    rw [(hAC i μ hμ).1, ← mul_assoc, inv_mul_cancel₀ hk0Impl, one_mul]
  have e₂ : ∀ i, ∀ μ ∈ windowRange p, b₂ i μ = c i μ + t i μ := fun i μ hμ => by
    simp only [hb₂, Pi.smul_apply, smul_eq_mul]
    rw [(hAC i μ hμ).2, ← mul_assoc, inv_mul_cancel₀ hk0Impl, one_mul]
  have hcard : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  have hMatrixBound : ∀ i, ∀ μ ∈ windowRange p, (c i μ : ℝ) + t i μ + t i μ ≤ a i μ := fun i μ hμ => by
    have hμ0 : 0 < μ := lt_trans one_pos (ConeOnePointTheory.oneStrictBound_4 hW hμ)
    simp only [htdef, toNNRealInProof_6]
    split_ifs with heq
    · simp only [NNReal.coe_zero, add_zero]
      exact_mod_cast (hac i μ hμ).1
    · rcases hd i μ hμ with h | ⟨h1, -⟩
      · exact absurd h heq
      · have ht : ((μ.toNNReal / (N.card : ℝ≥0) : ℝ≥0) : ℝ) = μ / N.card := by
          rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le, NNReal.coe_natCast]
        rw [ht]
        have : 2 * μ / N.card = μ / N.card + μ / N.card := by ring
        linarith
  have e₁' : ∀ i, ∀ μ ∈ windowRange p, (b₁ i μ : ℝ) = a i μ - t i μ := fun i μ hμ => by
    rw [e₁ i μ hμ, NNReal.coe_sub]
    have := hMatrixBound i μ hμ
    have h0 : (0 : ℝ) ≤ c i μ := NNReal.coe_nonneg _
    exact_mod_cast (by linarith : (t i μ : ℝ) ≤ a i μ)
  have e₂' : ∀ i, ∀ μ ∈ windowRange p, (b₂ i μ : ℝ) = c i μ + t i μ := fun i μ hμ => by
    rw [e₂ i μ hμ, NNReal.coe_add]
  have hX : labSpanRange S n (a - t) (c + t) E₁ E₂ s = labSpanRange S n b₁ b₂ E₁ E₂ s :=
    spanRangeEq_2 S (fun i μ hμ => (e₁ i μ hμ).symm) (fun i μ hμ => (e₂ i μ hμ).symm) s
  rw [hX, MvPolynomialPolynomialConstBallData.powEqAdd S hB₁ hB₂ hE s]
  have hk2Impl : ((k : ℝ)) ^ 2 = (N.card : ℝ) ^ 2 := by simp [hLogHeight_12]
  rw [hk2Impl]
  simp only [artinLSeries_11, rangeMeasure_2, cardEqT, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hT : ∀ μ, (ZeroFreeHalfPlane.aevalEqRange p (b₁ i) μ : ℝ) = ZeroFreeHalfPlane.aevalEqRange p (a i) μ - ZeroFreeHalfPlane.aevalEqRange p (t i) μ := fun μ => by
    by_cases hμ : μ ∈ windowRange p
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
      exact e₁' i μ hμ
    · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
  have hT₂ : ∀ μ, (ZeroFreeHalfPlane.aevalEqRange p (b₂ i) μ : ℝ) = ZeroFreeHalfPlane.aevalEqRange p (c i) μ + ZeroFreeHalfPlane.aevalEqRange p (t i) μ := fun μ => by
    by_cases hμ : μ ∈ windowRange p
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
      exact e₂' i μ hμ
    · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
  have hF : ∀ μ, (windowRange p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ =
      (N.card : ℝ) * ZeroFreeHalfPlane.aevalEqRange p (t i) μ * (ZeroFreeHalfPlane.aevalEqRange p (a i) μ - ZeroFreeHalfPlane.aevalEqRange p (c i) μ) := fun μ => by
    by_cases hμ : μ ∈ windowRange p
    · have hμ0 : 0 < μ := lt_trans one_pos (ConeOnePointTheory.oneStrictBound_4 hW hμ)
      simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, htdef, toNNRealInProof_6]
      split_ifs with heq
      · simp [heq]
      · rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le, NNReal.coe_natCast]
        have hc0 : (N.card : ℝ) ≠ 0 := hcard.ne'
        rw [show (N.card : ℝ) * (μ / N.card) = μ by field_simp]
        ring
    · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
  have pa := (filterInProof_9 (p := p) ha i).1
  have pc := (filterInProof_9 (p := p) hc i).1
  have pb₁ := (filterInProof_9 (p := p) hB₁ i).1
  have pb₂ := (filterInProof_9 (p := p) hB₂ i).1
  have hIntegrable := integrableGtMeasure pa pa
  have hIntegrable_2 := integrableGtMeasure pc pc
  have hIntegrable_6 := integrableGtMeasure pb₁ pb₁
  have hIntegrable_5 := integrableGtMeasure pb₂ pb₂
  have hHBIdentity := integrableGtMeasure pa pb₁
  have hIntegrable_3 := integrableGtMeasure pa pc
  have mvPolynomialInProof_1032 := integrableGtMeasure pb₁ pa
  have hIntegrable_4 := integrableGtMeasure pb₁ pc
  have hIntegrableEqBy_10 : Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (t i) μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p (t i) μ) (logMeasure p) := by
    refine ((hIntegrable.sub (hHBIdentity.const_mul 2)).add hIntegrable_6).congr (Filter.Eventually.of_forall fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hT μ]
    ring
  have fractionRingMvPolynomial_13 : Integrable (fun μ => (windowRange p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ) (logMeasure p) := by
    refine ((((hIntegrable.sub hIntegrable_3).sub mvPolynomialInProof_1032).add hIntegrable_4).const_mul (N.card : ℝ)).congr
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hF μ, hT μ]
    ring
  have hptImpl : ∀ μ, (N.card : ℝ) ^ 2 * ((ZeroFreeHalfPlane.aevalEqRange p (b₁ i) μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p (b₁ i) μ +
      (ZeroFreeHalfPlane.aevalEqRange p (b₂ i) μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p (b₂ i) μ) =
      (N.card : ℝ) ^ 2 * ((ZeroFreeHalfPlane.aevalEqRange p (a i) μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p (a i) μ + (ZeroFreeHalfPlane.aevalEqRange p (c i) μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p (c i) μ) -
        2 * N.card * (windowRange p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ +
        2 * (N.card : ℝ) ^ 2 * ((ZeroFreeHalfPlane.aevalEqRange p (t i) μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p (t i) μ) := fun μ => by
    rw [hT μ, hT₂ μ, hF μ]
    ring
  have key := integralIdentity_56 (m := logMeasure p) (N.card : ℝ) hIntegrable hIntegrable_2 hIntegrable_6 hIntegrable_5 hIntegrableEqBy_10 fractionRingMvPolynomial_13 hptImpl
  rw [← integral_indicator measurableSetInProof]
  simp only [weightInner]
  linear_combination key

end ArtinLSeries.BoxTileEstimates.IntegralIndicatorCoeDivTheory
