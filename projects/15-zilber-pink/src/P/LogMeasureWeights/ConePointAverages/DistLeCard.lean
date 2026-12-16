module
public import P.LogMeasureWeights.ConePointAverages.MeasurableConditionIdentity
public import P.LogMeasureWeights.ConePointAverages.MeasurableSetEqIcc
public import P.ResidueConePoints.ProfileLinks.PowLeRange
public import P.LogMeasureWeights.ConePointAverages.ToNNReal
public import P.LogMeasureWeights.ConePointAverages.SubmoduleMatrix
public import P.PrimeDigitModels.WeightApproximation.StarIdentity
public import P.PrimeDigitModels.WeightApproximation.HUIoo
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.LogMeasureWeights.ConePointAverages.DistBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

private theorem measurableCondition_10 {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (t : ℝ≥0) : MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) t.2
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

omit [W.IsDense] in
private theorem spanRangeIdentity_26 {a b : ℕ → ℝ → ℝ≥0} (h : ∀ m, ∀ μ ∈ windowRange p, a m μ = b m μ) (E : MixedSampleSpace → ZMod (p ^ n)) :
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
private theorem spanRangeEq {a b c e : ℕ → ℝ → ℝ≥0} (hab : ∀ m, ∀ μ ∈ windowRange p, a m μ = b m μ)
    (hce : ∀ m, ∀ μ ∈ windowRange p, c m μ = e m μ) (v : OnePoint (ZMod p)) :
    labSpanRange S n a c E₁ E₂ v = labSpanRange S n b e E₁ E₂ v := by
  have h1 : spanRange S n a = spanRange S n b := funext (spanRangeIdentity_26 S hab)
  have h2 : spanRange S n c = spanRange S n e := funext (spanRangeIdentity_26 S hce)
  simp only [labSpanRange, h1, h2]

private theorem labComputableGtEq_2 {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (t : ℝ≥0) (v : OnePoint (ZMod p)) : labSpanRange S n (t • a) (t • c) E₁ E₂ v = t • labSpanRange S n a c E₁ E₂ v := by
  have hl := (zModInfty (p := p) hE v).1
  simp only [labSpanRange, lab]
  rw [matrixMatrixMembershipMem S ha t hl.computableGt, matrixMatrixMembershipMem S hc t hl.snd, RadialMetricAction.boxIdentity]

theorem cardIdentity_9 (hW : IooCondition) {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (hac : ∀ i, ∀ μ ∈ windowRange p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ windowRange p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : IsUniformLocal (pairVariables E₁ E₂)) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Indep (pairVariables E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, IsFixedByStabilizer Z (y v)) (s : OnePoint (ZMod p)) :
    fibZMod p N (fun v => labSpanRange S n a c E₁ E₂ v ⊞₂ y v) s =
      (N.card : ℝ≥0) • labSpanRange S n (a - toNNRealInProof_6 N.card a c) (c + toNNRealInProof_6 N.card a c) E₁ E₂ s ⊞₂ fibZMod p N y s := by
  have hw := distBound_85 S hW (a := fun _ => a) (c := fun _ => c) (fun _ => ha) (fun _ => hc) (fun _ => hac)
    hk hE hZImpl hy s
  obtain ⟨h0, hAC⟩ := cardIdentity_15 (N := N) hW ha hc hac hk hd
  rw [h0] at hw
  have h2 := le_antisymm hw (sq_nonneg _)
  rw [pow_eq_zero_iff two_ne_zero, dist_eq_zero] at h2
  rw [h2]
  congr 1
  set k : ℝ≥0 := (N.card : ℝ≥0) with hLogHeight_12
  have hk0Impl : k ≠ 0 := by
    rw [hLogHeight_12]
    exact_mod_cast (by omega : N.card ≠ 0)
  have hA := measurableCondition_6 (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have hC := measurableCondition_5 (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have eA : coneInProof_8 N (fun _ => a) (fun _ => c) = k • (k⁻¹ • coneInProof_8 N (fun _ => a) (fun _ => c)) := by
    rw [smul_smul, mul_inv_cancel₀ hk0Impl, one_smul]
  have eCImpl : coneInProof_7 N (fun _ => a) (fun _ => c) = k • (k⁻¹ • coneInProof_7 N (fun _ => a) (fun _ => c)) := by
    rw [smul_smul, mul_inv_cancel₀ hk0Impl, one_smul]
  rw [eA, eCImpl, labComputableGtEq_2 S (measurableCondition_10 hA _) (measurableCondition_10 hC _) hE]
  congr 1
  refine spanRangeEq S (fun m μ hμ => ?_) (fun m μ hμ => ?_) s
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    rw [(hAC m μ hμ).1, ← mul_assoc, inv_mul_cancel₀ hk0Impl, one_mul]
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    rw [(hAC m μ hμ).2, ← mul_assoc, inv_mul_cancel₀ hk0Impl, one_mul]

omit [W.IsDense] in
private theorem addEqMul_41 {a b c e t : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) (hc : MeasurableCondition n c)
    (he : MeasurableCondition n e)
    (h : ∀ i, ∀ μ ∈ windowRange p, ((b i μ : ℝ) - a i μ) ^ 2 + ((e i μ : ℝ) - c i μ) ^ 2 = 2 * (t i μ : ℝ) ^ 2) :
    cardEqT p n b b + cardEqT p n e e + (cardEqT p n a a + cardEqT p n c c) - 2 * (cardEqT p n b a + cardEqT p n e c) =
      2 * cardEqT p n t t := by
  simp only [cardEqT, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hFilterIdentity_15 := integrableGtMeasure (filterInProof_9 (p := p) hb i).1 (filterInProof_9 (p := p) hb i).1
  have hFilterIdentity_5 := integrableGtMeasure (filterInProof_9 (p := p) he i).1 (filterInProof_9 (p := p) he i).1
  have hIntegrable := integrableGtMeasure (filterInProof_9 (p := p) ha i).1 (filterInProof_9 (p := p) ha i).1
  have hIntegrable_2 := integrableGtMeasure (filterInProof_9 (p := p) hc i).1 (filterInProof_9 (p := p) hc i).1
  have mvPolynomialInProof_1032 := integrableGtMeasure (filterInProof_9 (p := p) hb i).1 (filterInProof_9 (p := p) ha i).1
  have hFilterIdentity_9 := integrableGtMeasure (filterInProof_9 (p := p) he i).1 (filterInProof_9 (p := p) hc i).1
  simp only [weightInner]
  have SubDegCondition : Integrable (fun μ => (aevalEqRange p (b i) μ : ℝ) * aevalEqRange p (b i) μ + (aevalEqRange p (e i) μ : ℝ) * aevalEqRange p (e i) μ)
      (logMeasure p) := hFilterIdentity_15.add hFilterIdentity_5
  have countInProof : Integrable (fun μ => (aevalEqRange p (a i) μ : ℝ) * aevalEqRange p (a i) μ + (aevalEqRange p (c i) μ : ℝ) * aevalEqRange p (c i) μ)
      (logMeasure p) := hIntegrable.add hIntegrable_2
  have matrixFromBlocks : Integrable (fun μ => (aevalEqRange p (b i) μ : ℝ) * aevalEqRange p (a i) μ + (aevalEqRange p (e i) μ : ℝ) * aevalEqRange p (c i) μ)
      (logMeasure p) := mvPolynomialInProof_1032.add hFilterIdentity_9
  have hIntegrableGtAdd_2 : Integrable (fun μ => ((aevalEqRange p (b i) μ : ℝ) * aevalEqRange p (b i) μ + (aevalEqRange p (e i) μ : ℝ) * aevalEqRange p (e i) μ) +
      ((aevalEqRange p (a i) μ : ℝ) * aevalEqRange p (a i) μ + (aevalEqRange p (c i) μ : ℝ) * aevalEqRange p (c i) μ)) (logMeasure p) := SubDegCondition.add countInProof
  have hIntegrableGtAdd : Integrable (fun μ => 2 * ((aevalEqRange p (b i) μ : ℝ) * aevalEqRange p (a i) μ + (aevalEqRange p (e i) μ : ℝ) * aevalEqRange p (c i) μ))
      (logMeasure p) := matrixFromBlocks.const_mul 2
  rw [← integral_add hFilterIdentity_15 hFilterIdentity_5, ← integral_add hIntegrable hIntegrable_2, ← integral_add SubDegCondition countInProof, ← integral_add mvPolynomialInProof_1032 hFilterIdentity_9,
    ← integral_const_mul, ← integral_sub hIntegrableGtAdd_2 hIntegrableGtAdd, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ windowRange p
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
    linear_combination h i μ hμ
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]

theorem distLeCard_9 (hW : IooCondition) {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (hac : ∀ i, ∀ μ ∈ windowRange p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ windowRange p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (fibZMod p N (fun v => labSpanRange S n a c E₁ E₂ v) s) ((N.card : ℝ≥0) • labSpanRange S n a c E₁ E₂ s) ^ 2 ≤
      2 * N.card ^ 2 * cardEqT p n (toNNRealInProof_6 N.card a c) (toNNRealInProof_6 N.card a c) := by
  have hZImpl : Indep (pairVariables E₁ E₂) (fun _ : MixedSampleSpace => ()) := AbsSubLeExpectEqSumDivCardTheory.indepGt hE.1
  have hy : ∀ v ∈ N, IsFixedByStabilizer (fun _ : MixedSampleSpace => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => by
    intro g _
    have h := smul_comm g (0 : ℝ≥0) (0 : W.M.F)
    simpa only [RadialMetricAction.valueEqZero_3] using h
  have hs := cardIdentity_9 S hW ha hc hac hk hd hE hZImpl hy s
  simp only [RadialMetricAction.boxEqTop, OnePointMeasurableRealToNNRealTheory.valueEqZero_38] at hs
  rw [hs, RadialMetricAction.distIdentity, mul_pow]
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
  have hB₁ : MeasurableCondition n b₁ := measurableCondition_10 hA _
  have hB₂ : MeasurableCondition n b₂ := measurableCondition_10 hC _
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
  have h21 : ∀ i, ∀ μ ∈ windowRange p, b₂ i μ ≤ b₁ i μ := fun i μ hμ => by
    rw [← NNReal.coe_le_coe, e₁' i μ hμ, e₂' i μ hμ]
    linarith [hMatrixBound i μ hμ]
  have hca : ∀ i, ∀ μ ∈ windowRange p, c i μ ≤ a i μ := fun i μ hμ => (hac i μ hμ).1
  have hX : labSpanRange S n (a - t) (c + t) E₁ E₂ s = labSpanRange S n b₁ b₂ E₁ E₂ s :=
    spanRangeEq S (fun i μ hμ => (e₁ i μ hμ).symm) (fun i μ hμ => (e₂ i μ hμ).symm) s
  rw [hX, integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, matrixEqAdd_2 S hB₁ hB₁ hB₂ hB₂ h21 h21 hE,
    matrixEqAdd_2 S ha ha hc hc hca hca hE, matrixEqAdd_2 S hB₁ ha hB₂ hc h21 hca hE]
  have key := addEqMul_41 (t := t) ha hB₁ hc hB₂ fun i μ hμ => by
    rw [e₁' i μ hμ, e₂' i μ hμ]
    ring
  rw [key]
  have hk2Impl : ((k : ℝ)) ^ 2 = (N.card : ℝ) ^ 2 := by simp [hLogHeight_12]
  rw [hk2Impl]
  ring_nf
  exact le_rfl

end ZeroFreeHalfPlane.Cone
