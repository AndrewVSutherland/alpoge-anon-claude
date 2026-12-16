module
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleMatrixLeFinrankBound
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.LogMeasureWeights.ConePointApproximation.PowEqCard
public import P.LogMeasureWeights.ConePointApproximation.PowLeLog
public import P.BoxTileEstimates.TiledBoxFamilies.TilesLeOne
public import P.ResidueConePoints.DigitShiftInvariance.AHC
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxNeZeroTheory_2

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

section Depth

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

private theorem measurableCondition_71 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (t : ℝ≥0) : MeasurableCondition n (t • a) := by
  obtain ⟨hmeas, ⟨B, hB⟩, hdec, hzeroImpl⟩ := ha
  refine ⟨fun m => (hmeas m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hdec m μ) t.2
  · rw [Pi.smul_apply, hzeroImpl m hm, _root_.smul_zero]

private theorem powIdentity_640 (σ : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    cardEqT p n (σ • a) (σ • a) = (σ : ℝ) ^ 2 * cardEqT p n a a := by
  simp only [cardEqT, Finset.mul_sum, weightInner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [ZeroFreeHalfPlane.aevalEqRange]
  by_cases hμ : μ ∈ windowRange p
  · simp only [Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  · simp [Set.indicator_of_notMem hμ]

private theorem powIdentity_977 (σ : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) :
    artinLSeries_11 p n (σ • a) (σ • c) = (σ : ℝ) ^ 2 * artinLSeries_11 p n a c := by
  simp only [artinLSeries_11, powIdentity_640, mul_add]

private theorem rangeMeasureIdentity (σ : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) :
    rangeMeasure_2 p n (σ • a) (σ • c) = (σ : ℝ) * rangeMeasure_2 p n a c := by
  simp only [rangeMeasure_2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem toNNRealIdentity_27 {m : ℕ} (hmn : m ≤ n) {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition m a)
    (hc : MeasurableCondition m c) (k : ℕ) :
    cardEqT p n (toNNRealInProof_6 k a c) (toNNRealInProof_6 k a c) = cardEqT p m (toNNRealInProof_6 k a c) (toNNRealInProof_6 k a c) := by
  obtain ⟨-, -, -, hza⟩ := ha
  obtain ⟨-, -, -, hzcImpl⟩ := hc
  unfold cardEqT
  symm
  refine Finset.sum_subset (Finset.range_mono hmn) fun i _ hi => ?_
  have himImpl : m ≤ i := by simpa using hi
  have h0 : toNNRealInProof_6 k a c i = 0 := by
    funext μ
    simp [toNNRealInProof_6, hza i himImpl, hzcImpl i himImpl]
  simp [h0, ZeroFreeHalfPlane.aevalEqRange, weightInner]

private theorem powLeCard_17 (hW : IooCondition) {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    {m : ℕ} (hmn : m ≤ n) (ham : MeasurableCondition m a) (hcmImpl : MeasurableCondition m c)
    (hac : ∀ m, ∀ μ ∈ windowRange p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (ha1Impl : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hMatrixBound : ∀ m μ, a m μ = c m μ ∨ 1 / 2 ≤ (a m μ : ℝ) - c m μ) (hMulLeCard : 4 * hi ≤ N.card * σ)
    (s : OnePoint (ZMod p)) :
    radius (fibZMod p N (fun v => labSpanRange S n (σ • a) (σ • c) E₁ E₂ v) s) ^ 2 ≤
      (N.card : ℝ) ^ 2 * σ ^ 2 * artinLSeries_11 p n a c - 2 * N.card * σ * rangeMeasure_2 p n a c +
        2 * m * hi ^ 2 * Real.log 2 := by
  have hAdjoinRootIdentity := measurableCondition_71 ha σ
  have cardInProof_127 := measurableCondition_71 hc σ
  have hk0Impl : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have hAddIdentity_246 : ∀ m, ∀ μ ∈ windowRange p, (σ • c) m μ ≤ (σ • a) m μ ∧ (σ • a) (m + 1) μ ≤ (σ • c) m μ :=
    fun m μ hμ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨mul_le_mul_of_nonneg_left (hac m μ hμ).1 σ.2, mul_le_mul_of_nonneg_left (hac m μ hμ).2 σ.2⟩
  have hd : ∀ m, ∀ μ ∈ windowRange p, (σ • a) m μ = (σ • c) m μ ∨
      (2 * μ / N.card ≤ ((σ • a) m μ : ℝ) - (σ • c) m μ ∧ ((σ • a) m μ : ℝ) - (σ • c) m μ ≤ μ) := by
    intro m μ _
    rcases hMatrixBound m μ with h | h
    · left
      simp only [Pi.smul_apply, h]
    · right
      have ha0 : a m μ ≠ 0 := by
        intro h0
        rw [h0, NNReal.coe_zero] at h
        have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
        linarith
      obtain ⟨hMemFilterDistinct, formHeightInProof_9⟩ := hsupp m μ ha0
      have hOneBound_43 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast ha1Impl m μ
      have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
      have algebraMapInProof_146 : (0 : ℝ) ≤ σ := NNReal.coe_nonneg _
      have realInProof_65 : (σ : ℝ) ≤ lo := by exact_mod_cast hσ
      have hCardIdentity_106 : 4 * (hi : ℝ) ≤ N.card * σ := by exact_mod_cast hMulLeCard
      have e : ((σ • a) m μ : ℝ) - (σ • c) m μ = σ * ((a m μ : ℝ) - c m μ) := by
        simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
        ring
      rw [e]
      constructor
      · rw [div_le_iff₀ hk0Impl]
        nlinarith
      · nlinarith
  have hsupp' : ∀ m μ, (σ • a) m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi := fun m μ h => by
    refine hsupp m μ fun h0 => h ?_
    simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero]
  have hsh := LintegralMonoIntegralZeroMeasureTheory.powLeLog_28 (p := p) (n := m) (fun m μ hμ => (hAddIdentity_246 m μ hμ).1) hlo hhi hsupp'
    (k := N.card) (by omega)
  rw [IntegralIndicatorCoeDivTheory.powEqCard_5 S hW hAdjoinRootIdentity cardInProof_127 hAddIdentity_246 N hk hd hE s, powIdentity_977, rangeMeasureIdentity,
    toNNRealIdentity_27 hmn (measurableCondition_71 ham σ) (measurableCondition_71 hcmImpl σ)]
  nlinarith

end Depth

section Rat

variable {p : ℕ} [Fact p.Prime]

private theorem integrableOnGtIoi_15 {a : ℕ → ℝ → ℝ≥0} (ham : ∀ m, Measurable (a m)) (ha1Impl : ∀ m μ, a m μ ≤ 1)
    {lo : ℝ} (hasImpl : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ)) (Set.Ioi 0) := by
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 1 lo) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have h1 : IntegrableOn (fun μ => (a m μ : ℝ)) (Set.Ioo 1 lo) :=
    Integrable.mono' hI (ham m).coe_nnreal_real.aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast ha1Impl m μ)
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun μ hμ => ?_
  by_contra h
  exact hμ.2 (hasImpl m μ (fun h0 => h (by simp [h0])))

private theorem rangeIoiIdentity_11 (hW : IooCondition) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}
    (hasImpl : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    artinLSeries_11 p n a c = rangeIoi n a a + rangeIoi n c c := by
  unfold artinLSeries_11
  rw [coneIdentity_8 hW hlo hasImpl hasImpl, coneIdentity_8 hW hlo hcs hcs]

private theorem subIdentity_87 (hW : IooCondition) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}
    (ham : ∀ m, Measurable (a m)) (hcmImpl : ∀ m, Measurable (c m)) (ha1Impl : ∀ m μ, a m μ ≤ 1)
    (hc1 : ∀ m μ, c m μ ≤ 1) (hasImpl : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    rangeMeasure_2 p n a c = rangeIoi_8 n a - rangeIoi_8 n c := by
  unfold rangeMeasure_2 rangeIoi_8
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hIooIdentity : windowRange p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hmeas : MeasurableSet (windowRange p) := hIooIdentity ▸ measurableSet_Ioo
  rw [← integral_indicator hmeas, measureEqIoi (p := p)]
  · rw [← integral_sub (integrableOnGtIoi_15 ham ha1Impl hasImpl m) (integrableOnGtIoi_15 hcmImpl hc1 hcs m)]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : (0 : ℝ) < μ := hμ
    by_cases h : μ ∈ windowRange p
    · simp only [Set.indicator_of_mem h]
      field_simp
    · rw [Set.indicator_of_notMem h, zero_div]
      have ha0 : a m μ = 0 := by
        by_contra h'
        exact h (hIooIdentity ▸ ⟨(hasImpl m μ h').1, lt_of_lt_of_le (hasImpl m μ h').2 hlo⟩)
      have hc0 : c m μ = 0 := by
        by_contra h'
        exact h (hIooIdentity ▸ ⟨(hcs m μ h').1, lt_of_lt_of_le (hcs m μ h').2 hlo⟩)
      simp [ha0, hc0]
  · intro μ hμ
    have h := Set.mem_of_indicator_ne_zero hμ
    rw [hIooIdentity] at h
    exact h

end Rat

theorem injectiveLePow_3 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Unit Empty σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, FamilyOperations.GcdCondition ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ B : MixedSampleSpace → Box Q, IsUniformLocal B →
      ∃ h : ℝ, 0 ≤ h ∧
        h ^ 2 ≤ rangeIoi_4 sc.n st - 2 * rangeIoi_10 e sc.n st / (k * σ') + 2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ∧
        radius ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y B) ≤
          h + (sc.T ^ c₁)⁻¹ + 20 / σ' := by
  obtain ⟨hHjj_6, realInProof_145⟩ := submoduleMatrixLeFinrankBound c₁
  refine ⟨max hHjj_6 1, fun c hc w sc g isLtInProof_6 hG σ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh J k ν hν hk hkT realInProof_57
    σ' hσ1 realInProof_65 hMulLeCard hΛ R hR1 hR2Impl s hs1 realInProof_43 B hB => ?_⟩
  have hcSImpl : hHjj_6 ≤ c := le_trans (le_max_left _ _) hc
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hPowBound_72 : sc.T ^ c ≤ g.β := isLtInProof_6.2.2.2.1
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hPowBound_72
  have isPreconnectedInProof_12 : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
    pow_le_pow_left₀ (by linarith) (by nlinarith) c
  have hMatrixBound : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h := hC.tilesInProof ()
    have hH : 0 ≤ H := by linarith [hC.oneBound_4]
    have hQ : (0 : ℝ) ≤ Q (e.lo ()) := Nat.cast_nonneg _
    calc H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left isPreconnectedInProof_12 hH) hQ
      _ ≤ _ := h
  have hsh := realInProof_145 c hcSImpl e J hν hk hkT hC.oneBound_4 realInProof_57 hC.hLogLePow_5 hMatrixBound σ' hσ1 hΛ R hR1 hR2Impl s hs1 realInProof_43 isLtInProof_6.1.1 B hB
  have hgp := HCATheory.injectiveNeZMod_2 c hc1 sc g isLtInProof_6 ν hν hkT hC.oneBound_4 hC.hLogLePow_5 realInProof_57 s hs1 realInProof_43
  obtain ⟨P, errInProof_14, ⟨h7, hinj, hsne⟩, hDepGt_4⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hgp hsh)
    (by norm_num)
  have : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hPY := sc.existsComputableEffectiveCase P errInProof_14
  have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
  have hBaseIdentity_4 : 1 ≤ g.β * sc.T := by nlinarith
  have hKLeMax : g.β ≤ (g.β * sc.T) ^ c :=
    le_trans (by nlinarith : g.β ≤ g.β * sc.T) (le_self_pow₀ hBaseIdentity_4 (by omega))
  have hQP : ∀ α, ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP0 hPY.2 _) (by positivity)) (hC.hPowBound_17 α)
  have hPQ : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h := hQP α
    have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hBaseIdentity_4)
    exact_mod_cast h1.trans h
  obtain ⟨E, squarefreeInProof_10, hValuePos_60⟩ := ZeroFreeHalfPlane.zModLePow_2 (X := fun α o => B o α) hB hPQ
  have hZModIdentity_10 : SubmoduleCondition_2 sc.τ E (fun α => lieLeNorm fun o => B o α) := by
    refine ⟨squarefreeInProof_10, fun α => (hValuePos_60 α).trans ?_⟩
    have hQPos : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have hExpPosIdentity : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
    push_cast
    rw [div_le_iff₀ hQPos]
    calc ((P : ℕ) : ℝ) ^ sc.n ≤ g.β⁻¹ * (((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c) := by
          rw [← mul_assoc, mul_comm g.β⁻¹, mul_assoc]
          refine le_mul_of_one_le_right (by positivity) ?_
          rw [le_inv_mul_iff₀ (by linarith)]
          simpa using hKLeMax
      _ ≤ sc.τ * Q α := mul_le_mul isLtInProof_6.1.2 (hQP α) (by positivity) (le_trans (by positivity) isLtInProof_6.1.2)
  have hInjectiveEqAlgebraMap : Function.Injective fun v => ((ν v : ℤ) : AlgebraicClosureZMod P) := by
    intro v v' h
    refine hinj ((algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P)).injective ?_)
    simp only [map_intCast]
    exact h
  have hsK : ∀ v, (((s - ν v : ℤ)) : AlgebraicClosureZMod P) ≠ 0 := by
    intro v h
    refine hsne v ?_
    have h2 : ((s - ν v : ℤ) : ZMod (P : ℕ)) = 0 :=
      (algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P)).injective (by rw [map_intCast, map_zero]; exact h)
    rw [Int.cast_sub, sub_eq_zero] at h2
    exact h2
  have hbrImpl := HCATheory.placeDistinct w P h7 e (fun α => (J α).of_applyInProof) hC.finsuppEqAdd ν σ' s squarefreeInProof_10
  have hd := hDepGt_4 E hZModIdentity_10 hInjectiveEqAlgebraMap hsK _ hbrImpl.1
  rw [hbrImpl.2] at hd
  set X := radius (fibZMod (P : ℕ) (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.rangeBound P ν) (HCATheory.coreInProof_14 w P h7 sc.n e st σ' E)
    (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.existsIdealMvPolynomial P s)) with hX
  have hK : (0 : ℝ) < (k : ℝ) * σ' := by
    have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have : (0 : ℝ) < (σ' : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hσ1
    positivity
  have hClosedBallMembership : 0 ≤ X := by rw [hX]; exact dist_nonneg
  refine ⟨((k : ℝ) * σ')⁻¹ * X, by positivity, ?_, ?_⟩
  · have hLoNonneg_2 : (0 : ℝ) ≤ lo := by linarith [hσ1, (show (1 : ℝ) ≤ σ' by exact_mod_cast hσ1)]
    have hHiNonneg : (0 : ℝ) ≤ hi := by linarith
    have hSubringMembershipIdentity : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal lo hLoNonneg_2
    have hToNNRealEqCoeToNNReal_3 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal hi hHiNonneg
    have hcard : (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.rangeBound (P : ℕ) ν).card = k := ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.onePointIdentity hinj
    have hwit := powLeCard_17 (w.sys        P h7) w.fueterPolyaConjectureStatement (a := st (e.up ())) (c := st (e.lo ()))
      (J _).of_applyInProof (J _).of_applyInProof hC.depth (hC.of_applyInProof _) (hC.of_applyInProof _)
      (fun j μ _ => ⟨(hC.finsuppEqAdd () j  μ).1, (hC.finsuppEqAdd () j μ).2.1⟩) (J _).le_one
      (lo := lo.toNNReal) (hi := hi.toNNReal)
      (NNReal.coe_le_coe.mp (by
        rw [NNReal.coe_one, hSubringMembershipIdentity]
        exact le_trans (by exact_mod_cast hσ1) realInProof_65))
      (by rw [hToNNRealEqCoeToNNReal_3, hSubringMembershipIdentity]; exact hhi)
      (fun j μ h => by rw [hSubringMembershipIdentity, hToNNRealEqCoeToNNReal_3]; exact hs _ j μ h)
      (HCATheory.evalAddMonoidHomZModGt_5                 squarefreeInProof_10 (HCATheory.injectiveNe_2 e))
      (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.rangeBound (P : ℕ) ν) (by rw [hcard]; exact hk)
      (σ := σ') (NNReal.coe_le_coe.mp  (by rw [hSubringMembershipIdentity]; exact realInProof_65))
      (fun j μ => (hC.finsuppEqAdd () j μ).2.2.2)
      (NNReal.coe_le_coe.mp (by
        simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, hToNNRealEqCoeToNNReal_3, hcard]
        exact hMulLeCard))
      (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.existsIdealMvPolynomial (P : ℕ) s)
    have hPropDecidable : sc.lo ≤ ((P : ℕ) : ℝ) := hPY.1
    rw [rangeIoiIdentity_11 w.fueterPolyaConjectureStatement hPropDecidable (J _).supp (J _).supp,
      subIdentity_87 w.fueterPolyaConjectureStatement hPropDecidable (J _).of_applyInProof.1 (J _).of_applyInProof.1 (J _).le_one (J _).le_one (J _).supp (J _).supp,
      hcard] at hwit
    rw [hToNNRealEqCoeToNNReal_3] at hwit
    have hsq : rangeIoi_4 sc.n st = rangeIoi sc.n (st (e.up ())) (st (e.up ())) +
        rangeIoi sc.n (st (e.lo ()))    (st (e.lo ())) := by
      unfold rangeIoi_4
      rw [(HCATheory.univIdentity_38 e).1,       Finset.sum_pair (HCATheory.univIdentity_38 e).2]
    have torsionPoints : rangeIoi_10 e sc.n st = rangeIoi_8 sc.n (st (e.up ())) - rangeIoi_8 sc.n (st (e.lo ())) := by
      unfold rangeIoi_10
      rw [Fintype.sum_unique]
    have hInrMvPolynomial : X ^ 2 ≤ ((k : ℝ) * σ') ^ 2 * rangeIoi_4 sc.n st - 2 * ((k : ℝ) * σ') * rangeIoi_10 e sc.n st +
        2 * m * hi ^ 2 * Real.log 2    := by
      rw [hsq, torsionPoints]
      have : X ^ 2 = radius (fibZMod (P : ℕ) (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.rangeBound P ν)
          (fun v => labSpanRange (w.sys P   h7) sc.n (σ' • st (e.up ())) (σ' • st (e.lo ())) (E (e.up ())) (E (e.lo ())) v)
          (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.existsIdealMvPolynomial P s)) ^ 2 := rfl
      rw [this]
      refine hwit.trans (le_of_eq ?_)
      ring
    calc (((k : ℝ) * σ')⁻¹ * X) ^ 2    = X ^ 2 / ((k : ℝ) * σ') ^ 2 := by
          rw [mul_pow, inv_pow, inv_mul_eq_div]
      _ ≤ (((k : ℝ) * σ') ^ 2 * rangeIoi_4 sc.n st - 2 * ((k : ℝ) * σ') * rangeIoi_10 e sc.n st +
            2 * m * hi ^ 2 * Real.log  2) / ((k : ℝ) * σ') ^ 2 :=
          div_le_div_of_nonneg_right   hInrMvPolynomial (by positivity)
      _ = _ := by
          field_simp
  · have h2 : radius ((((k : ℝ≥0) * σ')⁻¹) • (w.core P).evalEqZero_2 (fibZMod (P : ℕ) (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.rangeBound P ν)
        (HCATheory.coreInProof_14 w P h7 sc.n e st σ' E) (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.existsIdealMvPolynomial P s))) = ((k : ℝ) * σ')⁻¹ * X := by
      rw [RadialMetricAction.valuationIdentity_3, ((w.core P).isometryDistEqEq_2 _ 0).2]
      push_cast
      rfl
    have h1 : radius ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y B) =
        radius (w.A.reduceFiltration P ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y B)) :=
      (ArithmeticGaussianGeometry.resIdentity_3 P _).symm
    rw [h1]
    have h3 := dist_triangle (w.A.reduceFiltration P ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v =>
      famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y B))
      ((((k : ℝ≥0) * σ')⁻¹) • (w.core P).evalEqZero_2 (fibZMod (P : ℕ) (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.rangeBound P ν)
        (HCATheory.coreInProof_14 w P h7 sc.n e st σ' E) (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.existsIdealMvPolynomial P s))) 0
    change dist _ 0 ≤ _
    change _ ≤ _ + radius _ at h3
    rw [h2] at h3
    linarith

end ArtinLSeries.BoxNeZeroTheory_2
