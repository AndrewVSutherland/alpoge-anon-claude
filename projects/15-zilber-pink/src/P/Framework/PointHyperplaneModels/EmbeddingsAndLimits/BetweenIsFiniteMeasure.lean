module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {I : Type*}

def ContinuousTendstoCondition (μ : I → Measure E) (l : Filter I) (γ : Measure E) : Prop :=
  ∀ f : E → ℝ, Continuous f → ∀ B, (∀ p, |f p| ≤ B) →
    Tendsto (fun i => ∫ p, f p ∂μ i) l (𝓝 (∫ p, f p ∂γ))

theorem integrableInProof_6 {μ : Measure E} [IsFiniteMeasure μ] {f : E → ℝ} (hf : Continuous f)
    {B : ℝ} (hB : ∀ p, |f p| ≤ B) : Integrable f μ :=
  Integrable.mono' (integrable_const B) hf.aestronglyMeasurable
    (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (hB p))

omit [BorelSpace E] in
theorem realLeIntegral {μ : Measure E} [IsFiniteMeasure μ]
    (int : Integrable (fun p => ‖p‖ ^ 2) μ) {R : ℝ} (hR : 0 < R) :
    μ.real (Metric.closedBall 0 R)ᶜ ≤ (∫ p, ‖p‖ ^ 2 ∂μ) / R ^ 2 := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono fun p hp => ?_) (by positivity)).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun p => by positivity) int (R ^ 2))
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hp
  exact pow_le_pow_left₀ hR.le hp.le 2

theorem existsMeasureIsFiniteMeasure [ProperSpace E] (𝒰 : Ultrafilter I) (μ : I → Measure E)
    [∀ i, IsFiniteMeasure (μ i)] (int : ∀ i, Integrable (fun p => ‖p‖ ^ 2) (μ i)) {C M : ℝ}
    (hC : ∀ᶠ i in (𝒰 : Filter I), (μ i).real univ ≤ C)
    (hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂μ i ≤ M) :
    ∃ γ : Measure E, IsFiniteMeasure γ ∧ ContinuousTendstoCondition μ 𝒰 γ := by
  let K : ℕ → Set E := fun n => Metric.closedBall 0 ((n : ℝ) + 1)
  let u : ℕ → ℝ≥0 := fun n => M.toNNReal / ((n + 1 : ℕ) : ℝ≥0)
  have hu : Tendsto u atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat M.toNNReal).comp (tendsto_add_atTop_nat 1)
  have hK : ∀ n, IsCompact (K n) := fun n => isCompact_closedBall _ _
  have hmono : Monotone K := fun a b hab =>
    Metric.closedBall_subset_closedBall (by simpa using hab)
  have hS := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le C.toNNReal hu hK
    (Or.inr hmono)
  let ν : I → FiniteMeasure E := fun i => ⟨μ i, inferInstance⟩
  have logHeightLeFinrank : ∀ᶠ i in (𝒰 : Filter I),
      ν i ∈ {ρ : FiniteMeasure E | ρ.mass ≤ C.toNNReal ∧ ∀ n, ρ (K n)ᶜ ≤ u n} := by
    filter_upwards [hC, hM] with i indepInProof_40 hLe_76
    refine ⟨?_, fun n => ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
      exact indepInProof_40.trans (le_max_left _ _)
    · have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [← NNReal.coe_le_coe]
      simp only [u, NNReal.coe_div, Real.coe_toNNReal', Nat.cast_add, Nat.cast_one]
      refine (realLeIntegral                        (int i) hR).trans ?_
      calc _ ≤ max M 0 / ((n : ℝ) + 1) ^ 2 := by gcongr; exact hLe_76.trans (le_max_left _ _)
        _ ≤ _ :=
          div_le_div_of_nonneg_left (le_max_right _ _) hR (le_self_pow₀ (by simp) two_ne_zero)
  obtain ⟨γ, -, hγ⟩ := hS.ultrafilter_le_nhds (𝒰.map ν) (le_principal_iff.2 logHeightLeFinrank)
  exact ⟨γ, inferInstance, fun f hf B hB => FiniteMeasure.tendsto_iff_forall_integral_tendsto.1
    (show Tendsto ν 𝒰 (𝓝 γ) from hγ) (BoundedContinuousFunction.ofNormedAddCommGroup f hf B
      fun p => (Real.norm_eq_abs _).trans_le (hB p))⟩

variable {μ : I → Measure E} [∀ i, IsFiniteMeasure (μ i)] {l : Filter I} [l.NeBot] {γ : Measure E}
  [IsFiniteMeasure γ]

theorem ContinuousTendstoCondition.tailLeENNReal (h : ContinuousTendstoCondition μ l γ) {g : E → ℝ} (hg : Continuous g)
    (h0 : ∀ p, 0 ≤ g p) (int : ∀ i, Integrable g (μ i)) {M : ℝ}
    (hM : ∀ᶠ i in l, ∫ p, g p ∂μ i ≤ M) : Integrable g γ ∧ ∫ p, g p ∂γ ≤ M := by
  have hM0Impl : 0 ≤ M := let ⟨_, hi⟩ := hM.exists; (integral_nonneg h0).trans hi
  have hc : ∀ n : ℕ, Continuous fun p => min (g p) (n : ℝ) := fun n => hg.min continuous_const
  have hb : ∀ (n : ℕ) p, |min (g p) (n : ℝ)| ≤ n := fun n p =>
    abs_le.2 ⟨by linarith [le_min (h0 p) (Nat.cast_nonneg (α := ℝ) n)], min_le_right _ _⟩
  have hn : ∀ n : ℕ, ∫ p, min (g p) (n : ℝ) ∂γ ≤ M := fun n => by
    refine le_of_tendsto (h _ (hc n) n (hb n)) ?_
    filter_upwards [hM] with i hi
    exact (integral_mono (integrableInProof_6 (hc n) (hb n)) (int i)
      fun p => min_le_left _ _).trans hi
  have hlinImpl : ∫⁻ p, ENNReal.ofReal (g p) ∂γ ≤ ENNReal.ofReal M := by
    refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
      (f := fun (n : ℕ) p => ENNReal.ofReal (min (g p) (n : ℝ)))
      (fun n => (hc n).measurable.ennreal_ofReal.aemeasurable)
      (ae_of_all _ fun p a b hab => ENNReal.ofReal_le_ofReal
        (min_le_min_left _ (Nat.cast_le.2 hab))) (ae_of_all _ fun p => ?_)) fun n => ?_
    · refine ENNReal.tendsto_ofReal (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop ⌈g p⌉₊] with n hn
      exact (min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))).symm
    · rw [← ofReal_integral_eq_lintegral_ofReal (integrableInProof_6 (hc n) (hb n))
        (ae_of_all _ fun p => le_min (h0 p) n.cast_nonneg)]
      exact ENNReal.ofReal_le_ofReal (hn n)
  refine ⟨⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2
    (hlinImpl.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hg.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hM0Impl hlinImpl

def evalInProof_2 (A : ℝ) (p : E) : ℝ := max (‖p‖ - A) 0 ^ 2

omit [MeasurableSpace E] [BorelSpace E] in
private theorem evalNonnegInProof (A : ℝ) (p : E) : 0 ≤ evalInProof_2 A p := sq_nonneg _

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuousEval (A : ℝ) : Continuous (evalInProof_2 A : E → ℝ) :=
  ((continuous_norm.sub continuous_const).max continuous_const).pow 2

omit [MeasurableSpace E] [BorelSpace E] in
theorem normLeEval_2 (A : ℝ) (p : E) : ‖p‖ ^ 2 ≤ 2 * A ^ 2 + 2 * evalInProof_2 A p := by
  unfold evalInProof_2
  nlinarith [le_max_left (‖p‖ - A) 0, norm_nonneg p, sq_nonneg (A - max (‖p‖ - A) 0)]

omit [MeasurableSpace E] [BorelSpace E] in
theorem evalLeRange (A : ℝ) (p : E) : evalInProof_2 A p ≤ 2 * A ^ 2 + 2 * ‖p‖ ^ 2 := by
  unfold evalInProof_2
  rcases max_cases (‖p‖ - A) 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith [sq_nonneg (‖p‖ + A)]

theorem integrableInProof_4 {ν : Measure E} [IsFiniteMeasure ν]
    (int : Integrable (fun p => ‖p‖ ^ 2) ν) {f : E → ℝ} (hf : Continuous f) {K K' : ℝ}
    (hK : ∀ p, |f p| ≤ K + K' * ‖p‖ ^ 2) : Integrable f ν :=
  Integrable.mono' (g := fun p => K + K' * ‖p‖ ^ 2) ((integrable_const K).add (int.const_mul K'))
    hf.aestronglyMeasurable (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hK p)

theorem integrableEval {ν : Measure E} [IsFiniteMeasure ν] (int : Integrable (fun p => ‖p‖ ^ 2) ν)
    (A : ℝ) : Integrable (evalInProof_2 A) ν :=
  integrableInProof_4 (K := 2 * A ^ 2) (K' := 2) int (continuousEval A) fun p => by
    rw [abs_of_nonneg (evalNonnegInProof A p)]; exact evalLeRange A p

theorem integralLeReal_2 {ν : Measure E} [IsFiniteMeasure ν]
    (int : Integrable (fun p => ‖p‖ ^ 2) ν) (A : ℝ) :
    ∫ p, ‖p‖ ^ 2 ∂ν ≤ 2 * A ^ 2 * ν.real univ + 2 * ∫ p, evalInProof_2 A p ∂ν := by
  have hi : Integrable (fun p => 2 * evalInProof_2 A p) ν := (integrableEval int A).const_mul 2
  have h := integral_mono (g := fun p => 2 * A ^ 2 + 2 * evalInProof_2 A p) int
    ((integrable_const _).add hi) (fun p => normLeEval_2 A p)
  rw [integral_add (integrable_const _) hi, integral_const, integral_const_mul, smul_eq_mul] at h
  linarith

private def aevalEqRange (L x : ℝ) : ℝ := max (-L) (min L x)

private theorem rBound_20 {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : |aevalEqRange L x| ≤ L :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuousInProof_30 (L : ℝ) {f : E → ℝ} (hf : Continuous f) :
    Continuous fun p => aevalEqRange L (f p) :=
  continuous_const.max (continuous_const.min hf)

private theorem maxMin_14 {ν : Measure E} [IsFiniteMeasure ν]
    (int : Integrable (fun p => ‖p‖ ^ 2) ν) {f : E → ℝ} (hf : Continuous f) {K : ℝ}
    (hK : ∀ p, |f p| ≤ K * (1 + ‖p‖ ^ 2)) (A : ℝ) :
    |∫ p, f p ∂ν - ∫ p, aevalEqRange (K * (1 + 2 * A ^ 2)) (f p) ∂ν| ≤ 2 * K * ∫ p, evalInProof_2 A p ∂ν := by
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0)
  have hL : 0 ≤ K * (1 + 2 * A ^ 2) := mul_nonneg hK0 (by positivity)
  have hfi : Integrable f ν :=
    integrableInProof_4 (K := K) (K' := K) int hf fun p => by linarith [hK p]
  have hci := integrableInProof_6 (μ := ν) (continuousInProof_30 _ hf) fun p => rBound_20 hL (f p)
  rw [← integral_sub hfi hci, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrableEval int A).const_mul _) (ae_of_all _ fun p => ?_)
  have h1 := abs_le.1 (hK p)
  have h2 := mul_le_mul_of_nonneg_left (normLeEval_2 A p) hK0
  have h3 := mul_nonneg hK0 (evalNonnegInProof A p)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> simp only [aevalEqRange, max_def, min_def] <;> split_ifs <;> nlinarith

theorem ContinuousTendstoCondition.tendstoGtIntegral_2 (h : ContinuousTendstoCondition μ l γ)
    (int : ∀ i, Integrable (fun p => ‖p‖ ^ 2) (μ i)) (hIntegrableGtNorm : Integrable (fun p => ‖p‖ ^ 2) γ)
    (hU : ∀ ε > 0, ∃ A, ∀ᶠ i in l, ∫ p, evalInProof_2 A p ∂μ i ≤ ε) {f : E → ℝ} (hf : Continuous f) {K : ℝ}
    (hK : ∀ p, |f p| ≤ K * (1 + ‖p‖ ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂μ i) l (𝓝 (∫ p, f p ∂γ)) := by
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hK1 : (0 : ℝ) < 6 * (K + 1) := by linarith
  have hδ := mul_div_cancel₀ ε hK1.ne'
  have hValueNonneg := div_pos hε hK1
  obtain ⟨A, hA⟩ := hU _ hValueNonneg
  have hCardIdentity_25 := (h.tailLeENNReal (continuousEval A) (evalNonnegInProof A)
    (fun i => integrableEval (int i) A) hA).2
  have hL : 0 ≤ K * (1 + 2 * A ^ 2) := mul_nonneg hK0 (by positivity)
  have hlim := Metric.tendsto_nhds.1 (h _ (continuousInProof_30 _ hf) _ fun p => rBound_20 hL (f p))
    (ε / 3) (by positivity)
  filter_upwards [hlim, hA] with i hi coeffInProof_62
  obtain ⟨e1, e2⟩ := abs_le.1 (maxMin_14 (int i) hf hK A)
  obtain ⟨e3Impl, e4⟩ := abs_le.1 (maxMin_14 hIntegrableGtNorm hf hK A)
  rw [Real.dist_eq, abs_sub_lt_iff] at hi ⊢
  have b1Impl := mul_le_mul_of_nonneg_left coeffInProof_62 (by linarith : (0 : ℝ) ≤ 2 * K)
  have b2Impl := mul_le_mul_of_nonneg_left hCardIdentity_25 (by linarith : (0 : ℝ) ≤ 2 * K)
  constructor <;> linarith

omit [l.NeBot] in
private theorem continuousLeReal_3 {F G : Set E} (hF : IsClosed F) (hG : IsOpen G)
    (h : F ⊆ G) : ∃ f : E → ℝ, Continuous f ∧ (∀ z, |f z| ≤ 1) ∧
      ∀ (ν : Measure E) [IsFiniteMeasure ν], ν.real F ≤ ∫ z, f z ∂ν ∧ ∫ z, f z ∂ν ≤ ν.real G := by
  obtain ⟨f, h0, h1, h01Impl⟩ := exists_continuous_zero_one_of_isClosed hG.isClosed_compl hF
    (disjoint_compl_left_iff_subset.2 h)
  have hlo : F.indicator 1 ≤ ⇑f := indicator_le' (fun z hz => by simp [h1 hz]) fun z _ => (h01Impl z).1
  have hhi : ⇑f ≤ G.indicator 1 := le_indicator (fun z _ => (h01Impl z).2) fun z hz => (h0 hz).le
  have hb : ∀ z, |f z| ≤ 1 := fun z => abs_le.2 ⟨by linarith [(h01Impl z).1], (h01Impl z).2⟩
  refine ⟨f, f.continuous, hb, fun ν _ => ?_⟩
  have hfi : Integrable f ν := integrableInProof_6 f.continuous hb
  rw [← integral_indicator_one hF.measurableSet, ← integral_indicator_one hG.measurableSet]
  exact ⟨integral_mono ((integrable_const (1 : ℝ)).indicator hF.measurableSet) hfi hlo,
    integral_mono hfi ((integrable_const (1 : ℝ)).indicator hG.measurableSet) hhi⟩

theorem ContinuousTendstoCondition.realLeV (h : ContinuousTendstoCondition μ l γ) {F G : Set E} (hF : IsClosed F)
    (hG : IsOpen G) (hFG : F ⊆ G) :
    (∀ v, Tendsto (fun i => (μ i).real F) l (𝓝 v) → v ≤ γ.real G) ∧
      ∀ (g : I → ℝ) v, Tendsto g l (𝓝 v) → (∀ i, (μ i).real G ≤ g i) → γ.real F ≤ v := by
  obtain ⟨f, hf, hb, hν⟩ := continuousLeReal_3 hF hG hFG
  have ht := h f hf 1 hb
  refine ⟨fun v hvImpl => ?_, fun g v hg hDerivativeIdentity_2 => ?_⟩
  · exact (le_of_tendsto_of_tendsto' hvImpl ht fun i => (hν (μ i)).1).trans (hν γ).2
  · exact (hν γ).1.trans (le_of_tendsto_of_tendsto' ht hg fun i => (hν (μ i)).2.trans (hDerivativeIdentity_2 i))

end ArithmeticProofFramework
