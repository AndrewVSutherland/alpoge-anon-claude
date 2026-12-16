import P.MilnorWoodMethod.L2RiemannRoch.SaturationPointCount

noncomputable section

namespace Arithmetic.MilnorWood.CountImpl

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space detIdentity)

namespace hcontFderivIdentity

def isPullbackSpec (δ : ℝ) : Set ℂ := ball (0 : ℂ) δ \ {0}

lemma measurableSetInProof_30 (δ : ℝ) : MeasurableSet (isPullbackSpec δ) :=
  measurableSet_ball.diff (measurableSet_singleton 0)

lemma volumeLtTop_3 (δ : ℝ) : volume (isPullbackSpec δ) < ⊤ :=
  (measure_mono sdiff_subset).trans_lt measure_ball_lt_top

lemma normIff_5 {δ : ℝ} {s : ℂ} : s ∈ isPullbackSpec δ ↔ s ≠ 0 ∧ ‖s‖ < δ := by
  simp [isPullbackSpec, and_comm]

lemma eNNRealLtTop_5 {δ M : ℝ} {v : ℂ → ℝ} (h : ∀ s ∈ isPullbackSpec δ, v s ≤ M) :
    ∫⁻ s in isPullbackSpec δ, ENNReal.ofReal (v s) < ⊤ := by
  calc ∫⁻ s in isPullbackSpec δ, ENNReal.ofReal (v s) ≤ ∫⁻ _ in isPullbackSpec δ, ENNReal.ofReal M :=
        setLIntegral_mono' (measurableSetInProof_30 δ) fun s hs => ENNReal.ofReal_le_ofReal (h s hs)
    _ = ENNReal.ofReal M * volume (isPullbackSpec δ) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volumeLtTop_3 δ)

lemma eNNRealLtTop_3 {δ K : ℝ} {u v : ℂ → ℝ} (hK : 0 ≤ K) (h : ∀ s ∈ isPullbackSpec δ, u s ≤ K * v s)
    (hvImpl : ∫⁻ s in isPullbackSpec δ, ENNReal.ofReal (v s) < ⊤) : ∫⁻ s in isPullbackSpec δ, ENNReal.ofReal (u s) < ⊤ := by
  have : ∫⁻ s in isPullbackSpec δ, ENNReal.ofReal (u s) ≤
      ENNReal.ofReal K * ∫⁻ s in isPullbackSpec δ, ENNReal.ofReal (v s) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (measurableSetInProof_30 δ) fun s hs => ?_
    rw [← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (h s hs)
  exact this.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvImpl)

lemma eNNRealIff_2 {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    ∫⁻ s in isPullbackSpec δ, ENNReal.ofReal (‖s‖ ^ y) < ⊤ ↔ -2 < y := by
  set f : ℝ → ℝ := (Ioo 0 δ).indicator fun t => t ^ y with hfdefImpl
  have hmem : ∀ s : ℂ, ‖s‖ ∈ Ioo 0 δ ↔ s ∈ isPullbackSpec δ := by
    intro s; rw [normIff_5, mem_Ioo, norm_pos_iff]
  have hf : ∀ s : ℂ, ENNReal.ofReal (f ‖s‖) =
      (isPullbackSpec δ).indicator (fun s : ℂ => ENNReal.ofReal (‖s‖ ^ y)) s := by
    intro s
    by_cases hs : s ∈ isPullbackSpec δ
    · rw [indicator_of_mem hs, hfdefImpl, indicator_of_mem ((hmem s).2 hs)]
    · rw [indicator_of_notMem hs, hfdefImpl, indicator_of_notMem (mt (hmem s).1 hs),
        ENNReal.ofReal_zero]
  have hfm : Measurable f := (measurable_id.pow_const y).indicator measurableSet_Ioo
  have rEqZero : ∀ t, 0 ≤ f t := fun t => by
    rw [hfdefImpl]; exact indicator_nonneg (fun t ht => Real.rpow_nonneg ht.1.le _) t
  have h1 : ∫⁻ s in isPullbackSpec δ, ENNReal.ofReal (‖s‖ ^ y) = ∫⁻ s : ℂ, ENNReal.ofReal (f ‖s‖) := by
    rw [← lintegral_indicator (measurableSetInProof_30 δ)]
    exact lintegral_congr fun s => (hf s).symm
  rw [h1, lt_top_iff_ne_top, lintegral_ofReal_ne_top_iff_integrable
    (f := fun s : ℂ => f ‖s‖) (hfm.comp measurable_norm).aestronglyMeasurable
    (Eventually.of_forall fun s => rEqZero _),
    integrable_fun_norm_addHaar volume, Complex.finrank_real_complex]
  have h2 : (fun t : ℝ => t ^ (2 - 1) • f t) = (Ioo 0 δ).indicator fun t => t ^ (y + 1) := by
    funext t
    by_cases ht : t ∈ Ioo 0 δ
    · rw [indicator_of_mem ht, hfdefImpl, indicator_of_mem ht, smul_eq_mul,
        Real.rpow_add_one ht.1.ne']
      norm_num; ring
    · rw [indicator_of_notMem ht, hfdefImpl, indicator_of_notMem ht, smul_zero]
  rw [h2, integrableOn_iff_integrable_of_support_subset, integrable_indicator_iff measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff hδ]
  · constructor <;> intro h <;> linarith
  · intro t ht
    by_contra h'
    exact ht (indicator_of_notMem (fun h'' => h' h''.1) _)

lemma subIdentity_138 {e : ℕ} {r δ : ℝ} (he : 0 < e) (hδ1 : δ ≤ 1) (hδr : δ ≤ r / 2) :
    isPullbackSpec δ ⊆ arithmeticInProof_5 e (r / 2) := by
  intro s hs
  rw [normIff_5] at hs
  refine ⟨hs.1, ?_⟩
  calc ‖s‖ ^ e ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _) (hs.2.le.trans hδ1) he.ne'
    _ < δ := hs.2
    _ ≤ r / 2 := hδr

lemma eNNRealIff_3 {e : ℕ} {r δ : ℝ} (he : 0 < e) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hδr : δ ≤ r / 2) {v : ℂ → ℝ} (hvImpl : ContinuousOn v (arithmeticInProof_5 e r)) :
    ∫⁻ s in arithmeticInProof_5 e (r / 2), ENNReal.ofReal (v s) < ⊤ ↔
      ∫⁻ s in isPullbackSpec δ, ENNReal.ofReal (v s) < ⊤ := by
  have hsub := subIdentity_138 he hδ1 hδr
  set K : Set ℂ := {s | δ ≤ ‖s‖ ∧ ‖s‖ ^ e ≤ r / 2} with hLogIdentity_4
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le (continuous_norm.pow e) continuous_const)
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨max 1 (r / 2), fun s hs => ?_⟩
      rw [mem_closedBall, dist_zero_right]
      by_cases h : ‖s‖ ≤ 1
      · exact h.trans (le_max_left _ _)
      · push Not at h
        exact (le_self_pow₀ h.le he.ne').trans (hs.2.trans (le_max_right _ _))
  have hMulEqLeTrans_2 : K ⊆ arithmeticInProof_5 e r := fun s hs =>
    ⟨norm_pos_iff.1 (hδ.trans_le hs.1), hs.2.trans_lt (by linarith)⟩
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hvImpl.mono hMulEqLeTrans_2)
  have hK : ∫⁻ s in K, ENNReal.ofReal (v s) < ⊤ := by
    calc ∫⁻ s in K, ENNReal.ofReal (v s) ≤ ∫⁻ _ in K, ENNReal.ofReal M :=
          setLIntegral_mono' hKc.measurableSet fun s hs => ENNReal.ofReal_le_ofReal
            ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM s hs))
      _ = ENNReal.ofReal M * volume K := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKc.measure_lt_top
  constructor
  · intro h; exact (lintegral_mono_set hsub).trans_lt h
  · intro h
    have hcov : arithmeticInProof_5 e (r / 2) ⊆ isPullbackSpec δ ∪ K := by
      intro s hs
      by_cases h1 : ‖s‖ < δ
      · exact Or.inl (normIff_5.2 ⟨hs.1, h1⟩)
      · exact Or.inr ⟨not_lt.1 h1, hs.2.le⟩
    calc ∫⁻ s in arithmeticInProof_5 e (r / 2), ENNReal.ofReal (v s)
        ≤ ∫⁻ s in isPullbackSpec δ ∪ K, ENNReal.ofReal (v s) := lintegral_mono_set hcov
      _ ≤ _ := lintegral_union_le _ _ _
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨h, hK⟩

lemma derivEqElim (β : Option ℂ) (e : ℕ) (s : ℂ) :
    ‖deriv (elimInProof_11 β e) s‖ = e * ‖s‖ ^ elimInProof_54 β e := by
  cases β with
  | none =>
    have h : elimInProof_11 none e = fun s : ℂ => s ^ (-(e : ℤ)) := by
      funext s; simp [elimInProof_11, zpow_neg, zpow_natCast]
    rw [h, deriv_zpow, norm_mul, norm_zpow]
    simp [elimInProof_54]
    left; ring_nf
  | some b =>
    have h : elimInProof_11 (some b) e = fun s : ℂ => b + s ^ ((e : ℤ)) := by
      funext s; simp [elimInProof_11, zpow_natCast]
    rw [h, deriv_const_add, deriv_zpow, norm_mul, norm_zpow]
    simp [elimInProof_54]


def SubringMapsCondition (δ : ℝ) (w : ℂ → ℝ) (y : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ s ∈ isPullbackSpec δ, c * ‖s‖ ^ y ≤ w s ∧ w s ≤ C * ‖s‖ ^ y

lemma SubringMapsCondition.mono {δ δ' y : ℝ} {w : ℂ → ℝ} (h : SubringMapsCondition δ w y) (hδ : δ' ≤ δ) : SubringMapsCondition δ' w y := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  exact ⟨c, C, hc, hC, fun s hs => h s (by rw [normIff_5] at hs ⊢; exact ⟨hs.1, hs.2.trans_le hδ⟩)⟩

lemma SubringMapsCondition.congr {δ y : ℝ} {w w' : ℂ → ℝ} (h : SubringMapsCondition δ w y) (hw : ∀ s ∈ isPullbackSpec δ, w s = w' s) :
    SubringMapsCondition δ w' y := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  exact ⟨c, C, hc, hC, fun s hs => hw s hs ▸ h s hs⟩

lemma SubringMapsCondition.of_eqImpl {δ y y' : ℝ} {w : ℂ → ℝ} (h : SubringMapsCondition δ w y) (hy : y = y') : SubringMapsCondition δ w y' := hy ▸ h

lemma SubringMapsCondition.mul {δ y y' : ℝ} {w w' : ℂ → ℝ} (h : SubringMapsCondition δ w y) (h' : SubringMapsCondition δ w' y') :
    SubringMapsCondition δ (fun s => w s * w' s) (y + y') := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  obtain ⟨c', C', hc', hC', h'⟩ := h'
  refine ⟨c * c', C * C', mul_pos hc hc', mul_nonneg hC hC', fun s hs => ?_⟩
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 (normIff_5.1 hs).1
  have pyImpl := Real.rpow_pos_of_pos hs0 y
  have hRpowPosOfPosIdentity_3 := Real.rpow_pos_of_pos hs0 y'
  have a1 := h s hs
  have a2 := h' s hs
  have finsuppStrictBound : 0 ≤ w s := (by positivity : (0 : ℝ) ≤ c * ‖s‖ ^ y).trans a1.1
  have hNormIdentity_3 : 0 ≤ w' s := (by positivity : (0 : ℝ) ≤ c' * ‖s‖ ^ y').trans a2.1
  rw [Real.rpow_add hs0]
  constructor
  · calc c * c' * (‖s‖ ^ y * ‖s‖ ^ y') = (c * ‖s‖ ^ y) * (c' * ‖s‖ ^ y') := by ring
      _ ≤ w s * w' s := mul_le_mul a1.1 a2.1 (by positivity) finsuppStrictBound
  · calc w s * w' s ≤ (C * ‖s‖ ^ y) * (C' * ‖s‖ ^ y') := mul_le_mul a1.2 a2.2 hNormIdentity_3 (by positivity)
      _ = C * C' * (‖s‖ ^ y * ‖s‖ ^ y') := by ring

lemma eNNRealIff_4 {δ y : ℝ} (hδ : 0 < δ) {w : ℂ → ℝ} (h : SubringMapsCondition δ w y) :
    ∫⁻ s in isPullbackSpec δ, ENNReal.ofReal (w s) < ⊤ ↔ -2 < y := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  rw [← eNNRealIff_2 hδ y]
  constructor
  · intro hw
    refine eNNRealLtTop_3 (K := c⁻¹) (inv_nonneg.2 hc.le) (fun s hs => ?_) hw
    rw [le_inv_mul_iff₀ hc]
    exact (h s hs).1
  · intro hp
    exact eNNRealLtTop_3 hC (fun s hs => (h s hs).2) hp

lemma eNNRealIff {δ y : ℝ} {w : ℂ → ℝ} (F : ℂ → ℂ) (h : SubringMapsCondition δ w y) :
    ∫⁻ s in isPullbackSpec δ, ENNReal.ofReal (‖F s‖ ^ 2 * w s) < ⊤ ↔
      ∫⁻ s in isPullbackSpec δ, ENNReal.ofReal (‖F s‖ ^ 2 * ‖s‖ ^ y) < ⊤ := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  constructor
  · intro hw
    refine eNNRealLtTop_3 (K := c⁻¹) (inv_nonneg.2 hc.le) (fun s hs => ?_) hw
    rw [le_inv_mul_iff₀ hc]
    calc c * (‖F s‖ ^ 2 * ‖s‖ ^ y) = ‖F s‖ ^ 2 * (c * ‖s‖ ^ y) := by ring
      _ ≤ ‖F s‖ ^ 2 * w s := mul_le_mul_of_nonneg_left (h s hs).1 (by positivity)
  · intro hp
    refine eNNRealLtTop_3 hC (fun s hs => ?_) hp
    calc ‖F s‖ ^ 2 * w s ≤ ‖F s‖ ^ 2 * (C * ‖s‖ ^ y) :=
          mul_le_mul_of_nonneg_left (h s hs).2 (by positivity)
      _ = C * (‖F s‖ ^ 2 * ‖s‖ ^ y) := by ring

lemma normPos_5 (l : ModelCondition) {δ : ℝ} (hδ : 0 < δ) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (isPullbackSpec δ))
    (hL : ∫⁻ s in isPullbackSpec δ, ‖G s‖ₑ ^ 2 < ⊤) : ∃ M δ' : ℝ, 0 < δ' ∧ ∀ s ∈ isPullbackSpec δ', ‖G s‖ ≤ M := by
  have hball : ∀ ξ : Space 1, ξ ∈ ball (0 : Space 1) δ ↔ ‖ξ 0‖ < δ := by
    intro ξ
    rw [mem_ball_zero_iff, pi_norm_lt_iff hδ, Fin.forall_fin_one]
  have hBallIff : ∀ ξ : Space 1, ξ ∈ {ξ ∈ ball (0 : Space 1) δ | ξ 0 ≠ 0} ↔ ξ 0 ∈ isPullbackSpec δ := by
    intro ξ
    rw [normIff_5, mem_ofPred_eq, hball, and_comm]
  have hproj : Differentiable ℂ (fun ξ : Space 1 => ξ 0) := differentiable_apply 0
  have hclImpl : ball (0 : Space 1) δ ⊆ closure {ξ ∈ ball (0 : Space 1) δ | ξ 0 ≠ 0} := by
    have hd : Dense ((fun ξ : Space 1 => ξ 0) ⁻¹' {0}ᶜ) :=
      (dense_compl_singleton (0 : ℂ)).preimage (isOpenMap_eval 0)
    exact hd.open_subset_closure_inter isOpen_ball
  have hdiff : DifferentiableOn ℂ (fun ξ : Space 1 => G (ξ 0))
      {ξ ∈ ball (0 : Space 1) δ | ξ 0 ≠ 0} :=
    hG.comp hproj.differentiableOn (fun ξ hξ => (hBallIff ξ).1 hξ)
  have hint : ∀ ξ ∈ ball (0 : Space 1) δ, ∃ ρ > 0,
      ∫⁻ z in ball ξ ρ ∩ {ξ ∈ ball (0 : Space 1) δ | ξ 0 ≠ 0}, ‖G (z 0)‖ₑ ^ 2 < ⊤ := by
    intro ξ _
    refine ⟨1, one_pos, lt_of_le_of_lt (lintegral_mono_set inter_subset_right) ?_⟩
    have hE := volume_preserving_funUnique (Fin 1) ℂ
    have key := hE.setLIntegral_comp_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding (fun z => ‖G z‖ₑ ^ 2) (isPullbackSpec δ)
    have hsetImpl : {ξ ∈ ball (0 : Space 1) δ | ξ 0 ≠ 0} =
        (MeasurableEquiv.funUnique (Fin 1) ℂ) ⁻¹' isPullbackSpec δ := by
      ext ξ
      exact hBallIff ξ
    rw [hsetImpl]
    exact key.trans_lt hL
  obtain ⟨g, hg, hgeqImpl⟩ := l.sliceInProof_3 1 (ball 0 δ) (fun ξ => ξ 0) (fun ξ => G (ξ 0)) isOpen_ball
    hproj.differentiableOn hclImpl hdiff hint
  have hc : ContinuousAt g 0 :=
    hg.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  obtain ⟨ε, hε, hSingleEqBy⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  refine ⟨‖g 0‖ + 1, min δ ε, lt_min hδ hε, fun s hs => ?_⟩
  rw [normIff_5] at hs
  have hξ : (fun _ : Fin 1 => s) ∈ {ξ ∈ ball (0 : Space 1) δ | ξ 0 ≠ 0} := by
    rw [hBallIff, normIff_5]
    exact ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hgs : g (fun _ => s) = G s := hgeqImpl hξ
  have hd : dist (fun _ : Fin 1 => s) 0 < ε := by
    rw [dist_zero_right, pi_norm_const]
    exact hs.2.trans_le (min_le_right _ _)
  have h1 := hSingleEqBy hd
  rw [hgs, dist_eq_norm] at h1
  calc ‖G s‖ = ‖(G s - g 0) + g 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖G s - g 0‖ + ‖g 0‖ := norm_add_le _ _
    _ ≤ ‖g 0‖ + 1 := by linarith

lemma countInProof_13 (l : ModelCondition) {δ : ℝ} (hδ : 0 < δ) {F : ℂ → ℂ} (N : ℤ)
    (hF : DifferentiableOn ℂ F (isPullbackSpec δ))
    (hL : ∫⁻ s in isPullbackSpec δ, ENNReal.ofReal (‖F s‖ ^ 2 * ‖s‖ ^ ((-2 * N : ℤ) : ℝ)) < ⊤) :
    ArithmeticCountCondition F N := by
  have hG : DifferentiableOn ℂ (fun s => F s * s ^ (-N)) (isPullbackSpec δ) :=
    hF.mul (differentiableOn_zpow (-N) _ (Or.inl fun h => (normIff_5.1 h).1 rfl))
  have logMax_19 : ∫⁻ s in isPullbackSpec δ, ‖F s * s ^ (-N)‖ₑ ^ 2 < ⊤ := by
    refine lt_of_eq_of_lt (lintegral_congr fun s => ?_) hL
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul, norm_zpow,
      Real.rpow_intCast, mul_pow, ← zpow_natCast (‖s‖ ^ (-N)), ← zpow_mul]
    congr 3
    push_cast
    ring
  obtain ⟨M, δ', hLe_2, hM⟩ := normPos_5 l hδ hG logMax_19
  refine ⟨M, eventually_nhdsWithin_iff.2
    (Metric.eventually_nhds_iff.2 ⟨δ', hLe_2, fun s hs hs0 => ?_⟩)⟩
  have hs0Impl : s ≠ 0 := hs0
  have hspb : s ∈ isPullbackSpec δ' := normIff_5.2 ⟨hs0Impl, by rwa [dist_zero_right] at hs⟩
  have h1 := hM s hspb
  have h2 : F s = (F s * s ^ (-N)) * s ^ N := by
    rw [mul_assoc, zpow_neg_mul_zpow_self N hs0Impl, mul_one]
  rw [h2, norm_mul, norm_zpow]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

lemma normPos_15 {F : ℂ → ℂ} {N : ℤ} (h : ArithmeticCountCondition F N) :
    ∃ K δ' : ℝ, 0 < δ' ∧ ∀ s ∈ isPullbackSpec δ', ‖F s‖ ^ 2 * ‖s‖ ^ ((-2 * N : ℤ) : ℝ) ≤ K := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨δ', hLe_2, traceInProof_6⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  refine ⟨c ^ 2, δ', hLe_2, fun s hs => ?_⟩
  rw [normIff_5] at hs
  have h1 : ‖F s‖ ≤ c * ‖s‖ ^ N := traceInProof_6 (by rw [dist_zero_right]; exact hs.2) hs.1
  have hs0 : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs.1
  have h2 : ‖F s‖ ^ 2 ≤ (c * ‖s‖ ^ N) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (c * ‖s‖ ^ N) ^ 2 * ‖s‖ ^ (-2 * N) = c ^ 2 := by
    rw [mul_pow, ← zpow_natCast (‖s‖ ^ N), ← zpow_mul, mul_assoc, ← zpow_add₀ hs0,
      show N * ((2 : ℕ) : ℤ) + -2 * N = 0 by push_cast; ring, zpow_zero, mul_one]
  rw [Real.rpow_intCast]
  calc ‖F s‖ ^ 2 * ‖s‖ ^ (-2 * N) ≤ (c * ‖s‖ ^ N) ^ 2 * ‖s‖ ^ (-2 * N) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = c ^ 2 := h3


lemma derivEqElim_2 (β : Option ℂ) (e : ℕ) (s : ℂ) :
    ‖deriv (elimInProof_11 β e) s‖ ^ 2 = (e : ℝ) ^ 2 * ‖s‖ ^ (2 * (elimInProof_54 β e : ℝ)) := by
  rw [derivEqElim, mul_pow, ← Real.rpow_intCast,
    ← Real.rpow_natCast (‖s‖ ^ ((elimInProof_54 β e : ℤ) : ℝ)) 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 2
  push_cast
  ring

lemma derivGt_2 (β : Option ℂ) {e : ℕ} (he : 0 < e) (δ : ℝ) :
    SubringMapsCondition δ (fun s => ‖deriv (elimInProof_11 β e) s‖ ^ 2) (2 * (elimInProof_54 β e : ℝ)) :=
  ⟨(e : ℝ) ^ 2, (e : ℝ) ^ 2, pow_pos (Nat.cast_pos.2 he) 2, by positivity, fun s _ => by
    dsimp only; rw [derivEqElim_2]; exact ⟨le_rfl, le_rfl⟩⟩

lemma expGt_29 {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a : ℝ} (h : LogCondition_2 σ φ a) :
    ∃ δ > 0, SubringMapsCondition δ (fun s => Real.exp (φ (σ s))) (2 * a) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨δ, hδ, traceInProof_6⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  refine ⟨δ, hδ, Real.exp (-c), Real.exp c, Real.exp_pos _, (Real.exp_pos _).le, fun s hs => ?_⟩
  rw [normIff_5] at hs
  have h1 := traceInProof_6 (by rw [dist_zero_right]; exact hs.2) hs.1
  have hx : Real.exp (a * Real.log (‖s‖ ^ 2)) = ‖s‖ ^ (2 * a) := by
    rw [Real.rpow_def_of_pos (norm_pos_iff.2 hs.1), Real.log_pow]
    congr 1
    push_cast
    ring
  rw [← hx, ← Real.exp_add, ← Real.exp_add]
  rw [abs_le] at h1
  constructor <;> apply Real.exp_le_exp.2 <;> linarith [h1.1, h1.2]

lemma logConditionGt_3 {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a : ℝ} (h : LogCondition_2 σ φ a) :
    LogCondition_2 σ (fun x => -φ x) (-a) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, hc.mono fun s hs => ?_⟩
  rw [← abs_neg]
  convert hs using 2
  ring

lemma elimGt_50 (β : Option ℂ) (e : ℕ) (m : ℕ) :
    SubringMapsCondition 1 (fun s => ((1 + ‖elimInProof_11 β e s‖ ^ 2) ^ m)⁻¹)
      (2 * (((β.elim ((m : ℤ) * (e : ℤ)) fun _ => 0 : ℤ)) : ℝ)) := by
  cases β with
  | none =>
    refine ⟨(2 ^ m)⁻¹, 1, by positivity, zero_le_one, fun s hs => ?_⟩
    rw [normIff_5] at hs
    have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs.1
    set Y := ‖elimInProof_11 none e s‖ ^ 2 with hY
    have hDifferentiableOnIdentity : Y = ((‖s‖ ^ e)⁻¹) ^ 2 := by
      rw [hY]; simp [elimInProof_11, norm_inv, norm_pow]
    have hHahnSeriesIdentity : 1 ≤ Y := by
      rw [hDifferentiableOnIdentity]
      have : ‖s‖ ^ e ≤ 1 := pow_le_one₀ (norm_nonneg _) hs.2.le
      have h2 : 1 ≤ (‖s‖ ^ e)⁻¹ := one_le_inv₀ (by positivity) |>.2 this
      nlinarith
    have hpowImpl : ‖s‖ ^ (2 * (((none : Option ℂ).elim ((m : ℤ) * (e : ℤ)) fun _ => 0 : ℤ) : ℝ)) =
        (Y ^ m)⁻¹ := by
      rw [hDifferentiableOnIdentity]
      simp only [Option.elim]
      rw [show (2 : ℝ) * (((m : ℤ) * (e : ℤ) : ℤ) : ℝ) = ((2 * m * e : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, inv_pow, ← pow_mul, inv_pow, inv_inv, ← pow_mul]
      ring_nf
    rw [hpowImpl]
    have hYLeP : 0 < Y := by linarith
    constructor
    · rw [← mul_inv, ← mul_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) m)
    · rw [one_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hYLeP.le (by linarith) m)
  | some b =>
    refine ⟨((1 + (‖b‖ + 1) ^ 2) ^ m)⁻¹, 1, by positivity, zero_le_one, fun s hs => ?_⟩
    rw [normIff_5] at hs
    simp only [Option.elim, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    have hb : ‖elimInProof_11 (some b) e s‖ ≤ ‖b‖ + 1 := by
      simp only [elimInProof_11, Option.elim]
      calc ‖b + s ^ e‖ ≤ ‖b‖ + ‖s ^ e‖ := norm_add_le _ _
        _ ≤ ‖b‖ + 1 := by
          rw [norm_pow]
          linarith [pow_le_one₀ (norm_nonneg s) hs.2.le (n := e)]
    constructor
    · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
        (by nlinarith [norm_nonneg (elimInProof_11 (some b) e s)]) m)
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [norm_nonneg (elimInProof_11 (some b) e s)]))


lemma continuousOnGtDeriv_3 (β : Option ℂ) (e : ℕ) (r : ℝ) :
    ContinuousOn (fun s => ‖deriv (elimInProof_11 β e) s‖ ^ 2) (arithmeticInProof_5 e r) := by
  refine ContinuousOn.congr (f := fun s => (e : ℝ) ^ 2 * ‖s‖ ^ (2 * (elimInProof_54 β e : ℝ))) ?_
    fun s _ => derivEqElim_2 β e s
  exact continuousOn_const.mul
    (continuous_norm.continuousOn.rpow_const fun s hs => Or.inl (norm_ne_zero_iff.2 hs.1))

lemma toNNRealIffElim_2 {X : Type} {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) (β : Option ℂ)
    {σ : ℂ → X} {φ : X → ℝ} (hContinuousOnGt_2 : ContinuousOn (fun s => φ (σ s)) (arithmeticInProof_5 e r)) {a : ℝ}
    (ha : LogCondition_2 σ φ a) :
    ∫⁻ s in arithmeticInProof_5 e (r / 2), ((Real.toNNReal (Real.exp (φ (σ s))) : ℝ≥0) : ℝ≥0∞) *
      ‖deriv (elimInProof_11 β e) s‖ₑ ^ 2 < ⊤ ↔ -1 < a + elimInProof_54 β e := by
  set W : ℂ → ℝ := fun s => Real.exp (φ (σ s)) * ‖deriv (elimInProof_11 β e) s‖ ^ 2 with hW
  have hint : ∀ s, ((Real.toNNReal (Real.exp (φ (σ s))) : ℝ≥0) : ℝ≥0∞) *
      ‖deriv (elimInProof_11 β e) s‖ₑ ^ 2 = ENNReal.ofReal (W s) := by
    intro s
    rw [hW, ENNReal.ofReal_mul (Real.exp_pos _).le, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    rfl
  rw [lintegral_congr hint]
  have hWcImpl : ContinuousOn W (arithmeticInProof_5 e r) :=
    (Real.continuous_exp.comp_continuousOn hContinuousOnGt_2).mul (continuousOnGtDeriv_3 β e r)
  obtain ⟨δ0, hValueNonneg, hc0⟩ := expGt_29 ha
  have hδ : 0 < min (min δ0 1) (r / 2) := lt_min (lt_min hValueNonneg one_pos) (by linarith)
  have hδ1 : min (min δ0 1) (r / 2) ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδr : min (min δ0 1) (r / 2) ≤ r / 2 := min_le_right _ _
  have hcWImpl : SubringMapsCondition (min (min δ0 1) (r / 2)) W (2 * a + 2 * (elimInProof_54 β e : ℝ)) :=
    (hc0.mono ((min_le_left _ _).trans (min_le_left _ _))).mul (derivGt_2 β he _)
  exact (eNNRealIff_3 he hδ hδ1 hδr hWcImpl).trans ((eNNRealIff_4 hδ hcWImpl).trans
    ⟨fun h => by linarith, fun h => by linarith⟩)

lemma toNNRealIffElim (l : ModelCondition) {X : Type} {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r)
    (β : Option ℂ) {σ : ℂ → X} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (arithmeticInProof_5 e r))
    {ψ : X → ℝ} (hContinuousOnGt_3 : ContinuousOn (fun s => ψ (σ s)) (arithmeticInProof_5 e r)) {φ : X → ℝ} (m : ℕ)
    (hψ : ∀ s ∈ arithmeticInProof_5 e r, ψ (σ s) = φ (σ s) + m * Real.log (1 + ‖elimInProof_11 β e s‖ ^ 2))
    {a : ℤ} (ha : LogCondition_2 σ φ a) :
    ∫⁻ s in arithmeticInProof_5 e (r / 2), ((Real.toNNReal (‖F s‖ ^ 2 * Real.exp (-ψ (σ s))) : ℝ≥0) : ℝ≥0∞) *
      ‖deriv (elimInProof_11 β e) s‖ₑ ^ 2 < ⊤ ↔
      ArithmeticCountCondition F (a - elimInProof_54 β e - β.elim ((m : ℤ) * (e : ℤ)) fun _ => 0) := by
  set N : ℤ := a - elimInProof_54 β e - β.elim ((m : ℤ) * (e : ℤ)) fun _ => 0 with hN
  set W : ℂ → ℝ := fun s => Real.exp (-ψ (σ s)) * ‖deriv (elimInProof_11 β e) s‖ ^ 2 with hW
  have hint : ∀ s, ((Real.toNNReal (‖F s‖ ^ 2 * Real.exp (-ψ (σ s))) : ℝ≥0) : ℝ≥0∞) *
      ‖deriv (elimInProof_11 β e) s‖ₑ ^ 2 = ENNReal.ofReal (‖F s‖ ^ 2 * W s) := by
    intro s
    rw [hW, ← mul_assoc, ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    rfl
  rw [lintegral_congr hint]
  have hWcImpl : ContinuousOn (fun s => ‖F s‖ ^ 2 * W s) (arithmeticInProof_5 e r) :=
    (hF.continuousOn.norm.pow 2).mul
      ((Real.continuous_exp.comp_continuousOn hContinuousOnGt_3.neg).mul (continuousOnGtDeriv_3 β e r))
  obtain ⟨δ0, hValueNonneg, hc0⟩ := expGt_29 (logConditionGt_3 ha)
  have hδ : 0 < min (min δ0 1) (r / 2) := lt_min (lt_min hValueNonneg one_pos) (by linarith)
  have hδ1 : min (min δ0 1) (r / 2) ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδr : min (min δ0 1) (r / 2) ≤ r / 2 := min_le_right _ _
  have hsub : ∀ {δ : ℝ}, δ ≤ 1 → δ ≤ r / 2 → isPullbackSpec δ ⊆ arithmeticInProof_5 e r := fun h1 h2 s hs => by
    have := subIdentity_138 he h1 h2 hs
    exact ⟨this.1, this.2.trans (by linarith)⟩
  have hcWImpl : SubringMapsCondition (min (min δ0 1) (r / 2)) W ((-2 * N : ℤ) : ℝ) := by
    have h3 := ((hc0.mono ((min_le_left _ _).trans (min_le_left _ _))).mul
      ((elimGt_50 β e m).mono hδ1)).mul (derivGt_2 β he (min (min δ0 1) (r / 2)))
    refine (h3.congr fun s hs => ?_).of_eqImpl ?_
    · show Real.exp (-φ (σ s)) * ((1 + ‖elimInProof_11 β e s‖ ^ 2) ^ m)⁻¹ *
          ‖deriv (elimInProof_11 β e) s‖ ^ 2 = Real.exp (-ψ (σ s)) * ‖deriv (elimInProof_11 β e) s‖ ^ 2
      rw [hψ s (hsub hδ1 hδr hs), neg_add, Real.exp_add, Real.exp_neg ((m : ℝ) * _),
        Real.exp_nat_mul, Real.exp_log (by positivity)]
    · rw [hN]
      push_cast
      ring
  constructor
  · intro h
    exact countInProof_13 l hδ N (hF.mono (hsub hδ1 hδr))
      ((eNNRealIff F hcWImpl).1 ((eNNRealIff_3 he hδ hδ1 hδr hWcImpl).1 h))
  · intro h
    obtain ⟨K, δ', hLe_2, hK⟩ := normPos_15 h
    have hm : 0 < min (min (min δ0 1) (r / 2)) δ' := lt_min hδ hLe_2
    have hm1 : min (min (min δ0 1) (r / 2)) δ' ≤ 1 := (min_le_left _ _).trans hδ1
    have hMLeR_2 : min (min (min δ0 1) (r / 2)) δ' ≤ r / 2 := (min_le_left _ _).trans hδr
    refine (eNNRealIff_3 he hm hm1 hMLeR_2 hWcImpl).2 ((eNNRealIff F (hcWImpl.mono (min_le_left _ _))).2
      (eNNRealLtTop_5 fun s hs => hK s ?_))
    rw [normIff_5] at hs ⊢
    exact ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩

end hcontFderivIdentity

theorem hcontFderivIdentity : ModelConditionCondition_51 := by
  intro l X _ C k β e σ r φ hC hE hφ
  obtain ⟨t2SpaceInProof_4, -, -, -, -, -, hENNRealGt⟩ := l.sliceInProof_2 X C k β e σ r hC hE
  obtain ⟨hpc, -, -, -, -, hcont, -, -⟩ := l.fderivIdentity_2 1 X C hC
  obtain ⟨hr, -, shrinkInProof, -⟩ := hE
  have cardInProof_127 : ∀ i, ContinuousOn (σ i) (arithmeticInProof_5 (e i) r) := fun i => (shrinkInProof i).2.2.1
  have hMem_42 : ∀ i, MapsTo (σ i) (arithmeticInProof_5 (e i) r) C.Ω := fun i s hs => ((shrinkInProof i).2.2.2 s hs).1
  have hα : ContinuousOn C.α C.Ω := by
    have hn : Continuous fun v : Space 1 => detIdentity v :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2
    refine ContinuousOn.log (continuousOn_const.add (hn.comp_continuousOn hpc)) fun x _ => ?_
    have : 0 ≤ detIdentity (C.p x) := Finset.sum_nonneg fun i _ => by positivity
    linarith
  refine ⟨fun a ha => ?_, fun a m ha => ?_⟩
  · have hg : ContinuousOn (fun x => Real.toNNReal (Real.exp (φ x))) C.Ω :=
      continuous_real_toNNReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ)
    refine (hENNRealGt _ hg).trans (forall_congr' fun i => ?_)
    exact hcontFderivIdentity.toNNRealIffElim_2 (shrinkInProof i).1 hr (β i) (hφ.comp (cardInProof_127 i) (hMem_42 i)) (ha i)
  · ext f
    simp only [SpaceMvPolynomialIsCoveringMapOnData.countableLeIntermediateField, SpaceMvPolynomialIsCoveringMapOnData.specialisesLeLogHeight, elimInProof_72, mem_ofPred_eq]
    refine and_congr_right fun hf => and_congr_right fun _ => ?_
    have hfc : ContinuousOn f C.Ω := hcont f hf
    have finsuppSingle_55 : ContinuousOn (φ + (m : ℝ) • C.α) C.Ω := hφ.add (continuousOn_const.smul hα)
    have hg : ContinuousOn (fun x => Real.toNNReal (‖f x‖ ^ 2 *
        Real.exp (-(φ + (m : ℝ) • C.α) x))) C.Ω :=
      continuous_real_toNNReal.comp_continuousOn
        ((hfc.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn finsuppSingle_55.neg))
    have hmeq : C.eNNRealLeMetric (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(φ + (m : ℝ) • C.α) x))) =
        C.eNNRealLeMetric (fun x => ((Real.toNNReal (‖f x‖ ^ 2 *
          Real.exp (-(φ + (m : ℝ) • C.α) x)) : ℝ≥0) : ℝ≥0∞)) := by
      congr 1
      funext x
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      rfl
    rw [hmeq]
    refine (hENNRealGt _ hg).trans (forall_congr' fun i => ?_)
    refine hcontFderivIdentity.toNNRealIffElim (σ := σ i) (ψ := φ + (m : ℝ) • C.α) (φ := φ) l
      (shrinkInProof i).1 hr (β i)
      (t2SpaceInProof_4 f i hf) (finsuppSingle_55.comp (cardInProof_127 i) (hMem_42 i)) m
      (fun s hs => ?_) (ha i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, SpaceMvPolynomialIsCoveringMapOnData.α, detIdentity, Fin.sum_univ_one,
      ((shrinkInProof i).2.2.2 s hs).2]

end Arithmetic.MilnorWood.CountImpl
