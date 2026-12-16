module

public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction L2Filtration

namespace StepCondition
variable {L : Type*} [CompleteRankLattice L] {x y : L2Filtration L} {R R' : ℝ}

theorem stepEqTop_2 (h : StepCondition x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ := by
  simpa [h.1] using x.anti ha

theorem negLeNegTransLt (h : StepCondition x R) (hR : R ≤ R') : StepCondition x R' :=
  ⟨h.stepEqTop_2 (by linarith), fun a ha => h.2 a (by linarith)⟩

theorem valueNonneg_3 (h : StepCondition x R) (hm : totalRank L = 1) : 0 ≤ R := by
  by_contra! hR
  have : totalRank L = 0 := by rw [totalRank, ← h.1, h.2 (-R) (by linarith), CompleteRankLattice.val_bot]
  linarith

theorem inlConditionLeDist (A : ℝ≥0) (x : L2Filtration L) : StepCondition (x.truncate A) A := by
  refine ⟨by simp [stepIdentity], fun a ha => ?_⟩
  simp [stepIdentity, not_le.2 ha, show ¬a ≤ -A by linarith [A.coe_nonneg]]

theorem eqTopIffLeIInf (hx : StepCondition x R) (hy : StepCondition y R) : StepCondition (x ⊞₂ y) (2 * R) := by
  simp only [StepCondition, distEvalIffEq, stepEqIio_2]
  refine ⟨eq_top_iff.2 (le_iInf₂ fun c hc => ?_), fun c hc => eq_bot_iff.2 ?_⟩
  · have e := hy.stepEqTop_2 (a := c + R) (by linarith [mem_Iio.1 hc])
    exact le_iSup_of_le (-R) (by simp [hx.1, e])
  · obtain ⟨c', h1, h2⟩ := exists_between hc
    refine (iInf₂_le c' h2).trans (iSup_le fun a => ?_)
    rcases le_or_gt a R with ha | ha
    · rw [hy.2 (c' - a) (by linarith), inf_bot_eq]
    · rw [hx.2 a ha, bot_inf_eq]

private theorem aLeAdd_3 {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ 0 + δ * ⌈(a - 0) / δ⌉ := by
  simpa using (div_le_iff₀' hδ).1 (Int.le_ceil (a / δ))

private theorem mulLtAdd {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : 0 + δ * ⌈(a - 0) / δ⌉ < a + δ := by
  have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
  rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at this
  simpa using this

theorem _root_.ArithmeticProofFramework.ResidueGeometry.stepBoundInProof_7 {δ : ℝ} (hδ : 0 < δ) (x : L2Filtration L) (a : ℝ) :
    (x.discretize δ 0 hδ).step a ≤ x.step a :=
  x.anti (aLeAdd_3 hδ a)

theorem inlBound (h : StepCondition x R) {δ : ℝ} (hδ : 0 < δ) : StepCondition (x.discretize δ 0 hδ) (R + δ) := by
  simp only [StepCondition, inlBoundEqStep]
  exact ⟨h.stepEqTop_2 (by linarith [mulLtAdd hδ (-(R + δ))]),
    fun a ha => h.2 _ (by linarith [aLeAdd_3 hδ a])⟩

theorem rangeInlBound_2 (h : StepCondition x R) {δ : ℝ} (hδ : 0 < δ) :
    (range (x.discretize δ 0 hδ).step).Finite := by
  refine (((finite_Icc ⌊-R / δ⌋ ⌈R / δ⌉).image fun k : ℤ => x.step (0 + δ * k)).insert ⊤).insert ⊥
    |>.subset ?_
  rintro _ ⟨a, rfl⟩
  rw [inlBoundEqStep]
  by_cases h1 : 0 + δ * ⌈(a - 0) / δ⌉ ≤ -R
  · exact .inr (.inl (h.stepEqTop_2 h1))
  by_cases h2 : R < 0 + δ * ⌈(a - 0) / δ⌉
  · exact .inl (h.2 _ h2)
  refine .inr (.inr ⟨_, ⟨Int.floor_le_iff.2 ?_, Int.le_ceil_iff.2 ?_⟩, rfl⟩)
  · have := (div_lt_iff₀ hδ).2 (by linarith : -R < ⌈(a - 0) / δ⌉ * δ)
    linarith
  · have := (le_div_iff₀ hδ).2 (by linarith : ⌈(a - 0) / δ⌉ * δ ≤ R)
    linarith

theorem matrixEqRange_2 (h : StepCondition x R) (hR : 0 ≤ R) (S : L) :
    conePairing x (ofLatticeElement S) = (∫ a in -R..R, val (x.step a ⊓ S)) - R * val S := by
  rw [matrixIdentity_60 hR h.1 h.2, matrixIdentityEq]
  simp only [matrixIdentity_29]
  ring

end StepCondition

variable {L : Type*} [CompleteRankLattice L]

theorem intervalIntegrableGtStep (x : L2Filtration L) (S : L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c ⊓ S)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => RealValuedLattice.strictMonotoneLe_2 (inf_le_inf_right S (x.anti h))

theorem intervalIntegrableGtStep_2 (x : L2Filtration L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => RealValuedLattice.strictMonotoneLe_2 (x.anti h)

theorem stepBoundInProof_32 {x x' y y' : L2Filtration L} (hx : ∀ a, x.step a ≤ x'.step a)
    (hy : ∀ a, y.step a ≤ y'.step a) (c : ℝ) : (x ⊞₂ y).step c ≤ (x' ⊞₂ y').step c := by
  simp only [distEvalIffEq, stepEqIio_2]
  exact iInf₂_mono fun _ _ => iSup_mono fun a => inf_le_inf (hx a) (hy _)

theorem stepLeDist_2 {x y : L2Filtration L} {R : ℝ} (hm : totalRank L = 1) (hR : 0 ≤ R)
    (hx : StepCondition x R) (hy : StepCondition y R) :
    ∫ a in -R..R, (val (y.step a) - val (x.step a)) ≤ dist y x := by
  have hn : radius (ofLatticeElement (⊤ : L)) ≤ 1 := by
    nlinarith [(dist_nonneg : 0 ≤ radius (ofLatticeElement (⊤ : L))), (powIdentity_5 (⊤ : L)).trans hm]
  have key := matrixLeDist (ofLatticeElement (⊤ : L)) y x
  rw [matrixIdentity, matrixIdentity _ x, hy.matrixEqRange_2 hR, hx.matrixEqRange_2 hR] at key
  simp only [inf_top_eq] at key
  rw [intervalIntegral.integral_sub (intervalIntegrableGtStep_2 y _ _)
    (intervalIntegrableGtStep_2 x _ _)]
  nlinarith [mul_le_mul_of_nonneg_right hn (dist_nonneg (x := y) (y := x))]

theorem tendstoGeAtTop (x : L2Filtration L) : Tendsto (fun n : ℕ => x.truncate n) atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have h2 : Tendsto (fun n : ℕ => dist x (x.truncate n) ^ 2) atTop (𝓝 0) := by
    simp only [distEqMax, NNReal.coe_natCast]
    have hb (n : ℕ) (a : ℝ) : ‖max (|a| - n) 0 ^ 2‖ ≤ a ^ 2 := by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by simp) (abs_nonneg a)) 2
    have hl (a : ℝ) : Tendsto (fun n : ℕ => max (|a| - n) 0 ^ 2) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop ⌈|a|⌉₊).mono fun n hn => ?_)
      simp [max_eq_right (sub_nonpos.2 (Nat.ceil_le.1 hn))]
    simpa using tendsto_integral_of_dominated_convergence (fun a => a ^ 2)
      (fun n => (by fun_prop : Continuous fun a : ℝ => max (|a| - n) 0 ^ 2).aestronglyMeasurable)
      (memLpInProof x).integrable_sq (fun n => ae_of_all _ (hb n)) (ae_of_all _ hl)
  simpa [dist_comm x, Real.sqrt_sq_eq_abs] using h2.sqrt

theorem continuousMatrix_3 {X : Type*} [MetricSpace X] [RadialMetricAction X] (x : X) : Continuous (conePairing x) := by
  unfold RadialMetricAction.conePairing RadialMetricAction.radius
  fun_prop

private theorem matrixEqIci_2 (x : L2Filtration L) (a : ℝ) :
    conePairing (ofLatticeElement (x.step a)) x = ∫ s, (Ici a).indicator (fun s => s) s ∂x.rankMeasure := by
  rw [matrixEqMeasure_2, measureIdentity_12, integral_map (by fun_prop) (Measurable.ite
    (measurableSet_le measurable_const measurable_fst) measurable_snd
    measurable_const).aestronglyMeasurable]
  simp [indicator]

theorem stepLeMatrix (x : L2Filtration L) (a : ℝ) :
    a * val (x.step a) ≤ conePairing (ofLatticeElement (x.step a)) x := by
  rw [matrixEqIci_2, ← rankMeasure_Ici_eq_val_step, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const a measurableSet_Ici]
  exact integral_mono ((integrable_const a).indicator measurableSet_Ici)
    (((memLpInProof x).integrable one_le_two).indicator measurableSet_Ici)
    fun s => indicator_le_indicator' fun hs => hs

theorem matrixLeStep (x : L2Filtration L) (a : ℝ) :
    conePairing (ofLatticeElement ⊤) x - conePairing (ofLatticeElement (x.step a)) x ≤ a * (totalRank L - val (x.step a)) := by
  have hi := (memLpInProof x).integrable one_le_two
  rw [topEqConst, matrixEqMul, one_mul, firstMoment, matrixEqIci_2,
    ← integral_sub hi (hi.indicator measurableSet_Ici), ← realEqStep_2, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const a measurableSet_Iio]
  refine integral_mono (hi.sub (hi.indicator measurableSet_Ici))
    ((integrable_const a).indicator measurableSet_Iio) fun s => ?_
  by_cases h : a ≤ s
  · simp [indicator, h, not_lt.2 h]
  · simp [indicator, h, (not_le.1 h).le, not_le.1 h]

end ArithmeticProofFramework.ResidueGeometry
