module

public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction RealValuedLattice
variable {L : Type*} [CompleteRankLattice L] {s s' : ℝ → L} {x y : L2Filtration L}

structure AntiAntitoneLowAntiData (s : ℝ → L) : Prop where
  anti : Antitone s
  low : ∃ a, s a = ⊤
  high : ∃ a, s a = ⊥

theorem LowStepFtopData.of_applyInProof {R : ℝ} (h : LowStepFtopData x R) : AntiAntitoneLowAntiData x.step :=
  ⟨x.anti, ⟨-R, h.low _ le_rfl⟩, ⟨R + 1, h.high _ (by linarith)⟩⟩

theorem stepInProof_2 (h : (range x.step).Finite) : AntiAntitoneLowAntiData x.step :=
  (existsHxStep h).choose_spec.of_applyInProof

theorem AntiAntitoneLowAntiData.filterLePow (h : AntiAntitoneLowAntiData s) : ∃ R, 0 ≤ R ∧ (∀ a ≤ -R, s a = ⊤) ∧ ∀ a ≥ R, s a = ⊥ := by
  obtain ⟨anti, ⟨a, ha⟩, b, hb⟩ := h
  refine ⟨|a| + |b|, by positivity, fun c hc => top_unique ?_, fun c hc => bot_unique ?_⟩
  · exact ha.ge.trans (anti (by linarith [neg_abs_le a, abs_nonneg b]))
  · exact (anti (by linarith [le_abs_self b, abs_nonneg a])).trans hb.le

theorem AntiAntitoneLowAntiData.intermediateFieldGt (h : AntiAntitoneLowAntiData s) (c : ℝ) : AntiAntitoneLowAntiData fun a => s (a - c) := by
  obtain ⟨anti, ⟨a, ha⟩, b, hb⟩ := h
  exact ⟨fun u v huv => anti (by linarith), ⟨a + c, by simpa using ha⟩, b + c, by simpa using hb⟩

private theorem AntiAntitoneLowAntiData.map₂ {f : L → L → L} (hf : ∀ {a b c d : L}, a ≤ b → c ≤ d → f a c ≤ f b d)
    (ht : f ⊤ ⊤ = ⊤) (hb : f ⊥ ⊥ = ⊥) (h : AntiAntitoneLowAntiData s) (h' : AntiAntitoneLowAntiData s') :
    AntiAntitoneLowAntiData fun a => f (s a) (s' a) := by
  obtain ⟨R, -, hl, hh⟩ := h.filterLePow
  obtain ⟨R', -, hl', hh'⟩ := h'.filterLePow
  refine ⟨fun a b hab => hf (h.anti hab) (h'.anti hab), ⟨-max R R', ?_⟩, max R R', ?_⟩
  · rw [hl _ (by simp), hl' _ (by simp), ht]
  · rw [hh _ (by simp), hh' _ (by simp), hb]

theorem AntiAntitoneLowAntiData.degreeOfLeN (h : AntiAntitoneLowAntiData s) (h' : AntiAntitoneLowAntiData s') : AntiAntitoneLowAntiData fun a => s a ⊓ s' a :=
  h.map₂ inf_le_inf (by simp) (by simp) h'

theorem AntiAntitoneLowAntiData.submoduleEqTop (h : AntiAntitoneLowAntiData s) (h' : AntiAntitoneLowAntiData s') : AntiAntitoneLowAntiData fun a => s a ⊔ s' a :=
  h.map₂ sup_le_sup (by simp) (by simp) h'

def subMembership (s : ℝ → L) (a : ℝ) : ℝ := val (s a) - if a < 0 then totalRank L else 0

private theorem subMembershipEqZero_5 {R : ℝ} (hR : 0 ≤ R) (hl : ∀ a ≤ -R, s a = ⊤) (hh : ∀ a ≥ R, s a = ⊥)
    {a : ℝ} (ha : a ∉ Icc (-R) R) : subMembership s a = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ha
  rcases ha with ha | ha
  · simp [subMembership, hl a ha.le, show a < 0 by linarith, totalRank]
  · simp [subMembership, hh a ha.le, CompleteRankLattice.val_bot, show ¬a < 0 by linarith]

private theorem antitoneGt_6 (h : Antitone s) : Antitone fun a => val (s a) :=
  fun _ _ hab => strictMonotoneLe (h hab)

theorem AntiAntitoneLowAntiData.integrableSubMembership (h : AntiAntitoneLowAntiData s) : Integrable (subMembership s) := by
  obtain ⟨R, hR, hl, hh⟩ := h.filterLePow
  have hm : Measurable (subMembership s) :=
    (antitoneGt_6 h.anti).measurable.sub
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Icc (-R) R) ?_ fun a ha => ?_
  · refine Measure.integrableOn_of_bounded (M := 2 * totalRank L) measure_Icc_lt_top.ne
      hm.aestronglyMeasurable (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_le, subMembership]
    split_ifs <;> constructor <;> linarith [CompleteRankLattice.padicValRatNonneg (s a), CompleteRankLattice.leTopOrdNonnegLe (s a)]
  · exact subMembershipEqZero_5 hR hl hh ha

theorem relEqSubMembership_4 (s s' : ℝ → L) (a : ℝ) :
    rel (s a) (s' a) = subMembership s a - subMembership (fun a => s a ⊓ s' a) a := by
  simp [subMembership, rel]

theorem relEqSubMembership_3 (s s' : ℝ → L) (a : ℝ) :
    rel (s a) (s' a) = subMembership (fun a => s a ⊔ s' a) a - subMembership s' a := by
  simp [relEqSub_2, subMembership]

theorem AntiAntitoneLowAntiData.integrableGtRel (h : AntiAntitoneLowAntiData s) (h' : AntiAntitoneLowAntiData s') :
    Integrable fun a => rel (s a) (s' a) :=
  (h.integrableSubMembership.sub (h.degreeOfLeN h').integrableSubMembership).congr
    (ae_of_all _ fun a => (relEqSubMembership_4 s s' a).symm)

theorem AntiAntitoneLowAntiData.relEqSubMembership (h : AntiAntitoneLowAntiData s) (h' : AntiAntitoneLowAntiData s') :
    ∫ a, rel (s a) (s' a) = (∫ a, subMembership s a) - ∫ a, subMembership (fun a => s a ⊓ s' a) a := by
  simp_rw [relEqSubMembership_4 s s']
  exact integral_sub h.integrableSubMembership (h.degreeOfLeN h').integrableSubMembership

theorem AntiAntitoneLowAntiData.relEqSubMembership_2 (h : AntiAntitoneLowAntiData s) (h' : AntiAntitoneLowAntiData s') :
    ∫ a, rel (s a) (s' a) = (∫ a, subMembership (fun a => s a ⊔ s' a) a) - ∫ a, subMembership s' a := by
  simp_rw [relEqSubMembership_3 s s']
  exact integral_sub (h.submoduleEqTop h').integrableSubMembership h'.integrableSubMembership

theorem antiInProof : LowStepFtopData (0 : L2Filtration L) 0 :=
  ⟨fun a ha => by simp [stepEqBot, show a ≤ 0 by linarith],
    fun a ha => by simp [stepEqBot, not_le.2 ha]⟩

theorem AntiAntitoneLowAntiData.addEqRange (h : AntiAntitoneLowAntiData x.step) : x.firstMoment = ∫ a, subMembership x.step a := by
  obtain ⟨R, hR, hl, hh⟩ := h.filterLePow
  have e := matrixIdentity_60 hR (hl _ le_rfl) (fun a ha => hh a ha.le) (ofLatticeElement ⊤)
  simp only [matrixIdentity_29, inf_top_eq, matrixIdentityEq] at e
  rw [matrixIdentity, topEqConst, matrixEqMul, one_mul] at e
  have hc : IntervalIntegrable (fun a : ℝ => if a < 0 then totalRank L else 0) volume (-R) R :=
    (show Antitone fun a : ℝ => if a < 0 then totalRank L else 0 from fun a b hab => by
      dsimp only
      split_ifs <;> linarith [CompleteRankLattice.ordNonneg (L := L)]).intervalIntegrable
  have hi : ∫ a in (-R)..R, (if a < 0 then totalRank L else 0) = R * totalRank L := by
    rw [intervalIntegral.integral_of_le (by linarith),
      show (fun a : ℝ => if a < 0 then totalRank L else 0) = (Iio 0).indicator fun _ => totalRank L from rfl,
      integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, setIntegral_const,
      show Iio 0 ∩ Ioc (-R) R = Ioo (-R) 0 by ext; simp; grind]
    simp [hR]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => subMembershipEqZero_5 hR hl hh ha,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), e]
  unfold subMembership
  rw [intervalIntegral.integral_sub (antitoneGt_6 x.anti).intervalIntegrable hc, hi, totalRank]
  ring

theorem subMembershipEqZero_4 : ∫ a, subMembership (0 : L2Filtration L).step a = 0 := by
  rw [← antiInProof.of_applyInProof.addEqRange, valueEqZero_6]

theorem AntiAntitoneLowAntiData.integrableOnIoi (hx : AntiAntitoneLowAntiData x.step) (hy : AntiAntitoneLowAntiData y.step) :
    IntegrableOn (integratedRelativeRank x y) (Ioi 0) := by
  obtain ⟨R, -, -, hh⟩ := hx.filterLePow
  obtain ⟨R', -, hl', -⟩ := hy.filterLePow
  have hint : ∀ r, Integrable fun a => rel (x.step a) (y.step (a - r)) :=
    fun r => hx.integrableGtRel (hy.intermediateFieldGt r)
  have anti : Antitone (integratedRelativeRank x y) := fun r r' hr => by
    unfold integratedRelativeRank
    exact integral_mono (hint r') (hint r) fun a => relBound _ (hy.anti (by linarith))
  have zero : ∀ r ∈ Ioi (R + R'), integratedRelativeRank x y r = 0 := fun r hr =>
    integral_eq_zero_of_ae (ae_of_all _ fun a => by
      by_cases ha : R ≤ a
      · simp [hh a ha, rel]
      · simp [hl' (a - r) (by linarith [mem_Ioi.1 hr]), rel])
  refine (((anti.antitoneOn (Icc 0 (R + R'))).integrableOn_isCompact isCompact_Icc).union
    (integrableOn_zero.congr_fun (fun r hr => (zero r hr).symm) measurableSet_Ioi)).mono_set
    fun r (hr : 0 < r) => (le_or_gt r (R + R')).imp (⟨hr.le, ·⟩) id

theorem stepIdentity_51 (hx : (range x.step).Finite) :
    ∀ᵐ a, ∀ᶠ b in 𝓝 a, x.step b = x.step a := by
  obtain ⟨n, β, -, -, hβ⟩ := strictMonoEqStep hx
  filter_upwards [(finite_range β).countable.ae_notMem volume] with a ha
  have : ∀ᶠ b in 𝓝 a, ∀ i, (b ≤ β i ↔ a ≤ β i) := by
    refine eventually_all.2 fun i => ?_
    rcases lt_or_gt_of_ne (fun e => ha ⟨i, e.symm⟩ : a ≠ β i) with h | h
    · filter_upwards [Iio_mem_nhds h] with b hb
      exact iff_of_true hb.le h.le
    · filter_upwards [Ioi_mem_nhds h] with b hb
      exact iff_of_false (not_le.2 hb) (not_le.2 h)
  filter_upwards [this] with b hb
  rw [hβ b, hβ a]
  exact iSup_congr fun i => iSup_congr_Prop (hb i) fun _ => rfl

theorem denseRangeInProof : Dense {y : L2Filtration L | (range y.step).Finite} :=
  dense_finiteRange

theorem rangeNatAbs (hx : (range x.step).Finite) (c : ℝ) : (range (x.shift c).step).Finite :=
  hx.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - c, (natAbsEqStep x c a).symm⟩)

theorem rangeStep_2 : (range (0 : L2Filtration L).step).Finite :=
  (toFinite ({⊤, ⊥} : Set L)).subset (by rintro _ ⟨a, rfl⟩; rw [stepEqBot]; split_ifs <;> simp)

theorem rangeStep_3 (hx : (range x.step).Finite) (t : ℝ≥0) : (range (t • x).step).Finite := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RadialMetricAction.zero_smul' x]
    exact rangeStep_2
  · exact hx.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a / t, (stepBoundInProof ht x a).symm⟩)

theorem isometryGtNatAbs (c : ℝ) : Isometry fun x : L2Filtration L => x.shift c :=
  Isometry.of_dist_eq fun x y => distIdentity_17 x y c

theorem continuousInProof_7 : Continuous (firstMoment : L2Filtration L → ℝ) :=
  (continuousGtMatrix.comp ((continuous_const (y := (const 1 : L2Filtration L))).prodMk continuous_id)).congr
    fun x => by simp [matrixEqMul]

theorem valueEqZero_42 : (0 : L2Filtration L).shiftByNegFirstMoment = 0 := by
  rw [L2Filtration.shiftByNegFirstMoment, valueEqZero_6, neg_zero, natAbsEqX]

theorem eqOrNeFieldSimpEq (t : ℝ≥0) (x : L2Filtration L) : (t • x).shiftByNegFirstMoment = t • x.shiftByNegFirstMoment := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RadialMetricAction.zero_smul', RadialMetricAction.zero_smul', valueEqZero_42]
  · ext a
    simp only [L2Filtration.shiftByNegFirstMoment, natAbsEqStep, mulIdentity_2, stepBoundInProof ht]
    congr 1
    field_simp

end L2Filtration
end ArithmeticProofFramework
