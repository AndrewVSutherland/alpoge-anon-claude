module

public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.ProjectiveVarieties
import P.GaussianGeometryMethod.RandomIntegerVariables.Box

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

namespace ArithmeticProofFramework.Ultralimits

theorem measurableInProof {α : Type} [MeasurableSpace α] {f : MixedSampleSpace → α} (h : Loc f) : Measurable f := by
  obtain ⟨I, hI⟩ := h
  simpa only [Function.comp_def, ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSizeIdentity hI] using
    (measurable_of_countable fun x => f (extendByZero I x)).comp
        (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.measurableSubmoduleSize I)
private theorem locGt_9 (n : MixedAlphabetIndex) : Loc fun ω : MixedSampleSpace => ω n :=
  ⟨{n}, fun _ _ h => h n (by simp)⟩
theorem measurableSubmodule (g : subgroupEquiv) : Measurable (g.1 : MixedSampleSpace → MixedSampleSpace) :=
  measurable_pi_iff.2 fun m => measurableInProof ((locGt_9 m).locInProof g⁻¹)
theorem measureEqInfinitePiEq (g : subgroupEquiv) : productUniformMeasure.map g.1 = productUniformMeasure := by
  refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (fun C hC => ?_) (by simp [Measure.map_apply (measurableSubmodule g)])
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hC
  have := ArithmeticProofFramework.ResidueGeometry.locIdentity_2 g⁻¹ (A := fun ω : MixedSampleSpace => ω ∈ cylinder s S)
    ⟨s, fun x y h => by simp only [mem_cylinder]; congr 1; exact funext fun i => h i i.2⟩
  rw [Measure.map_apply (measurableSubmodule g) (hS.cylinder s)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this
instance (z : ℝ) : IsProbabilityMeasure (measureInProof_4 z) := ArithmeticAbelianHeightsCondition_6.isProbabilityMeasureMeasure_3 z

section IsCMConditionUniformBoundsCondition
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β]
theorem valueNonneg_27 (p q : Measure α) : 0 ≤ fderivEqAdd p q :=
  Real.iSup_nonneg fun _ => abs_nonneg _
theorem absSubCommMeasureEq (p q : Measure α) : fderivEqAdd p q = fderivEqAdd q p :=
  congrArg iSup (funext fun _ => abs_sub_comm _ _)
@[simp] theorem valueEqZero_39 (p : Measure α) : fderivEqAdd p p = 0 := by
  simp [fderivEqAdd]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure
    r]
theorem realBound (A : Set α) : |p.real A - q.real A| ≤ fderivEqAdd p q :=
  le_ciSup (f := fun B => |p.real B - q.real B|) ⟨1, by
    rintro _ ⟨B, rfl⟩
    exact abs_sub_le_iff.2 ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
      (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩⟩ A
theorem addBound_17 : fderivEqAdd p r ≤ fderivEqAdd p q + fderivEqAdd q r :=
  ciSup_le fun A => (abs_sub_le _ _ _).trans (add_le_add (realBound p q A)
      (realBound q r A))
theorem ciSupLeMapMeasureRealApplyLe (f : α → β) : fderivEqAdd (p.map f) (q.map f) ≤ fderivEqAdd p q :=
  ciSup_le fun B => by
    rw [map_measureReal_apply .of_discrete .of_discrete,
        map_measureReal_apply .of_discrete .of_discrete]
    exact realBound p q _
private theorem eNNRealBound_10 (A : Set α) : p A ≤ q A + ENNReal.ofReal (fderivEqAdd p q) := by
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := q), ← ENNReal.ofReal_add measureReal_nonneg
      (valueNonneg_27 p q)]
  exact ENNReal.ofReal_le_ofReal (by linarith [(le_abs_self _).trans (realBound p q A)])
private theorem prodBound_21 (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q']
    {A : Set (α × β)} (hA : MeasurableSet A) : (p.prod p').real A ≤ (q.prod q').real A +
        (fderivEqAdd p q + fderivEqAdd p' q') := by
  have n := valueNonneg_27 p q
  have n' := valueNonneg_27 p' q'
  have s1 : p.prod p' A ≤ q.prod p' A + ENNReal.ofReal (fderivEqAdd p q) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    refine (lintegral_mono fun y => eNNRealBound_10 p q _).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have s2 : q.prod p' A ≤ q.prod q' A + ENNReal.ofReal (fderivEqAdd p' q') := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    refine (lintegral_mono fun x => eNNRealBound_10 p' q' _).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ofReal_measureReal,
    add_comm (ENNReal.ofReal (fderivEqAdd p q)), ← add_assoc]
  exact s1.trans (by gcongr)
theorem prodLeAdd [Countable β] (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure
    q'] :
    fderivEqAdd (p.prod p') (q.prod q') ≤ fderivEqAdd p q + fderivEqAdd p' q' := by
  refine ciSup_le fun A => ?_
  have hA : MeasurableSet A := by
    rw [show A = ⋃ b : β, {a | (a, b) ∈ A} ×ˢ {b} by ext ⟨a, b⟩; simp]
    exact .iUnion fun b => MeasurableSet.of_discrete.prod .of_discrete
  have h1 := prodBound_21 p q p' q' hA
  have h2 := prodBound_21 q p q' p' hA
  rw [absSubCommMeasureEq q, absSubCommMeasureEq q'] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem measureLeSum [Countable α] {σ : Type} [Fintype σ] (μ ν : σ → Measure α) [∀ a,
    IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)] : fderivEqAdd (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, fderivEqAdd (μ a) (ν a) := by
  classical
  revert μ ν
  refine Fintype.induction_empty_option (P := fun σ _ => ∀ (μ ν : σ → Measure α)
    [∀ a, IsProbabilityMeasure (μ a)] [∀ a, IsProbabilityMeasure (ν a)],
    fderivEqAdd (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, fderivEqAdd (μ a) (ν a)) ?_ ?_ ?_ σ
  · intro σ' τ' _ e ih μ ν _ _
    letI := Fintype.ofEquiv τ' e.symm
    rw [← (measurePreserving_piCongrLeft (μ := μ) e).map_eq,
      ← (measurePreserving_piCongrLeft (μ := ν) e).map_eq,
      ← e.sum_comp fun a => fderivEqAdd (μ a) (ν a)]
    exact (ciSupLeMapMeasureRealApplyLe _ _ _).trans (ih (fun a => μ (e a)) fun a => ν (e a))
  · intro μ ν _ _
    simp [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  · intro σ' _ ih μ ν _ _
    have e : ∀ κ : Option σ' → Measure α, κ = fun o => o.elim (κ none) fun a => κ (some a) :=
      fun κ => funext fun o => by cases o <;> rfl
    conv_lhs => rw [e μ, e ν, ← ArithmeticAbelianHeightsCondition_6.prodEqMeasure, ← ArithmeticAbelianHeightsCondition_6.prodEqMeasure]
    rw [Fintype.sum_option]
    exact (ciSupLeMapMeasureRealApplyLe _ _ _).trans ((prodLeAdd _ _ _ _).trans (add_le_add_right (ih _ _) _))
theorem realBound_3 {f g : MixedSampleSpace → α} (hf : Loc f) (hg : Loc g) :
    fderivEqAdd (productUniformMeasure.map f) (productUniformMeasure.map g) ≤ productUniformMeasure.real {ω | f ω ≠ g ω} := by
  refine ciSup_le fun A => abs_sub_le_iff.2 ⟨?_, ?_⟩ <;>
    rw [map_measureReal_apply (measurableInProof hf) .of_discrete,
      map_measureReal_apply (measurableInProof hg) .of_discrete, sub_le_iff_le_add'] <;>
    exact (measureReal_mono fun ω h => by by_cases e : f ω = g ω <;> simp_all).trans
      (measureReal_union_le _ _)
end IsCMConditionUniformBoundsCondition

theorem measurableGt_2 {σ : Type} {Z : σ → MixedSampleSpace → ℤ} (h : ∀ α, Loc
    (Z α)) : Measurable fun ω α => Z α ω :=
  measurable_pi_iff.2 fun α => measurableInProof (h α)
theorem realBound_5 {σ : Type} [Fintype σ] (Z Z' : σ → MixedSampleSpace → ℤ) :
    productUniformMeasure.real {ω | (fun α => Z α ω) ≠ fun α => Z' α ω} ≤ ∑ α, productUniformMeasure.real {ω | Z α ω ≠ Z' α ω} :=
  (measureReal_mono fun ω hω => by simpa [funext_iff] using hω).trans
      (measureReal_iUnion_fintype_le _)
theorem indepFunInProof {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] [Countable α] [Countable β] {f : MixedSampleSpace → α} {g : MixedSampleSpace → β}
        (h : Indep f g) :
    ProbabilityTheory.IndepFun f g productUniformMeasure := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.mulIdentity_56 h (· ∈ s) (· ∈ t)
  rwa [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
open Classical in
private theorem measureIdentity_46 {τ : Type} [Fintype τ] {w : τ → ℝ} {E : MixedSampleSpace → ∀ β, ArithmeticAbelianHeightsCondition_6.box
    (w β)} (hE : IsUniformLocal E) :
    productUniformMeasure.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => measureInProof_4 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) :=
    measurable_pi_iff.2 fun β => measurableInProof (hE.1.comp fun e => (e β : ℤ))
  refine Measure.ext_iff_singleton.2 fun x => ?_
  rw [Measure.map_apply hm (measurableSet_singleton x), ← Set.univ_pi_singleton, Measure.pi_pi]
  by_cases hx : ∀ β, x β ∈ ArithmeticAbelianHeightsCondition_6.box (w β)
  · have e := hE.2 fun β => ⟨x β, hx β⟩
    have : (fun ω β => (E ω β : ℤ)) ⁻¹' Set.univ.pi (fun β => {x β}) = {ω | E ω = fun β => ⟨x β,
        hx β⟩} := by
      ext ω; simp [funext_iff, Subtype.ext_iff]
    rw [this, ← ofReal_measureReal]
    simp only [ArithmeticProofFramework.ResidueGeometry.eventProbability] at e
    rw [e]
    simp [ArithmeticAbelianHeightsCondition_6.measureEqBox, hx, Fintype.card_pi]
    rw [← Finset.prod_inv_distrib, ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨0,
        ArithmeticAbelianHeightsCondition_6.zeroMemBox _⟩)),
      ENNReal.ofReal_natCast]
  · push_neg at hx
    obtain ⟨β, hβ⟩ := hx
    rw [Finset.prod_eq_zero (Finset.mem_univ β) (by rw [ArithmeticAbelianHeightsCondition_6.measureEqBox, if_neg hβ])]
    exact measure_mono_null (fun ω h => hβ (Set.mem_singleton_iff.1 (h β trivial) ▸
        (E ω β).2)) measure_empty
private theorem locEqMeasure {σ τ : Type} [Fintype σ] [Fintype τ] {Z : MixedSampleSpace → σ → ℤ} (h : Loc Z)
    (w : τ → ℝ) :
    ∃ W : τ → MixedSampleSpace → ℤ, (∀ β, Loc (W β)) ∧ (productUniformMeasure.map (fun ω β => W β ω) = Measure.pi fun β => measureInProof_4
        (w β)) ∧
      ProbabilityTheory.IndepFun (fun ω β => W β ω) Z productUniformMeasure := by
  classical
  haveI : Nonempty (∀ β, ArithmeticAbelianHeightsCondition_6.box (w β)) := ⟨fun β => ⟨0, ArithmeticAbelianHeightsCondition_6.zeroMemBox _⟩⟩
  obtain ⟨E, hE, hi⟩ := ArithmeticProofFramework.ResidueGeometry.isRatLeSqrt (∀ β, ArithmeticAbelianHeightsCondition_6.box (w β)) h
  exact ⟨fun β ω => E ω β, fun β => hE.1.comp fun e => (e β : ℤ), measureIdentity_46 hE,
    indepFunInProof (hi.mono (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.dependsOnGt E fun e β => (e β : ℤ))
      (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule Z))⟩
theorem realBound_2 {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {f f' : MixedSampleSpace → α}
    (h : Loc f)
    (h' : Loc f') : ∃ g : subgroupEquiv, productUniformMeasure.real {ω | moveVar g f ω ≠ f' ω} ≤ fderivEqAdd (productUniformMeasure.map f) (productUniformMeasure.map f') := by
  obtain ⟨I, hI, hI'⟩ := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.existsDependsOn h h'
  obtain ⟨g, -, hg⟩ := ArithmeticProofFramework.ResidueGeometry.renamingBound hI hI' fun A => by
    have := realBound (productUniformMeasure.map f) (productUniformMeasure.map f') A
    rw [map_measureReal_apply (measurableInProof h) .of_discrete,
      map_measureReal_apply (measurableInProof h') .of_discrete] at this
    exact (le_abs_self _).trans this
  exact ⟨g, hg⟩
namespace UltrafilterFilterAtTopUniformOnData
variable {R : UltrafilterFilterAtTopUniformOnData} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem tendstoFilter : Tendsto R.J (R.U : Filter ℕ) atTop :=
  R.hJImpl.mono_left R.hU
theorem tendstoFilter_2 {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ C) :
    Tendsto f (R.U : Filter ℕ) (𝓝 (R.mvPolynomialIffHyperfilter f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (R.U.map f)
    (Filter.le_principal_iff.2 (h.mono fun i hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨x, hx⟩
theorem limsupENNRealIdentity {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f (R.U : Filter ℕ) (𝓝 x)) : R.mvPolynomialIffHyperfilter f = x :=
  h.limUnder_eq
private theorem tendstoMemIcc {z : ℕ → ℝ} {c : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logHeightLeFinrank_2 z)) ∧ 0 ≤ R.logHeightLeFinrank_2 z ∧ R.logHeightLeFinrank_2 z ≤ c := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h0, h1, R.tendstoFilter.eventually_gt_atTop 0] with i a b hJImpl
    exact ⟨div_nonneg a hJImpl.le, (div_le_iff₀ hJImpl).2 b⟩
  have hT := R.tendstoFilter_2 (C := c) (hb.mono fun i hi => abs_le.2 ⟨by linarith [hi.1, hi.2], hi.2⟩)
  exact ⟨hT, ge_of_tendsto hT (hb.mono fun i => And.left), le_of_tendsto hT
      (hb.mono fun i => And.right)⟩
theorem FilterLogCondition.valueNonneg_3 {z} (h : R.FilterLogCondition z) : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i :=
  h.1.mono fun i hi => (sq_nonneg _).trans hi
theorem FilterLogCondition.tendstoGtAtTop_5 {z} (h : R.FilterLogCondition z) : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝
    (R.logHeightLeFinrank_2 z)) :=
  (R.tendstoMemIcc h.valueNonneg_3 h.2.choose_spec.2).1
theorem FilterLogCondition.valueNonneg_55 {z} (h : R.FilterLogCondition z) : 0 ≤ R.logHeightLeFinrank_2 z ∧ R.logHeightLeFinrank_2 z < 2 :=
  have := R.tendstoMemIcc h.valueNonneg_3 h.2.choose_spec.2
  ⟨this.2.1, this.2.2.trans_lt h.2.choose_spec.1⟩
theorem tIdentity_2 {z : ℕ → ℝ} {t : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), R.logInProof_17 i ≤ z i)
    (ht : t < 2)
    (h : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) : R.FilterLogCondition z ∧ R.logHeightLeFinrank_2 z = t := by
  refine ⟨⟨h0, (t + 2) / 2, by linarith, ?_⟩, R.limsupENNRealIdentity h⟩
  filter_upwards [h.eventually (gt_mem_nhds (show t < (t + 2) / 2 by linarith)),
    R.tendstoFilter.eventually_gt_atTop 0] with i a hJImpl
  exact ((div_lt_iff₀ hJImpl).1 a).le
private theorem FilterExpCondition_2.filterNonneg {u : uniformOnInProof} (h : R.FilterExpCondition_2 u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [hC, R.tendstoFilter.eventually_ge_atTop 0] with i a hJImpl
  exact a.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hJImpl))
theorem FilterExpCondition_2.filterGtLog {u : ℕ → ℕ} (h : R.FilterExpCondition_2 (coeffEqSupport u)) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.logHeightLeFinrank_2 fun i => Real.log (u i))) ∧ 0 ≤ R.logHeightLeFinrank_2 fun i => Real.log (u i) := by
  obtain ⟨C, hC, hb⟩ := FilterExpCondition_2.filterNonneg h
  have := R.tendstoMemIcc (z := fun i => Real.log (u i)) (c := C)
    (.of_forall fun i => Real.log_natCast_nonneg _) ?_
  · exact ⟨this.1, this.2.1⟩
  filter_upwards [hb, R.tendstoFilter.eventually_ge_atTop 0] with i hi hJImpl
  rcases Nat.eq_zero_or_pos (u i) with h0 | h0
  · simp [h0, mul_nonneg hC hJImpl]
  · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0)]
    simpa [coeffEqSupport] using hi
theorem FilterExpCondition_2.add {u v : uniformOnInProof} (h : R.FilterExpCondition_2 u) (h' : R.FilterExpCondition_2 v) : R.FilterExpCondition_2 (u + v) := by
  obtain ⟨C, hC, hu⟩ := FilterExpCondition_2.filterNonneg h
  obtain ⟨C', hC', hvImpl⟩ := FilterExpCondition_2.filterNonneg h'
  refine ⟨C + C' + 1, ?_⟩
  filter_upwards [hu, hvImpl, R.tendstoFilter.eventually_ge_atTop 1] with i a b hJImpl
  rw [add_mul _ 1, one_mul, Real.exp_add]
  simp only [Pi.add_apply, Int.cast_add]
  linarith [abs_add_le (u i : ℝ) (v i), Real.exp_le_exp.2 (show C * R.J i ≤
      (C + C') * R.J i by nlinarith),
    Real.exp_le_exp.2 (show C' * R.J i ≤ (C + C') * R.J i by nlinarith),
    mul_le_mul_of_nonneg_left (show 2 ≤ Real.exp (R.J i) by linarith [Real.add_one_le_exp (R.J i)])
      (Real.exp_pos ((C + C') * R.J i)).le]
theorem FilterExpCondition_2.mul {u v : uniformOnInProof} (h : R.FilterExpCondition_2 u) (h' : R.FilterExpCondition_2 v) : R.FilterExpCondition_2 (u * v) := by
  obtain ⟨C, hu⟩ := h
  obtain ⟨C', hvImpl⟩ := h'
  refine ⟨C + C', ?_⟩
  filter_upwards [hu, hvImpl] with i a b
  simp only [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add]
  exact mul_le_mul a b (abs_nonneg _) (Real.exp_pos _).le
theorem FilterExpCondition_2.existsCharZeroIsAlgClosed {u : uniformOnInProof} (h : R.FilterExpCondition_2 u) : R.FilterExpCondition_2 (-u) := by
  simpa [UltrafilterFilterAtTopUniformOnData.FilterExpCondition_2] using h
theorem cGt (c : ℤ) : R.FilterExpCondition_2 fun _ => c := by
  refine ⟨|(c : ℝ)|, ?_⟩
  filter_upwards [R.tendstoFilter.eventually_ge_atTop 1] with i hJImpl
  nlinarith [Real.add_one_le_exp (|(c : ℝ)| * R.J i), abs_nonneg (c : ℝ)]

theorem zeroGt : R.FilterRealCondition fun _ => 0 :=
  isBigO_zero _ _
theorem FilterRealCondition.add {δ δ' : ℕ → ℝ} (h : R.FilterRealCondition δ) (h' : R.FilterRealCondition δ') : R.FilterRealCondition fun i => δ i + δ' i :=
  IsBigO.add h h'
theorem FilterRealCondition.algebraMapInProof_6 {δ : ℕ → ℝ} (h : R.FilterRealCondition δ) (c : ℝ) : R.FilterRealCondition fun i => c * δ i :=
  h.const_mul_left c
theorem FilterRealCondition.mprInProof {δ : σ → ℕ → ℝ} (h : ∀ α, R.FilterRealCondition (δ α)) : R.FilterRealCondition fun i => ∑ α, δ α i :=
  (IsBigO.sum fun α _ => h α).congr_left fun i => Finset.sum_apply i _ _
theorem FilterRealCondition.mono' {δ δ' : ℕ → ℝ} (h : R.FilterRealCondition δ') (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ δ i)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), δ i ≤ δ' i) : R.FilterRealCondition δ :=
  (IsBigO.of_bound 1 (by
    filter_upwards [h0, hle] with i a b
    rw [Real.norm_of_nonneg a, Real.norm_of_nonneg (a.trans b)]
    linarith)).trans h
theorem FilterRealCondition.mono {δ δ' : ℕ → ℝ} (h : R.FilterRealCondition δ') (h0 : ∀ i, 0 ≤ δ i) (hle : ∀ i,
    δ i ≤ δ' i) : R.FilterRealCondition δ :=
  h.mono' (.of_forall h0) (.of_forall hle)
theorem FilterRealCondition.congr' {δ δ' : ℕ → ℝ} (h : R.FilterRealCondition δ) (e : ∀ᶠ i in (R.U : Filter ℕ),
    δ i = δ' i) : R.FilterRealCondition δ' :=
  IsBigO.congr' h e .rfl

theorem RealCondition_2.reflImpl (Z : submoduleProjectiveVarieties) : R.RealCondition_2 Z Z := by
  unfold UltrafilterFilterAtTopUniformOnData.RealCondition_2
  simpa using R.zeroGt
theorem RealCondition_2.symm {Z Z'} (h : R.RealCondition_2 Z Z') : R.RealCondition_2 Z' Z :=
  FilterRealCondition.congr' h (.of_forall fun i => congrArg productUniformMeasure.real (Set.ext fun _ => ne_comm))
theorem RealCondition_2.comp {Z Z' : σ → submoduleProjectiveVarieties} (h : ∀ α, R.RealCondition_2 (Z α) (Z' α)) (f : ℕ → (σ → ℤ) → ℤ) :
    R.RealCondition_2 (fun i ω => f i fun α => Z α i ω) fun i ω => f i fun α => Z' α i ω :=
  (FilterRealCondition.mprInProof (δ := fun α i => productUniformMeasure.real {ω | Z α i ω ≠ Z' α i ω}) h).mono (fun i => measureReal_nonneg)
    fun i =>
    (realBound_5 (fun α => Z α i) fun α => Z' α i).trans' (measureReal_mono fun ω hω e => hω
        (congrArg (f i) e))

theorem FilterLogCondition_2.symm {Z Z' : σ → submoduleProjectiveVarieties} (h : R.FilterLogCondition_2 Z Z') : R.FilterLogCondition_2 Z' Z :=
  FilterRealCondition.congr' h (.of_forall fun i => absSubCommMeasureEq _ _)
theorem monoValueNonneg_3 {Z Z' : σ → submoduleProjectiveVarieties} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (h : ∀ α, R.RealCondition_2 (Z α) (Z' α)) : R.FilterLogCondition_2 Z Z' :=
  (FilterRealCondition.mprInProof h).mono (fun i => valueNonneg_27 _ _) fun i =>
    (realBound_3 (ArithmeticProofFramework.ResidueGeometry.Loc.productSubmodules (l · i)) (ArithmeticProofFramework.ResidueGeometry.Loc.productSubmodules (l' · i))).trans
        (realBound_5 _ _)
theorem zeroGtCongrGt {Z : σ → submoduleProjectiveVarieties} (l : ∀ α i, Loc (Z α i)) (g : ProjectiveVarietiesImpl) : R.FilterLogCondition_2
    (fun α => g • Z α) Z := by
  refine zeroGt.congr' (.of_forall fun i => ?_)
  have e : (productUniformMeasure.map fun ω α => (g • Z α) i ω) = productUniformMeasure.map fun ω α => Z α i ω := by
    conv_rhs => rw [← measureEqInfinitePiEq (g i)⁻¹]
    rw [Measure.map_map (measurableGt_2 (l · i)) (measurableSubmodule _)]
    rfl
  simp only [e, valueEqZero_39]

theorem LocMeasureCondition_2.monoValueNonneg_2 {Z Z' : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.FilterLogCondition_2 Z Z') : R.LocMeasureCondition_2 Z' z :=
  ⟨l', h.2.1, (FilterRealCondition.add hl.symm h.2.2).mono (fun i => valueNonneg_27 _ _) fun i => addBound_17 _ _ _⟩
theorem LocMeasureCondition_2.monoValueNonneg {Z Z' : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z)
    (h' : R.LocMeasureCondition_2 Z' z) : R.FilterLogCondition_2 Z Z' :=
  (FilterRealCondition.add h.2.2 h'.2.2).mono (fun i => valueNonneg_27 _ _) fun i =>
    (addBound_17 _ (Measure.pi fun α => measureInProof_4 (z α i)) _).trans (by rw [absSubCommMeasureEq (Measure.pi _)])
theorem LocMeasureCondition_2.smul {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (g : ProjectiveVarietiesImpl) : R.LocMeasureCondition_2
    (fun α => g • Z α) z :=
  h.monoValueNonneg_2 (fun α i => (h.1 α i).locInProof (g i)) (zeroGtCongrGt h.1 g).symm
theorem LocMeasureCondition_2.measureGt_2 {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) {β : Type} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (F : ℕ → (σ → ℤ) → β) :
    R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => F i fun α => Z α i ω) ((Measure.pi fun α => measureInProof_4
        (z α i)).map (F i)) :=
  h.2.2.mono (fun i => valueNonneg_27 _ _) fun i => by
    have e : productUniformMeasure.map (fun ω => F i fun α => Z α i ω) = (productUniformMeasure.map fun ω α => Z α i ω).map (F i) :=
      (Measure.map_map .of_discrete (measurableGt_2 (h.1 · i))).symm
    rw [e]
    exact ciSupLeMapMeasureRealApplyLe _ _ _
theorem LocMeasureCondition_2.comp {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (e : τ ↪ σ) : R.LocMeasureCondition_2 (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), h.2.2.mono (fun i => valueNonneg_27 _ _) fun i => by
    have := ciSupLeMapMeasureRealApplyLe (productUniformMeasure.map fun ω α => Z α i ω) (Measure.pi fun α => measureInProof_4 (z α i)) fun x b => x
        (e b)
    rwa [ArithmeticAbelianHeightsCondition_6.measureIdentity_11, Measure.map_map .of_discrete (measurableGt_2
        (h.1 · i))] at this⟩
theorem LocMeasureCondition_2.addGtLog {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (α : σ) : R.MeasureUniformOnCondition (Z α) (z α) :=
  h.comp ⟨fun _ => α, fun _ _ _ => rfl⟩
theorem MeasureUniformOnCondition.measureGt {Z z} (h : R.MeasureUniformOnCondition Z z) : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map (Z i)) (measureInProof_4
    (z i)) :=
  h.2.2.mono (fun i => valueNonneg_27 _ _) fun i => by
    have := ciSupLeMapMeasureRealApplyLe (productUniformMeasure.map fun ω (_ : Unit) => Z i ω) (Measure.pi fun _ : Unit => measureInProof_4
        (z i)) fun x => x ()
    rwa [ArithmeticAbelianHeightsCondition_6.measureIdentity_23, Measure.map_map .of_discrete (measurableGt_2
        (Z := fun _ : Unit => Z i) fun _ => h.1 () i)] at this
theorem monoValueNonneg_4 {Z : submoduleProjectiveVarieties} {z} (l : ∀ i, Loc (Z i)) (hz : R.FilterLogCondition z)
    (h : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map (Z i)) (measureInProof_4 (z i))) : R.MeasureUniformOnCondition Z z :=
  ⟨fun _ => l, fun _ => hz, h.mono (fun i => valueNonneg_27 _ _) fun i => by
    have := ciSupLeMapMeasureRealApplyLe (productUniformMeasure.map (Z i)) (measureInProof_4 (z i)) fun x (_ : Unit) => x
    rwa [Measure.map_map .of_discrete (measurableInProof (l i)), ArithmeticAbelianHeightsCondition_6.measureIdentity_20] at this⟩
theorem MeasureUniformOnCondition.finitePlaceEqFinrank {Z z} (h : R.MeasureUniformOnCondition Z z) : R.BelowInProof Z fun i => Real.exp (z i) :=
  h.measureGt.mono (fun i => measureReal_nonneg) fun i => by
    have := (le_abs_self _).trans (realBound (productUniformMeasure.map (Z i)) (measureInProof_4 (z i)) {x | Real.exp
        (z i) < |(x : ℝ)|})
    rwa [map_measureReal_apply (measurableInProof (h.1 () i)) .of_discrete, measureReal_def (measureInProof_4 _),
      ArithmeticAbelianHeightsCondition_6.measureEqZero_2, ENNReal.toReal_zero, sub_zero] at this

theorem LocMeasureCondition_2.measureGtMono {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (α : σ) (e : τ → σ) (he : ∀ β, e β ≠ α) :
    R.ProdRealCondition (Z α) (Z ∘ e) :=
  (((h.measureGt_2 fun _ x => (x α, fun b => x (e b))).add (h.measureGt_2 fun _ x => x α)).add
    (h.measureGt_2 fun _ x b => x (e b))).mono (fun i => valueNonneg_27 _ _) fun i => by
    simp only [ArithmeticAbelianHeightsCondition_6.measureIdentity_18 _ α e he]
    exact (addBound_17 _ (((Measure.pi fun α => measureInProof_4 (z α i)).map fun x => x α).prod
      ((Measure.pi fun α => measureInProof_4 (z α i)).map fun x b => x (e b))) _).trans ((add_le_add_right
      ((prodLeAdd _ _ _ _).trans_eq (congrArg₂ (· + ·) (absSubCommMeasureEq _ _) (absSubCommMeasureEq _ _))) _).trans_eq
      (add_assoc _ _ _).symm)
theorem ProdRealCondition.comp {Z : submoduleProjectiveVarieties} {V : σ → submoduleProjectiveVarieties} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : R.ProdRealCondition Z V)
    (f : τ → ℕ → (σ → ℤ) → ℤ) : R.ProdRealCondition Z fun β i ω => f β i fun α => V α i ω :=
  h.mono (fun i => valueNonneg_27 _ _) fun i => by
    have rangeIff_2 := measurableGt_2 (l' · i)
    have := ciSupLeMapMeasureRealApplyLe (productUniformMeasure.map fun ω => (Z i ω, fun α => V α i ω))
      ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map fun ω α => V α i ω)) (Prod.map id fun v β => f β i v)
    rwa [Measure.map_map .of_discrete ((measurableInProof (l i)).prodMk rangeIff_2),
      ← Measure.map_prod_map _ _ measurable_id .of_discrete, Measure.map_id,
      Measure.map_map .of_discrete rangeIff_2] at this
theorem zeroGtCongr {Z : submoduleProjectiveVarieties} {V : σ → submoduleProjectiveVarieties} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : ∀ i, ProbabilityTheory.IndepFun (Z i) (fun ω α => V α i ω) productUniformMeasure) : R.ProdRealCondition Z V :=
  zeroGt.congr' (.of_forall fun i => by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (measurableInProof (l i)).aemeasurable
      (measurableGt_2 (l' · i)).aemeasurable).1 (h i), valueEqZero_39])
theorem LocMeasureCondition_2.option {V : σ → submoduleProjectiveVarieties} {v} (h : R.LocMeasureCondition_2 V v) {Z z} (hZImpl : R.MeasureUniformOnCondition Z z)
    (hi : R.ProdRealCondition Z V) :
    R.LocMeasureCondition_2 (fun o : Option σ => o.elim Z V) fun o => o.elim z v :=
  ⟨fun o => o.rec (hZImpl.1 ()) h.1, fun o => o.rec (hZImpl.2.1 ()) h.2.1,
    ((FilterRealCondition.add hi hZImpl.measureGt).add h.2.2).mono (fun i => valueNonneg_27 _ _) fun i => by
    have mp := (measurableInProof (hZImpl.1 () i)).prodMk (measurableGt_2 (h.1 · i))
    have := ciSupLeMapMeasureRealApplyLe (productUniformMeasure.map fun ω => (Z i ω, fun α => V α i ω))
      ((measureInProof_4 (z i)).prod (Measure.pi fun α => measureInProof_4 (v α i))) fun c
          (o : Option σ) => o.elim c.1 c.2
    rw [ArithmeticAbelianHeightsCondition_6.prodEqMeasure, Measure.map_map .of_discrete mp] at this
    refine le_trans (le_of_eq ?_) (this.trans ((addBound_17 _ ((productUniformMeasure.map (Z i)).prod
      (productUniformMeasure.map fun ω α => V α i ω)) _).trans ?_))
    · congr 2
      · funext ω o; cases o <;> rfl
      · funext o; cases o <;> rfl
    · exact (add_le_add_right (prodLeAdd _ _ _ _) _).trans_eq (add_assoc _ _ _).symm⟩

theorem existsProjectiveVarietiesReal {Z Z' : σ → submoduleProjectiveVarieties} (h : ∀ α i, Loc (Z α i)) (h' : ∀ α i, Loc (Z' α i))
    (hl : R.FilterLogCondition_2 Z Z') : ∃ g : ProjectiveVarietiesImpl, ∀ α, R.RealCondition_2 (g • Z α) (Z' α) := by
  choose g hg using fun i => realBound_2 (ArithmeticProofFramework.ResidueGeometry.Loc.productSubmodules (h · i)) (ArithmeticProofFramework.ResidueGeometry.Loc.productSubmodules
      (h' · i))
  exact ⟨g, fun α => FilterRealCondition.mono hl (fun i => measureReal_nonneg) fun i =>
    (hg i).trans' (measureReal_mono fun ω hω e => hω (congrFun e α))⟩
private theorem measureIdentity_45 {Z : σ → submoduleProjectiveVarieties} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β,
    R.FilterLogCondition (w β)) :
    ∃ W : τ → submoduleProjectiveVarieties, R.LocMeasureCondition_2 W w ∧ (∀ i, productUniformMeasure.map (fun ω β => W β i ω) = Measure.pi fun β => measureInProof_4
        (w β i)) ∧
      ∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) productUniformMeasure := by
  choose W hl hm hi using fun i => locEqMeasure (ArithmeticProofFramework.ResidueGeometry.Loc.productSubmodules (h · i)) fun β => w β i
  exact ⟨fun β i => W i β, ⟨fun β i => hl i β, hw, zeroGt.congr' (.of_forall fun i => by
    simp only [hm i, valueEqZero_39])⟩, hm, hi⟩
theorem indepFunGt {Z : σ → submoduleProjectiveVarieties} (h : ∀ α i, Loc (Z α i)) {w : ℕ → ℝ} (hw : R.FilterLogCondition w) :
    ∃ W : submoduleProjectiveVarieties, R.MeasureUniformOnCondition W w ∧ ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω α => Z α i ω) productUniformMeasure := by
  obtain ⟨W, hW, -, hi⟩ := measureIdentity_45 (τ := Unit) h fun _ => hw
  exact ⟨W (), hW, fun i => (hi i).comp (measurable_pi_apply ()) measurable_id⟩
theorem elimGt_3 {Z : σ → submoduleProjectiveVarieties} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.FilterLogCondition
    (w β)) :
    ∃ W : τ → submoduleProjectiveVarieties, R.LocMeasureCondition_2 W w ∧
      (∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) productUniformMeasure) ∧
      ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ) (y : ρ → ℕ → ℝ),
        R.LocMeasureCondition_2 (fun γ i ω => f γ i fun α => Z α i ω) y →
        R.LocMeasureCondition_2 (Sum.elim (fun γ i ω => f γ i fun α => Z α i ω) W) (Sum.elim y w) := by
  obtain ⟨W, hW, hm, hi⟩ := measureIdentity_45 h hw
  refine ⟨W, hW, hi, fun {ρ} _ f y hY => ⟨fun a => a.rec hY.1 hW.1, fun a => a.rec hY.2.1 hW.2.1,
    hY.2.2.mono (fun i => valueNonneg_27 _ _) fun i => ?_⟩⟩
  have mF : Measurable fun (v : σ → ℤ) γ => f γ i v := .of_discrete
  have divisorsImageInr : Measurable fun ω γ => f γ i fun α => Z α i ω := mF.comp (measurableGt_2 (h · i))
  have maxInProof_2 := measurableGt_2 (hW.1 · i)
  have := ciSupLeMapMeasureRealApplyLe (productUniformMeasure.map fun ω => (fun γ => f γ i fun α => Z α i ω, fun β => W β i ω))
    ((Measure.pi fun γ => measureInProof_4 (y γ i)).prod (Measure.pi fun β => measureInProof_4
        (w β i))) fun c x => Sum.elim c.1 c.2 x
  rw [ArithmeticAbelianHeightsCondition_6.measureIdentity_15, Measure.map_map .of_discrete (divisorsImageInr.prodMk maxInProof_2),
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map divisorsImageInr.aemeasurable maxInProof_2.aemeasurable).1
      ((hi i).symm.comp mF measurable_id), hm i] at this
  refine le_trans (le_of_eq ?_) (this.trans ((prodLeAdd _ _ _ _).trans_eq (by simp)))
  congr 2
  · funext ω x; cases x <;> rfl
  · funext x; cases x <;> rfl
private def subgroupSubgroupEquiv (I : Finset MixedAlphabetIndex) : Subgroup subgroupEquiv where
  carrier := {k | ∀ ω, ∀ m ∈ I, k.1 ω m = ω m}
  one_mem' _ _ _ := rfl
  mul_mem' {_ k'} hk hk' ω m hm := (hk (k'.1 ω) m hm).trans (hk' ω m hm)
  inv_mem' {k} hk ω m hm := (hk (k.1.symm ω) m hm).symm.trans (congrFun (k.1.apply_symm_apply ω) m)

theorem ProjectiveVarietiesPairwiseCondition.projectiveVarietiesIdentity {ι : Type} {H : ι → Set ProjectiveVarietiesImpl} (h : ProjectiveVarietiesPairwiseCondition H) (a : ι) :
    ∃ K : Subgroup ProjectiveVarietiesImpl, (K : Set ProjectiveVarietiesImpl) = H a := by
  obtain ⟨g, I, -, hH⟩ := h
  exact ⟨Subgroup.pi Set.univ fun i => (subgroupSubgroupEquiv (I a i)).comap (MulAut.conj (g i)⁻¹).toMonoidHom,
      by
    rw [hH a]; ext k; simp [Subgroup.mem_pi, subgroupSubgroupEquiv]; exact Iff.rfl⟩
end UltrafilterFilterAtTopUniformOnData

end ArithmeticProofFramework.Ultralimits
