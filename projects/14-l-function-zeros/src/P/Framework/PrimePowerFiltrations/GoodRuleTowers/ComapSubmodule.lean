module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.AddEqMatrix
import P.MetricUltralimits.QuotientAndGradedSystems.Top
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.IsFiniteMeasureIntegrableMapMeasure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

structure MeasurableSpaceMeasureFinCellData (Ω : Type*) [MeasurableSpace Ω] (L : Type*) [CompleteRankLattice L] where
  ν : Measure Ω
  fin : IsFiniteMeasure ν
  cell : Set Ω → L
  hCellEqTop : cell Set.univ = ⊤
  hCellIdentity : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∩ F) = cell E ⊓ cell F
  hCellIdentity_2 : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∪ F) = cell E ⊔ cell F
  hCellEqReal : ∀ E, MeasurableSet E → val (cell E) = ν.real E
attribute [instance] MeasurableSpaceMeasureFinCellData.fin
namespace MeasurableSpaceMeasureFinCellData
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [CompleteRankLattice L] (C : MeasurableSpaceMeasureFinCellData Ω L)
open RadialMetricAction L2Filtration
private theorem aEqB_143 {a b : L} (h : a ≤ b) (hvImpl : val b ≤ val a) : a = b :=
  (lt_or_eq_of_le h).resolve_left fun hl => absurd hvImpl (not_le.2 (RealValuedLattice.strict hl))

theorem cellEqBot : C.cell ∅ = ⊥ :=
  (aEqB_143 bot_le (by rw [C.hCellEqReal _ .empty, measureReal_empty, CompleteRankLattice.val_bot])).symm

private theorem cellBound_3 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ⊆ F) : C.cell E ≤ C.cell F :=
  inf_eq_left.1 (by rw [← C.hCellIdentity E F hE hF, Set.inter_eq_left.2 h])

theorem cellBound {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ≤ᵐ[C.ν] F) :
    C.cell E ≤ C.cell F := by
  rw [← inf_eq_left, ← C.hCellIdentity E F hE hF]
  exact aEqB_143 (C.cellBound_3 (hE.inter hF) hE Set.inter_subset_left) (by
    rw [C.hCellEqReal _ hE, C.hCellEqReal _ (hE.inter hF)]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae (h.mono fun _ h1 h2 => ⟨h2, h1 h2⟩)))

private theorem cellIdentity_15 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E =ᵐ[C.ν] F) : C.cell E = C.cell F :=
  le_antisymm (C.cellBound hE hF h.le) (C.cellBound hF hE h.symm.le)

private theorem matrixEqRange : totalRank L = C.ν.real Set.univ := by
  rw [totalRank, ← C.hCellEqTop, C.hCellEqReal _ MeasurableSet.univ]

private theorem disjointCell {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : Disjoint (C.cell E) (C.cell F) := by
  rw [disjoint_iff, ← C.hCellIdentity E F hE hF, Set.disjoint_iff_inter_eq_empty.1 h, C.cellEqBot]

theorem isComplCell {E : Set Ω} (hE : MeasurableSet E) : IsCompl (C.cell E) (C.cell Eᶜ) :=
  ⟨C.disjointCell hE hE.compl disjoint_compl_right, codisjoint_iff.2 (by
    rw [← C.hCellIdentity_2 _ _ hE hE.compl, Set.union_compl_self, C.hCellEqTop])⟩

private theorem measurableSetAccumulate {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (k : ℕ) : MeasurableSet (Set.accumulate E k) :=
  .biUnion (Set.to_countable _) fun i _ => hE i

theorem cellIdentity_2 {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) :
    C.cell (⋃ n, E n) = ⨆ n, C.cell (E n) := by
  have hU := MeasurableSet.iUnion hE
  have step : ∀ k, C.cell (Set.accumulate E k) ≤ ⨆ n, C.cell (E n) := by
    intro k
    induction k with
    | zero => rw [Set.accumulate_zero_nat]; exact le_iSup (fun n => C.cell (E n)) 0
    | succ k ih =>
      rw [Set.accumulate_succ, C.hCellIdentity_2 _ _ (measurableSetAccumulate hE k) (hE _)]
      exact sup_le ih (le_iSup (fun n => C.cell (E n)) _)
  refine (aEqB_143 (iSup_le fun n => C.cellBound_3 (hE n) hU (Set.subset_iUnion E n)) ?_).symm
  rw [C.hCellEqReal _ hU]
  have t := (ENNReal.tendsto_toReal (measure_ne_top C.ν _)).comp
    (tendsto_measure_iUnion_accumulate (μ := C.ν) (s := E))
  exact le_of_tendsto' t fun k => (C.hCellEqReal _ (measurableSetAccumulate hE k)).symm.trans_le
    (RealValuedLattice.strict.monotone (step k))

theorem cellIdentity {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) :
    C.cell (⋂ n, E n) = ⨅ n, C.cell (E n) := by
  have hI := MeasurableSet.iInter hE
  have hD : ∀ k, MeasurableSet (Set.dissipate E k) := fun k =>
    .biInter (Set.to_countable _) fun i _ => hE i
  have step : ∀ k, ⨅ n, C.cell (E n) ≤ C.cell (Set.dissipate E k) := by
    intro k
    induction k with
    | zero => rw [Set.dissipate_zero_nat]; exact iInf_le _ 0
    | succ k ih =>
      rw [Set.dissipate_succ, C.hCellIdentity _ _ (hD k) (hE _)]
      exact le_inf ih (iInf_le _ _)
  refine aEqB_143 (le_iInf fun n => C.cellBound_3 hI (hE n) (Set.iInter_subset E n)) ?_
  have t := (ENNReal.tendsto_toReal (measure_ne_top C.ν _)).comp
    (tendsto_measure_iInter_atTop (μ := C.ν) (fun k => (hD k).nullMeasurableSet)
      Set.antitone_dissipate ⟨0, measure_ne_top _ _⟩)
  rw [Set.iInter_dissipate] at t
  rw [C.hCellEqReal _ hI]
  exact ge_of_tendsto' t fun k => (RealValuedLattice.strict.monotone (step k)).trans_eq (C.hCellEqReal _ (hD k))

private theorem existsLogCard {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) : MeasurableSet {ω | a ≤ g ω} :=
  measurableSet_le measurable_const hg

private theorem integrableOnGtReal {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    IntegrableOn (fun a => a * C.ν.real {ω | a ≤ g ω}) (Set.Ioi 0) := by
  have hmeas : Measurable fun a : ℝ => a * C.ν.real {ω | a ≤ g ω} :=
    measurable_id.mul (Antitone.measurable fun a b hab =>
      measureReal_mono (fun ω hω => le_trans hab hω))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have lc := lintegral_rpow_eq_lintegral_meas_le_mul C.ν (f := fun ω => max (g ω) 0)
    (Filter.Eventually.of_forall fun ω => le_max_right _ _) (hg.max measurable_const).aemeasurable
    two_pos
  have fin : ∫⁻ ω, ENNReal.ofReal (max (g ω) 0 ^ (2 : ℝ)) ∂C.ν < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) h.integrable_sq.hasFiniteIntegral
    rw [Real.rpow_two, Real.enorm_of_nonneg (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by
      rcases le_total (g ω) 0 with hω | hω <;> simp [hω, sq_nonneg])
  rw [lc] at fin
  have e : ∫⁻ t in Set.Ioi 0, C.ν {a | t ≤ max (g a) 0} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) =
      ∫⁻ t in Set.Ioi 0, C.ν {ω | t ≤ g ω} * ENNReal.ofReal t := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    norm_num [le_max_iff, not_le.2 (Set.mem_Ioi.1 ht)]
  have expLeS := ENNReal.lt_top_of_mul_ne_top_right fin.ne (ENNReal.ofReal_pos.2 two_pos).ne'
  rw [e] at expLeS
  refine (le_of_eq ?_).trans_lt expLeS
  refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht' : 0 ≤ t := (Set.mem_Ioi.1 ht).le
  rw [Real.enorm_of_nonneg (mul_nonneg ht' measureReal_nonneg), ENNReal.ofReal_mul ht',
    ofReal_measureReal (measure_ne_top _ _), mul_comm]

private theorem cellGt_2 {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    IsL2Filtration fun a => C.cell {ω | a ≤ g ω} := by
  have lv := existsLogCard hg
  refine ⟨fun a b hab => C.cellBound_3 (lv b) (lv a) fun ω hω => le_trans hab hω, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro a
    refine le_antisymm
      (le_iInf₂ fun b hb => C.cellBound_3 (lv a) (lv b) fun ω hω => le_trans (le_of_lt hb) hω) ?_
    have e : {ω | a ≤ g ω} = ⋂ n : ℕ, {ω | a - 1 / ((n : ℝ) + 1) ≤ g ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h n => (sub_le_self _ Nat.one_div_pos_of_nat.le).trans h, le_of_tendsto' (by
        simpa using (tendsto_const_nhds (x := a)).sub tendsto_one_div_add_atTop_nhds_zero_nat)⟩
    rw [e, C.cellIdentity fun n => lv _]
    exact le_iInf fun n => iInf₂_le _
      (by simp only [Set.mem_Iio]; linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])
  · refine top_unique ?_
    rw [← C.hCellEqTop,
      ← (Set.iUnion_eq_univ_iff (f := fun n : ℕ => {ω | -(n : ℝ) ≤ g ω})).2 fun ω =>
      (exists_nat_ge (-g ω)).imp fun _ hn => neg_le.1 hn, C.cellIdentity_2 fun n => lv _]
    exact iSup_le fun n => le_iSup (fun a => C.cell {ω | a ≤ g ω}) _
  · refine bot_unique ?_
    rw [← C.cellEqBot,
      ← (Set.iInter_eq_empty_iff (f := fun n : ℕ => {ω | (n : ℝ) ≤ g ω})).2 fun ω =>
      (exists_nat_gt (g ω)).imp fun _ hn => not_le.2 hn, C.cellIdentity fun n => lv _]
    exact le_iInf fun n => iInf_le (fun a => C.cell {ω | a ≤ g ω}) _
  · exact (C.integrableOnGtReal hg h).congr_fun (fun a _ => by rw [C.hCellEqReal _ (lv a)])
      measurableSet_Ioi
  · have hG := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2
        (C.integrableOnGtReal (g := fun ω => -g ω) hg.neg h.neg)
    rw [show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 by ext; simp] at hG
    have hvImpl : Antitone fun a => val (C.cell {ω | a ≤ g ω}) := fun a b hab =>
      RealValuedLattice.strict.monotone (C.cellBound_3 (lv b) (lv a) fun ω hω => le_trans hab hω)
    refine Integrable.mono hG
      (measurable_id.mul (measurable_const.sub hvImpl.measurable)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iio).2 (Filter.Eventually.of_forall fun a _ => ?_))
    have e : totalRank L - val (C.cell {ω | a ≤ g ω}) = C.ν.real {ω | a ≤ g ω}ᶜ := by
      rw [C.matrixEqRange, C.hCellEqReal _ (lv a), measureReal_compl (lv a)]
    simp only [Function.comp_apply, e, norm_mul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun ω (hω : ¬ a ≤ g ω) =>
      show -a ≤ -g ω from neg_le_neg (not_le.1 hω).le) (abs_nonneg a)

theorem cellGt (f : Lp ℝ 2 C.ν) :
    IsL2Filtration fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω} :=
  C.cellGt_2 (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)

def subMembership (f : Lp ℝ 2 C.ν) : L2Filtration L :=
  L2Filtration.ofIsL2Filtration (fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω}) (C.cellGt f)

theorem subMembershipEqCell (f : Lp ℝ 2 C.ν) {g : Ω → ℝ} (hg : Measurable g) (h : f =ᵐ[C.ν] g) (a : ℝ) :
    (C.subMembership f).step a = C.cell {ω | a ≤ g ω} :=
  C.cellIdentity_15 (existsLogCard (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable a) (existsLogCard hg a)
    (((Lp.aestronglyMeasurable f).ae_eq_mk.symm.trans h).mono fun _ hω => congrArg (a ≤ ·) hω)

private theorem idealBound_2 (f : Lp ℝ 2 C.ν) : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[C.ν] g :=
  ⟨_, (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable,
    (Lp.aestronglyMeasurable f).ae_eq_mk⟩

theorem subMembershipIdentity_14 (f g : Lp ℝ 2 C.ν) : jointRankMeasure (C.subMembership f) (C.subMembership g) = C.ν.map fun ω => (f ω, g ω) := by
  obtain ⟨f', hf', efImpl⟩ := C.idealBound_2 f
  obtain ⟨g', hg', eg⟩ := C.idealBound_2 g
  rw [Measure.map_congr (efImpl.prodMk eg)]
  refine measureIdentity _ _ fun a b => ?_
  rw [map_measureReal_apply (hf'.prodMk hg') (measurableSet_Ici.prod measurableSet_Ici),
    C.subMembershipEqCell f hf' efImpl, C.subMembershipEqCell g hg' eg, ← C.hCellIdentity _ _ (existsLogCard hf' a) (existsLogCard hg' b),
    C.hCellEqReal _ ((existsLogCard hf' a).inter (existsLogCard hg' b))]
  rfl

theorem subMembershipIdentity_6 (f : Lp ℝ 2 C.ν) : (C.subMembership f).rankMeasure = C.ν.map f := by
  obtain ⟨f', hf', efImpl⟩ := C.idealBound_2 f
  rw [Measure.map_congr efImpl]
  refine measureExtOfIciEq _ fun a => ?_
  rw [map_measureReal_apply hf' measurableSet_Ici, C.subMembershipEqCell f hf' efImpl, C.hCellEqReal _ (existsLogCard hf' a)]
  rfl

theorem isometrySubMembership : Isometry C.subMembership := by
  refine Isometry.of_dist_eq fun f g => ?_
  obtain ⟨f', hf', efImpl⟩ := C.idealBound_2 f
  obtain ⟨g', hg', eg⟩ := C.idealBound_2 g
  have h1 : dist (C.subMembership f) (C.subMembership g) ^ 2 = ∫ ω, (f' ω - g' ω) ^ 2 ∂C.ν := by
    rw [dist_sq_eq_integral_sq_sub, subMembershipIdentity_14, Measure.map_congr (efImpl.prodMk eg),
      integral_map (hf'.prodMk hg').aemeasurable
        (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - p.2) ^ 2).aestronglyMeasurable]
  have h2 : dist f g ^ 2 = ∫ ω, (f' ω - g' ω) ^ 2 ∂C.ν := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f g, efImpl, eg] with ω h hf hg
    rw [h, Pi.sub_apply, hf, hg, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (h1.trans h2.symm)

theorem subMembershipEqZero : C.subMembership 0 = 0 := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [C.subMembershipEqCell 0 (measurable_zero) (Lp.coeFn_zero ℝ 2 C.ν) a, L2Filtration.stepEqBot]
  split_ifs with h <;> simp [h, C.hCellEqTop, C.cellEqBot]

private theorem subMembershipIdentity_25 (f g : Lp ℝ 2 C.ν) : C.subMembership (f + g) = C.subMembership f ⊞₂ C.subMembership g ∧
    conePairing (C.subMembership f) (C.subMembership g) = inner ℝ f g ∧ ∀ a : ℝ≥0, C.subMembership ((a : ℝ) • f) = a • C.subMembership f :=
  RadialMetricAction.addEqMatrix_2 (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.isometrySubMembership.dist_eq v w) C.subMembershipEqZero trivial trivial

theorem subMembershipIdentity (f g : Lp ℝ 2 C.ν) : C.subMembership (f + g) = C.subMembership f ⊞₂ C.subMembership g := (C.subMembershipIdentity_25 f g).1

theorem subMembershipIdentity_2 (c : ℝ≥0) (f : Lp ℝ 2 C.ν) : C.subMembership ((c : ℝ) • f) = c • C.subMembership f :=
  (C.subMembershipIdentity_25 f f).2.2 c

theorem matrixEqInner (f g : Lp ℝ 2 C.ν) : conePairing (C.subMembership f) (C.subMembership g) = inner ℝ f g := (C.subMembershipIdentity_25 f g).2.1

theorem subMembership_10 (f : Lp ℝ 2 C.ν) : IsOpposite (C.subMembership f) (C.subMembership (-f)) := by
  change C.subMembership f ⊞₂ C.subMembership (-f) = 0
  rw [← C.subMembershipIdentity, add_neg_cancel, C.subMembershipEqZero]

def MeasurableSetCellCondition (S : L) : Prop := ∀ E, MeasurableSet E → S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ
theorem cellInProof_2 {E : Set Ω} (hE : MeasurableSet E) : C.MeasurableSetCellCondition (C.cell E) := fun F hF => by
  rw [← C.hCellIdentity _ _ hE hF, ← C.hCellIdentity _ _ hE hF.compl,
    ← C.hCellIdentity_2 _ _ (hE.inter hF) (hE.inter hF.compl), Set.inter_union_compl]

private theorem cellBound_5 {S : L} (h : C.MeasurableSetCellCondition S) {E F : Set Ω} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (hd : Disjoint E F) :
    val (S ⊓ C.cell (E ∪ F)) = val (S ⊓ C.cell E) + val (S ⊓ C.cell F) := by
  have hU := hE.union hF
  have iooCarrier : Eᶜ ∩ (E ∪ F) = F := by
    rw [Set.inter_union_distrib_left, Set.compl_inter_self, Set.empty_union,
      Set.inter_eq_right.2 hd.subset_compl_left]
  have e1 : S ⊓ C.cell (E ∪ F) = S ⊓ C.cell E ⊔ S ⊓ C.cell F := by
    conv_lhs => rw [h E hE]
    rw [sup_inf_assoc_of_le _ (inf_le_right.trans (C.cellBound_3 hE hU Set.subset_union_left)),
      inf_assoc,
      ← C.hCellIdentity _ _ hE.compl hU, iooCarrier]
  have m := RealValuedLattice.val_sup_add_val_inf (S ⊓ C.cell E) (S ⊓ C.cell F)
  have hb : S ⊓ C.cell E ⊓ (S ⊓ C.cell F) = ⊥ :=
    le_bot_iff.1 ((inf_le_inf inf_le_right inf_le_right).trans
      (disjoint_iff.1 (C.disjointCell hE hF hd)).le)
  rw [hb, CompleteRankLattice.val_bot] at m
  rw [e1]
  linarith

private theorem eNNRealToRealLeToRealLe {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {μ' : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {E : Set α} {F : Set β}
    (h : μ.real E ≤ μ'.real F) : μ E ≤ μ' F :=
  (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 h

private theorem realEqCell_3 {S : L} (h : C.MeasurableSetCellCondition S) : ∃ μ : Measure Ω, μ ≤ C.ν ∧
    ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E) := by
  obtain ⟨μ, hfin, hμ⟩ := realIdentity_4 C.ν (fun E => val (S ⊓ C.cell E))
    (fun I _ => padicValRatNonneg _)
    (fun I hI => by rw [← C.hCellEqReal _ hI]; exact RealValuedLattice.strict.monotone inf_le_right)
    (fun E F hE hF hd => C.cellBound_5 h hE hF hd)
  refine ⟨μ, Measure.le_iff.2 fun E hE => eNNRealToRealLeToRealLe ?_, hμ⟩
  rw [hμ E hE, ← C.hCellEqReal _ hE]
  exact RealValuedLattice.strict.monotone inf_le_right

theorem sEqStep_2 (S : L) : C.MeasurableSetCellCondition S ↔ ∀ f, L2Filtration.PairingsCancelAt (C.subMembership f) (C.subMembership (-f)) S := by
  constructor
  · intro h f
    obtain ⟨f', hf', efImpl⟩ := C.idealBound_2 f
    have en : (-f : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -f' ω :=
      (Lp.coeFn_neg f).trans (efImpl.mono fun ω hω => by simp [hω])
    refine ((C.subMembership_10 f).sEqStep_2 S).2 fun a ha => ?_
    have hE := existsLogCard hf' a
    have h0 : C.ν (f' ⁻¹' {a}) = 0 := by
      rwa [C.subMembershipIdentity_6, Measure.map_congr efImpl, Measure.map_apply hf' (measurableSet_singleton a)] at ha
    have e : C.cell {ω | -a ≤ -f' ω} = C.cell {ω | a ≤ f' ω}ᶜ :=
      C.cellIdentity_15 (existsLogCard hf'.neg _) hE.compl ((measure_eq_zero_iff_ae_notMem.1 h0).mono
        fun ω hω => propext (by simp at hω ⊢; grind))
    rw [C.subMembershipEqCell f hf' efImpl, C.subMembershipEqCell (-f) (g := fun ω => -f' ω) hf'.neg en, e]
    exact h _ hE
  · intro h E hE
    let f : Lp ℝ 2 C.ν := indicatorConstLp 2 hE (measure_ne_top C.ν E) (1 : ℝ)
    have efImpl : f =ᵐ[C.ν] E.indicator fun _ => (1 : ℝ) := indicatorConstLp_coeFn
    have hm : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
    have en : (-f : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -E.indicator (fun _ => (1 : ℝ)) ω :=
      (Lp.coeFn_neg f).trans (efImpl.mono fun ω hω => by simp [hω])
    have k := ((C.subMembership_10 f).sEqStep_2 S).1 (h f) (1 / 2) (by
      rw [C.subMembershipIdentity_6, Measure.map_congr efImpl, Measure.map_apply hm (measurableSet_singleton _)]
      convert measure_empty (μ := C.ν)
      ext ω
      by_cases hω : ω ∈ E <;> norm_num [hω])
    rw [C.subMembershipEqCell f hm efImpl,
      C.subMembershipEqCell (-f) (g := fun ω => -E.indicator (fun _ => (1 : ℝ)) ω) hm.neg en] at k
    convert k using 4 <;> ext ω <;> by_cases hω : ω ∈ E <;> norm_num [hω]

theorem subMembership_11 (f g : Lp ℝ 2 C.ν) : PairingsCancelOnSteps (C.subMembership f) (C.subMembership (-f)) (C.subMembership g) := fun a => by
  obtain ⟨g', hg', eg⟩ := C.idealBound_2 g
  rw [C.subMembershipEqCell g hg' eg]
  exact (C.sEqStep_2 _).1 (C.cellInProof_2 (existsLogCard hg' a)) f
private theorem subMembershipStep {z : L2Filtration L} (h : ∀ a, C.MeasurableSetCellCondition (z.step a)) (f : Lp ℝ 2 C.ν)
    (a : ℝ) : C.MeasurableSetCellCondition ((z ⊞₂ C.subMembership f).step a) :=
  (C.sEqStep_2 _).2 fun k =>
    (C.subMembership_10 k).stepInProof (fun b => (C.sEqStep_2 _).1 (h b) k) (C.subMembership_11 k f) a

section MeasureProdCondition
variable {z : L2Filtration L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (measurableSetReal : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  (g : Lp ℝ 2 C.ν) {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include measurableSetReal hg eg

private theorem measureIdentity_50 : jointRankMeasure z (C.subMembership g) = μ.map fun p => (p.2, g' p.1) := by
  refine measureIdentity _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  have e : (fun p : Ω × ℝ => (p.2, g' p.1)) ⁻¹' (Set.Ici a ×ˢ Set.Ici b) =
      {ω | b ≤ g' ω} ×ˢ Set.Ici a := by
    ext; simp [and_comm]
  rw [e, measurableSetReal _ _ (existsLogCard hg b), C.subMembershipEqCell g hg eg, inf_comm]

private theorem subMembershipEqAdd : (z ⊞₂ C.subMembership g).rankMeasure = μ.map fun p => p.2 + g' p.1 := by
  rw [addIdentity_180 (fun a b => stepBoundInProof_3 z (C.subMembership g) a b) (addIdentity _ _).le,
    C.measureIdentity_50 measurableSetReal g hg eg,
    Measure.map_map measurable_add (by fun_prop)]
  rfl

private theorem realLeCell (h : ∀ a, C.MeasurableSetCellCondition (z.step a)) {E : Set Ω}
    (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.subMembership g).step b) := by
  set w := z ⊞₂ C.subMembership g
  have key : ∀ b' δ, 0 < δ →
      μ.real {p | p.1 ∈ E ∧ b' + δ ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ w.step b') := by
    intro b' δ hδ
    obtain ⟨m, hmle, hm⟩ := C.realEqCell_3 (C.subMembershipStep h g b')
    have : IsFiniteMeasure m := isFiniteMeasure_of_le C.ν hmle
    have hs := MeasurableSetIciMeasureRealComplTheory.addBound_149 (ν := m) (μ := μ) hg hδ (b := b')
      (fun s E' hEImpl hsg => by
        refine eNNRealToRealLeToRealLe ?_
        rw [measurableSetReal _ _ hEImpl, hm _ hEImpl]
        refine RealValuedLattice.strict.monotone (le_inf ((le_inf inf_le_right (inf_le_left.trans ?_)).trans
          (by simpa using stepBoundInProof_3 z (C.subMembership g) (b' - s) s)) inf_le_left)
        rw [C.subMembershipEqCell g hg eg]; exact C.cellBound_3 hEImpl (existsLogCard hg s) hsg) hE
    have := ENNReal.toReal_mono (measure_ne_top m E) hs
    rwa [← measureReal_def, ← measureReal_def, hm _ hE, inf_comm] at this
  have hanti : Antitone fun n : ℕ => C.cell E ⊓ w.step (b - 2 * (1 / ((n : ℝ) + 1))) :=
    fun n k hnk => inf_le_inf_left _ (w.anti (by gcongr))
  obtain ⟨B, hB, hlim⟩ := RealValuedLattice.down _ hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact padicValRatNonneg _⟩
  have hBle : B ≤ C.cell E ⊓ w.step b := by
    refine le_inf ((hB 0).trans inf_le_left) ?_
    rw [w.left b]
    refine le_iInf₂ fun c hc => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < (b - c) / 2 by linarith [Set.mem_Iio.1 hc])
    exact (hB n).trans (inf_le_right.trans (w.anti (by linarith)))
  refine le_trans (ge_of_tendsto' hlim fun n => ?_) (RealValuedLattice.strict.monotone hBle)
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (key (b - 2 * (1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat)
  rintro p ⟨h1, h2⟩
  exact ⟨h1, le_trans (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]) h2⟩

private theorem realEqCell_2 (h : ∀ a, C.MeasurableSetCellCondition (z.step a)) {E : Set Ω}
    (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} = val (C.cell E ⊓ (z ⊞₂ C.subMembership g).step b) := by
  have l1 := C.realLeCell measurableSetReal g hg eg h hE b
  have l2Impl := C.realLeCell measurableSetReal g hg eg h hE.compl b
  have hm : Measurable fun p : Ω × ℝ => p.2 + g' p.1 := by fun_prop
  have tot : μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} + μ.real {p | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} =
      val ((z ⊞₂ C.subMembership g).step b) := by
    have hd : Disjoint {p : Ω × ℝ | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} {p | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} :=
      Set.disjoint_left.2 fun p h1 h2 => h2.1 h1.1
    have hB : MeasurableSet {p : Ω × ℝ | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} :=
      (measurable_fst hE.compl).inter (measurableSet_le measurable_const hm)
    rw [← measureReal_union hd hB, ← rankMeasure_Ici_eq_val_step,
      C.subMembershipEqAdd measurableSetReal g hg eg, map_measureReal_apply hm measurableSet_Ici]
    congr 1
    ext p
    by_cases hp : p.1 ∈ E <;> simp [hp]
  have split := C.cellBound_5 (C.subMembershipStep h g b) hE hE.compl disjoint_compl_right
  rw [Set.union_compl_self, C.hCellEqTop, inf_top_eq] at split
  rw [inf_comm] at l1 l2Impl ⊢
  linarith
end MeasureProdCondition

theorem realEqCell {z : L2Filtration L} (h : ∀ a, C.MeasurableSetCellCondition (z.step a)) :
    ∃ μ : Measure (Ω × ℝ), IsFiniteMeasure μ ∧
    μ.map Prod.fst = C.ν ∧ μ.map Prod.snd = z.rankMeasure ∧
    (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
    ∀ f g : Lp ℝ 2 C.ν, jointRankMeasure (C.subMembership f) (z ⊞₂ C.subMembership g) = μ.map fun p => (f p.1, p.2 + g p.1) := by
  choose m hmle hm using fun a => C.realEqCell_3 (h a)
  have (a : ℝ) : IsFiniteMeasure (m a) := isFiniteMeasure_of_le C.ν (hmle a)
  have anti : Antitone m := fun a b hab => Measure.le_iff.2 fun E hE => eNNRealToRealLeToRealLe (by
    rw [hm b E hE, hm a E hE]; exact RealValuedLattice.strict.monotone (inf_le_inf_right _ (z.anti hab)))
  have hρ : ∀ a, (m a).real Set.univ = z.rankMeasure.real (Set.Ici a) := fun a => by
    rw [hm a _ MeasurableSet.univ, C.hCellEqTop, inf_top_eq, rankMeasure_Ici_eq_val_step]
  have hu : C.ν.real Set.univ = z.rankMeasure.real Set.univ := by rw [rankMeasure_univ, C.matrixEqRange]
  obtain ⟨μ, hfst, irrationalInProof⟩ := MeasurableSetIciMeasureRealComplTheory.iciIdentity_4 hmle anti hρ hu
  have hfin : IsFiniteMeasure μ := by
    rw [← Measure.isFiniteMeasure_map_iff measurable_fst.aemeasurable, hfst]; infer_instance
  have measurableSetReal : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a) :=
    fun E a hE => by rw [measureReal_def, irrationalInProof E a hE, ← measureReal_def, hm a E hE, inf_comm]
  have hsnd : μ.map Prod.snd = z.rankMeasure := by
    refine (measureExtOfIciEq z fun a => ?_).symm
    rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← Set.univ_prod,
      measurableSetReal _ _ MeasurableSet.univ, C.hCellEqTop, top_inf_eq]
  refine ⟨μ, hfin, hfst, hsnd, measurableSetReal, fun f g => ?_⟩
  obtain ⟨f', hf', efImpl⟩ := C.idealBound_2 f
  obtain ⟨g', hg', eg⟩ := C.idealBound_2 g
  have lift : ∀ {u v : Ω → ℝ}, u =ᵐ[C.ν] v → ∀ᵐ p ∂μ, u p.1 = v p.1 := fun huv =>
    ae_of_ae_map measurable_fst.aemeasurable (by rwa [hfst])
  rw [Measure.map_congr (g := fun p => (f' p.1, p.2 + g' p.1)) (by
    filter_upwards [lift efImpl, lift eg] with p h1 h2 using by rw [h1, h2])]
  refine measureIdentity _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    C.subMembershipEqCell f hf' efImpl, ← C.realEqCell_2 measurableSetReal g hg' eg h (existsLogCard hf' a) b]
  rfl

theorem subMembershipIdentity_9 {z : L2Filtration L} (h : ∀ a, C.MeasurableSetCellCondition (z.step a)) (f g : Lp ℝ 2 C.ν) :
    z ⊞₂ C.subMembership f ⊞₂ C.subMembership g = z ⊞₂ C.subMembership (f + g) ∧ ∀ a, C.MeasurableSetCellCondition ((z ⊞₂ C.subMembership f).step a) := by
  refine ⟨?_, C.subMembershipStep h f⟩
  rw [C.subMembershipIdentity]
  exact (C.subMembership_10 g).elimShiftEq (fun b => (C.sEqStep_2 _).1 (h b) g) (C.subMembership_11 g f)

def tagInProof {L' : Type*} [CompleteRankLattice L'] (φ : BoundedLatticeHom L L') (hvImpl : ∀ a, val (φ a) = val a) :
    MeasurableSpaceMeasureFinCellData Ω L' where
  ν := C.ν
  fin := C.fin
  cell E := φ (C.cell E)
  hCellEqTop := by rw [C.hCellEqTop]; exact φ.map_top'
  hCellIdentity E F hE hF := by rw [C.hCellIdentity E F hE hF]; exact φ.map_inf' _ _
  hCellIdentity_2 E F hE hF := by rw [C.hCellIdentity_2 E F hE hF]; exact φ.map_sup' _ _
  hCellEqReal E hE := by simp only [hvImpl, C.hCellEqReal E hE]
def comapSubmodule {Ω' : Type*} [MeasurableSpace Ω'] (π : Ω → Ω') (hπ : Measurable π) : MeasurableSpaceMeasureFinCellData Ω' L where
  ν := C.ν.map π
  fin := inferInstance
  cell E := C.cell (π ⁻¹' E)
  hCellEqTop := by simp only [Set.preimage_univ, C.hCellEqTop]
  hCellIdentity E F hE hF := by rw [Set.preimage_inter]; exact C.hCellIdentity _ _ (hπ hE) (hπ hF)
  hCellIdentity_2 E F hE hF := by rw [Set.preimage_union]; exact C.hCellIdentity_2 _ _ (hπ hE) (hπ hF)
  hCellEqReal E hE := by rw [C.hCellEqReal _ (hπ hE), map_measureReal_apply hπ hE]
end MeasurableSpaceMeasureFinCellData

end ArithmeticProofFramework
