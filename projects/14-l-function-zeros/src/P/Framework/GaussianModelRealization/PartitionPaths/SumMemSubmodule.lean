module
public import P.GaloisGaussianGeometry.PartitionStepFunctions.FoundationsLemmas
public import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal Pointwise
noncomputable section
namespace ArithmeticProofFramework.ClassDefReducibilityWarnTheory
open RadialMetricAction PartitionPath
set_option warn.classDefReducibility false

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I : Finset N} {x y w : PartitionPath N}

omit [DecidableEq N] in
theorem supEqLeftPosEq (h : x.IsFiltrationOn I) {t : ℝ} (ht : 0 < t) : x.restrict I t = x t := by
  rw [PartitionPath.restrict]; exact sup_eq_left.2 (h.pos t ht)

omit [DecidableEq N] in
theorem valuationBoundIdentity_16 (hx : x.IsNonnegativeFiltration) {t : ℝ} (ht : t ≤ 0) : x.restrict I t = coordinatePartition I := by
  rw [PartitionPath.restrict, hx.2 t ht, bot_sup_eq]

theorem valuationBoundEqBot (I : Finset N) : coordinatePartition I ⊓ outsidePartition I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n => by
    by_cases hn : n ∈ I
    exacts [ElimCondition.valuationBoundIff.1 e.1 n hn, ElimCondition.iffElimCondition.1 e.2 n hn]

def aevalEqRange (φ : ℝ → SamplePartition N) : PartitionPath N := fun t => if t ≤ 0 then ⊥ else φ t

omit [DecidableEq N] in
theorem iteEqRightNotGeEq (φ : ℝ → SamplePartition N) {t : ℝ} (ht : 0 < t) : aevalEqRange φ t = φ t := by simp [aevalEqRange, ht.not_ge]

theorem negIteEqLeft {φ : ℝ → SamplePartition N} (mono : Monotone φ) (fin : (Set.range φ).Finite)
    (left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, φ s = φ t) (high : ∃ t, φ t = ⊤)
    (pos : ∀ t, 0 < t → (φ t).IsSupportedOn I) : (aevalEqRange φ).IsNonnegativeFiltration ∧ (aevalEqRange φ).IsFiltrationOn I := by
  have neg : ∀ t, t ≤ 0 → aevalEqRange φ t = ⊥ := fun t ht => by simp [aevalEqRange, ht]
  obtain ⟨T, hT⟩ := high
  have on : (aevalEqRange φ).IsFiltrationOn I :=
    { mono := fun s t hst => by
        unfold aevalEqRange
        split_ifs <;> first | exact bot_le | exact mono hst | linarith
      finite := (fin.insert ⊥).subset <| Set.range_subset_iff.2 fun t => by
        unfold aevalEqRange
        split_ifs
        exacts [.inl rfl, .inr ⟨t, rfl⟩]
      left := fun t => by
        obtain ⟨ε, hε, e⟩ := left t
        rcases le_or_gt t 0 with ht | ht
        · exact ⟨ε, hε, fun s hs => by rw [neg s (hs.2.trans ht), neg t ht]⟩
        refine ⟨min ε t, lt_min hε ht, fun s hs => ?_⟩
        rw [iteEqRightNotGeEq φ (by linarith [hs.1, min_le_right ε t]), iteEqRightNotGeEq φ ht]
        exact e s ⟨by linarith [hs.1, min_le_left ε t], hs.2⟩
      low := ⟨0, neg 0 le_rfl⟩
      high := ⟨max T 1, by
        rw [iteEqRightNotGeEq φ (lt_max_of_lt_right one_pos), top_le_iff.1 (hT.symm.trans_le (mono (le_max_left T 1)))]⟩
      pos := fun t ht => by rw [iteEqRightNotGeEq φ ht]; exact pos t ht
      neg := fun t ht => by rw [PartitionPath.restrict, neg t ht, bot_sup_eq, valuationBoundEqBot] }
  exact ⟨⟨⟨I, on⟩, neg⟩, on⟩

def aevalEqZero_3 (I : Finset N) (x : PartitionPath N) (r : ℝ) : Set ℝ := {t | 0 < t ∧ r ≤ partitionEntropy I (x t)}

private theorem maximalIdealIff_2 {r t : ℝ} : t ∈ aevalEqZero_3 I x r ↔ 0 < t ∧ r ≤ partitionEntropy I (x t) := Iff.rfl

theorem tBound_6 (h : Monotone x) {T : ℝ} (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ aevalEqZero_3 I x r) : t ≤ T := by
  refine le_of_not_gt fun hlt => ?_
  have := (maximalIdealIff_2.1 ht).2
  rw [top_le_iff.1 (hT.symm.trans_le (h hlt.le)), topEqZero_2] at this
  linarith

theorem bddAboveInProof (h : x.IsFiltrationOn I) {r : ℝ} (hr : 0 < r) : BddAbove (aevalEqZero_3 I x r) :=
  let ⟨_, hT⟩ := h.high
  ⟨_, fun _ ht => tBound_6 h.mono hT hr ht⟩

theorem sSupNonneg (r : ℝ) : 0 ≤ sSup (aevalEqZero_3 I x r) :=
  Real.sSup_nonneg fun _ ht => (maximalIdealIff_2.1 ht).1.le

theorem submoduleIdentity_20 (hx : x.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) {r : ℝ} (hr : 0 < r) : x.entropyQuantile I r = sSup (aevalEqZero_3 I x r) := by
  have mem : ∀ t, 0 < t → (r ≤ partitionEntropy I (x.restrict I t) ↔ t ∈ aevalEqZero_3 I x r) := fun t ht => by
    simp [maximalIdealIff_2, supEqLeftPosEq h ht, ht]
  have ub : ∀ t, r ≤ partitionEntropy I (x.restrict I t) → t ≤ sSup (aevalEqZero_3 I x r) := fun t ht =>
    (le_or_gt t 0).elim (·.trans (sSupNonneg r)) fun h0 => le_csSup (bddAboveInProof h hr) ((mem t h0).1 ht)
  have zero : 0 ≤ sSup {t | r ≤ partitionEntropy I (x.restrict I t)} := by
    by_cases e : r ≤ partitionEntropy I (x.restrict I 0)
    · exact le_csSup ⟨_, ub⟩ e
    refine Real.sSup_nonneg fun t ht => (le_or_gt 0 t).resolve_right fun h0 => e ?_
    rwa [valuationBoundIdentity_16 hx le_rfl, ← valuationBoundIdentity_16 (I := I) hx h0.le]
  exact le_antisymm (Real.sSup_le ub (sSupNonneg r))
    (Real.sSup_le (fun t ht => le_csSup ⟨_, ub⟩ ((mem t (maximalIdealIff_2.1 ht).1).2 ht)) zero)

theorem evalIffEqMul_4 (x : PartitionPath N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    (x.dilate ξ).entropyQuantile I r = ξ * x.entropyQuantile I r := by
  show sSup {t | r ≤ partitionEntropy I (x.restrict I (t / ξ))} = ξ * sSup {t | r ≤ partitionEntropy I (x.restrict I t)}
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    div_eq_inv_mul]

theorem twoStepConditionEq (m : GaussianSeedModel N) (hw : w.IsNonnegativeFiltration) (hx : x.IsNonnegativeFiltration) (hy : y.IsNonnegativeFiltration) (wxImpl : OnCommonChain I w x)
    (wyImpl : OnCommonChain I w y) (idealQuotient : OnCommonChain I x y)
    (h : ∀ r, 0 < r → w.entropyQuantile I r = x.entropyQuantile I r + y.entropyQuantile I r) : m.F w = m.F x ⊞₂ m.F y := by
  obtain ⟨-, facts, pair⟩ := HasGaussianChainLaw.algebraMapMapRingHom m.mass leTopImpMap m.normal
  have valuationDistinct_2 : ∀ z : PartitionPath N, z.IsNonnegativeFiltration → OnCommonChain I w z →
      (∀ r, 0 < r → (w.entropyQuantile I r - 2 * z.entropyQuantile I r) ^ 2 = (x.entropyQuantile I r - y.entropyQuantile I r) ^ 2) →
      dist (m.F w) ((2 : ℝ≥0) • m.F z) = dist (m.F x) (m.F y) := by
    intro z hz wz hl
    rw [← (facts z hz).2.2.2 2 two_ne_zero, (pair I x y hx hy idealQuotient).2.1, (pair I w (z.dilate ((2 : ℝ≥0) : ℝ)) hw
      (leTopImpMap.scale hz (by norm_num)) ⟨wz.1, wz.2.1.evalIff (by norm_num), fun s t => wz.2.2 s _⟩).2.1]
    unfold PartitionPath.entropyProfileDist
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le (valueNonneg_43 I _)] at hr
    show (w.entropyQuantile I r - (z.dilate ((2 : ℝ≥0) : ℝ)).entropyQuantile I r) ^ 2 = (x.entropyQuantile I r - y.entropyQuantile I r) ^ 2
    rw [evalIffEqMul_4 z (by norm_num) r]
    exact_mod_cast hl r hr.1
  exact wIdentity_8 (valuationDistinct_2 x hx wxImpl fun r hr => by rw [h r hr]; ring)
    (valuationDistinct_2 y hy wyImpl fun r hr => by rw [h r hr]; ring)

omit [DecidableEq N] in
theorem leOrGtInl (hw : Monotone w) (hx : x.IsNonnegativeFiltration) (hy : y.IsNonnegativeFiltration) (sSupInProof_6 : x.IsFiltrationOn I) (sSupInProof_5 : y.IsFiltrationOn I)
    (cardSubmodule : ∀ t, 0 < t → ∃ s, x t = w s) (expSymPowerSeries : ∀ t, 0 < t → ∃ s, y t = w s) : OnCommonChain I x y := by
  refine ⟨sSupInProof_6, sSupInProof_5, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · left; rw [valuationBoundIdentity_16 hx hs]; exact le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · right; rw [valuationBoundIdentity_16 hy ht]; exact le_sup_right
  obtain ⟨a, singleIdentity⟩ := cardSubmodule s hs
  obtain ⟨b, evalIdentity⟩ := expSymPowerSeries t ht
  rw [supEqLeftPosEq sSupInProof_6 hs, supEqLeftPosEq sSupInProof_5 ht, singleIdentity, evalIdentity]
  exact (le_total a b).imp (hw ·) (hw ·)

def sumMemSubmodule_2 (a : ℝ) (x : PartitionPath N) : PartitionPath N := aevalEqRange fun t => x (t + a)

theorem monoFinite_2 (h : x.IsFiltrationOn I) {a : ℝ} (ha : 0 ≤ a) : (sumMemSubmodule_2 a x).IsNonnegativeFiltration ∧ (sumMemSubmodule_2 a x).IsFiltrationOn I := by
  obtain ⟨T, hT⟩ := h.high
  refine negIteEqLeft (fun s t hst => h.mono (by linarith)) (h.finite.subset ?_) (fun t => ?_)
    ⟨T - a, by rw [sub_add_cancel]; exact hT⟩ fun t ht => h.pos _ (by linarith)
  · rintro _ ⟨t, rfl⟩; exact ⟨t + a, rfl⟩
  · obtain ⟨ε, hε, e⟩ := h.left (t + a)
    exact ⟨ε, hε, fun s hs => e (s + a) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

omit [DecidableEq N] in
theorem evalIffEqTop (Y : SamplePartition N) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (PartitionPath.F Y).dilate a t = if t ≤ a then Y else ⊤ := by
  show (if t / a ≤ 0 then ⊥ else if t / a ≤ 1 then Y else ⊤) = _
  simp [(div_pos ht ha).not_ge, div_le_one ha]

theorem sSupIdentity_8 (h : x.IsFiltrationOn I) {a : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → x t = x a)
    {r : ℝ} (hr : 0 < r) :
    sSup (aevalEqZero_3 I x r) = sSup (aevalEqZero_3 I ((PartitionPath.F (x a)).dilate a) r) + sSup (aevalEqZero_3 I (sumMemSubmodule_2 a x) r) := by
  have hAddIff : ∀ t, t ∈ aevalEqZero_3 I (sumMemSubmodule_2 a x) r ↔ 0 < t ∧ r ≤ partitionEntropy I (x (t + a)) := fun t =>
    maximalIdealIff_2.trans (and_congr_right fun ht => by simp [sumMemSubmodule_2, iteEqRightNotGeEq _ ht])
  have logSqrt : ∀ t, t ∈ aevalEqZero_3 I ((PartitionPath.F (x a)).dilate a) r ↔ t ∈ Set.Ioc 0 a ∧ r ≤ partitionEntropy I (x a) :=
    fun t => by
    rw [maximalIdealIff_2]
    by_cases ht : 0 < t
    · rw [evalIffEqTop _ ha ht]
      split_ifs with addBoundCls <;> simp [ht, addBoundCls, topEqZero_2, hr.not_ge]
    · simp [ht]
  have low : ∀ t, 0 < t → partitionEntropy I (x t) ≤ partitionEntropy I (x a) := fun t ht => by
    rcases le_total t a with addBoundCls | addBoundCls
    · rw [first t ht addBoundCls]
    · exact quotientSoundLe I (h.mono addBoundCls)
  by_cases hY : r ≤ partitionEntropy I (x a)
  swap
  · have none (S : Set ℝ) (hS : ∀ t ∈ S, r ≤ partitionEntropy I (x a)) : sSup S = 0 := by
      rw [Set.eq_empty_of_forall_notMem fun t ht => hY (hS t ht), Real.sSup_empty]
    rw [none (aevalEqZero_3 I x r) fun t ht => (maximalIdealIff_2.1 ht).2.trans (low t (maximalIdealIff_2.1 ht).1),
      none _ fun t ht => ((logSqrt t).1 ht).2,
      none _ fun t ht => ((hAddIff t).1 ht).2.trans (low _ (by linarith [((hAddIff t).1 ht).1])), add_zero]
  rw [show aevalEqZero_3 I ((PartitionPath.F (x a)).dilate a) r = Set.Ioc 0 a from
    Set.ext fun t => (logSqrt t).trans (and_iff_left hY), csSup_Ioc ha]
  have yMembership : ∀ t, 0 < t → t ≤ a → t ∈ aevalEqZero_3 I x r := fun t ht addBoundCls => ⟨ht, by rwa [first t ht addBoundCls]⟩
  have shift : ∀ t, a < t → t ∈ aevalEqZero_3 I x r → t - a ∈ aevalEqZero_3 I (sumMemSubmodule_2 a x) r := fun t addBoundCls ht =>
    (hAddIff _).2 ⟨by linarith, by simpa using (maximalIdealIff_2.1 ht).2⟩
  have hBddAboveIdentity := bddAboveInProof h hr
  have botGt := le_csSup hBddAboveIdentity (yMembership a ha le_rfl)
  have nn := sSupNonneg (I := I) (x := sumMemSubmodule_2 a x) r
  refine le_antisymm (Real.sSup_le (fun t ht => ?_) (by linarith)) ?_
  · rcases le_or_gt t a with addBoundCls | addBoundCls
    · linarith
    · linarith [le_csSup (bddAboveInProof (monoFinite_2 h ha.le).2 hr) (shift t addBoundCls ht)]
  have : sSup (aevalEqZero_3 I (sumMemSubmodule_2 a x) r) ≤ sSup (aevalEqZero_3 I x r) - a := Real.sSup_le (fun c hc => by
    obtain ⟨hc, e⟩ := (hAddIff c).1 hc
    linarith [le_csSup hBddAboveIdentity (show c + a ∈ aevalEqZero_3 I x r from ⟨by linarith, e⟩)]) (by linarith)
  linarith

theorem haPosEq (m : GaussianSeedModel N) (hx : x.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) {a : ℝ≥0} (ha : 0 < a)
    (first : ∀ t : ℝ, 0 < t → t ≤ a → x t = x a) :
    m.F x = (a • m.F (PartitionPath.F (x a))) ⊞₂ m.F (sumMemSubmodule_2 a x) := by
  have ha' : (0 : ℝ) < a := ha
  have hY : SamplePartition.IsSupportedOn (x a) I := h.pos a ha'
  have step : ((PartitionPath.F (x a)).dilate a).IsNonnegativeFiltration := leTopImpMap.scale (iteEqLeftEvalIff hY) ha'
  have hEvalIffIdentity_10 : ((PartitionPath.F (x a)).dilate a).IsFiltrationOn I := (zeroLeOneMove hY).evalIff ha'
  obtain ⟨hMonoFiniteHa, hMonoFiniteHa_2⟩ := monoFinite_2 h ha'.le
  obtain ⟨-, facts, -⟩ := HasGaussianChainLaw.algebraMapMapRingHom m.mass leTopImpMap m.normal
  obtain ⟨T, hT⟩ := h.high
  have hEvalIffIdentity_9 : ∀ t, 0 < t → ∃ s, (PartitionPath.F (x a)).dilate a t = x s := fun t ht => by
    rw [evalIffEqTop _ ha' ht]
    split_ifs
    exacts [⟨a, rfl⟩, ⟨T, hT.symm⟩]
  have hAddIdentity_286 : ∀ t, 0 < t → ∃ s, sumMemSubmodule_2 a x t = x s := fun t ht => ⟨t + a, iteEqRightNotGeEq _ ht⟩
  rw [← (facts _ (iteEqLeftEvalIff hY)).2.2.2 a ha.ne']
  refine twoStepConditionEq m hx step hMonoFiniteHa
    (leOrGtInl h.mono hx step h hEvalIffIdentity_10 (fun t _ => ⟨t, rfl⟩) hEvalIffIdentity_9)
    (leOrGtInl h.mono hx hMonoFiniteHa h hMonoFiniteHa_2 (fun t _ => ⟨t, rfl⟩) hAddIdentity_286)
    (leOrGtInl h.mono step hMonoFiniteHa hEvalIffIdentity_10 hMonoFiniteHa_2 hEvalIffIdentity_9 hAddIdentity_286) fun r hr => ?_
  rw [submoduleIdentity_20 hx h hr, submoduleIdentity_20 step hEvalIffIdentity_10 hr, submoduleIdentity_20 hMonoFiniteHa hMonoFiniteHa_2 hr]
  exact sSupIdentity_8 h ha' first hr

end ArithmeticProofFramework.ClassDefReducibilityWarnTheory
