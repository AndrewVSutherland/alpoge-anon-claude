module

public import P.Framework.GaussianModels.StepRankIntegrals.SetoidComap
public import P.Framework.GaussianModelRealization.PartitionPaths.SumMemSubmodule
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.GaussianModelRealization.GaussianModels.GaussianGeometry

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.IsChainSetIntegralCongrFunTheory

open ArithmeticProofFramework ArithmeticProofFramework.ClassDefReducibilityWarnTheory RadialMetricAction

def of_applyInProof : List (SamplePartition MixedAlphabetIndex × ℝ) → PartitionPath MixedAlphabetIndex
  | [] => aevalEqRange fun _ => ⊤
  | p :: l => aevalEqRange fun t => if t ≤ p.2 then p.1 else of_applyInProof l (t - p.2)

def ValuationCondition (I : Finset MixedAlphabetIndex) (l : List (SamplePartition MixedAlphabetIndex × ℝ)) : Prop :=
  l.Pairwise (fun p q => p.1 ≤ q.1) ∧ ∀ p ∈ l, p.1.IsSupportedOn I ∧ 0 ≤ p.2

def sumInProof_13 (I : Finset MixedAlphabetIndex) (l : List (SamplePartition MixedAlphabetIndex × ℝ)) (r : ℝ) : ℝ :=
  (l.map fun p => if r ≤ partitionEntropy I p.1 then p.2 else 0).sum

theorem ofApplyEqTop {t : ℝ} (ht : 0 < t) : of_applyInProof [] t = ⊤ := by
  simp [of_applyInProof, aevalEqRange, not_le.2 ht]

theorem ofApplyIdentity_16 (Y : SamplePartition MixedAlphabetIndex) (a : ℝ) (l : List (SamplePartition MixedAlphabetIndex × ℝ)) {t : ℝ} (ht : 0 < t) :
    of_applyInProof ((Y, a) :: l) t = if t ≤ a then Y else of_applyInProof l (t - a) := by
  simp [of_applyInProof, aevalEqRange, not_le.2 ht]

theorem ofApplyEqBot (l : List (SamplePartition MixedAlphabetIndex × ℝ)) {t : ℝ} (ht : t ≤ 0) : of_applyInProof l t = ⊥ := by
  cases l <;> simp [of_applyInProof, aevalEqRange, ht]

theorem ofApplyIdentity_22 (l : List (SamplePartition MixedAlphabetIndex × ℝ)) {t : ℝ} (ht : 0 < t) :
    of_applyInProof l t = ⊤ ∨ ∃ p ∈ l, of_applyInProof l t = p.1 := by
  induction l generalizing t with
  | nil => exact Or.inl (ofApplyEqTop ht)
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    rw [ofApplyIdentity_16 Y a l ht]
    split_ifs with h
    · exact Or.inr ⟨(Y, a), List.mem_cons_self, rfl⟩
    · rcases ih (t := t - a) (by linarith [not_le.1 h]) with h' | ⟨q, hq, e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem ValuationCondition.computableGtTail {I : Finset MixedAlphabetIndex} {p : SamplePartition MixedAlphabetIndex × ℝ} {l : List (SamplePartition MixedAlphabetIndex × ℝ)} (h : ValuationCondition I (p :: l)) :
    ValuationCondition I l :=
  ⟨(List.pairwise_cons.1 h.1).2, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩

theorem ofApply_6 {I : Finset MixedAlphabetIndex} {l : List (SamplePartition MixedAlphabetIndex × ℝ)} (h : ValuationCondition I l) :
    (of_applyInProof l).IsNonnegativeFiltration ∧ (of_applyInProof l).IsFiltrationOn I := by
  induction l with
  | nil =>
    refine negIteEqLeft monotone_const ?_ (fun _ => ⟨1, one_pos, fun _ _ => rfl⟩) ⟨0, rfl⟩
      (fun _ _ => show coordinatePartition I ≤ ⊤ from le_top)
    rw [Set.range_const]
    exact Set.finite_singleton _
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    obtain ⟨hc, hon⟩ := ih h.computableGtTail
    have hY : Y.IsSupportedOn I := (h.2 (Y, a) List.mem_cons_self).1
    have hle : ∀ q ∈ l, Y ≤ q.1 := (List.pairwise_cons.1 h.1).1
    have hvalImpl : ∀ s, 0 < s → Y ≤ of_applyInProof l s := fun s hs => by
      rcases ofApplyIdentity_22 l hs with e | ⟨q, hq, e⟩
      · rw [e]; exact le_top
      · rw [e]; exact hle q hq
    refine negIteEqLeft (φ := fun t => if t ≤ a then Y else of_applyInProof l (t - a)) ?_ ?_ ?_ ?_ ?_
    · intro t₁ t₂ h₁₂
      simp only
      split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · exact hvalImpl _ (by linarith [not_le.1 h₂])
      · exact absurd (h₁₂.trans h₂) h₁
      · exact hon.mono (by linarith)
    · refine ((Set.finite_singleton Y).union hon.finite).subset ?_
      rintro _ ⟨t, rfl⟩
      simp only
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr ⟨_, rfl⟩
    · intro t
      by_cases ht : t ≤ a
      · exact ⟨1, one_pos, fun s hs => by simp only [ht, hs.2.trans ht, ite_true]⟩
      · obtain ⟨ε, hε, hε'⟩ := hon.left (t - a)
        refine ⟨min ε (t - a), lt_min hε (by linarith [not_le.1 ht]), fun s hs => ?_⟩
        have hm := min_le_right ε (t - a)
        have hm' := min_le_left ε (t - a)
        have hs₁ : ¬ s ≤ a := by linarith [hs.1]
        simp only [hs₁, ht, ite_false]
        exact hε' _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · obtain ⟨t₀, ht₀⟩ := hon.high
      refine ⟨a + max t₀ 1, ?_⟩
      have h₁ : ¬ a + max t₀ 1 ≤ a := by linarith [le_max_right t₀ 1]
      simp only [h₁, ite_false, add_sub_cancel_left]
      exact top_unique (ht₀ ▸ hon.mono (le_max_left t₀ 1))
    · intro t ht
      by_cases h₁ : t ≤ a
      · simp only [h₁, ite_true]; exact hY
      · simp only [h₁, ite_false]; exact hon.pos _ (by linarith [not_le.1 h₁])

theorem ofApplyIdentity_17 (Y : SamplePartition MixedAlphabetIndex) {a : ℝ} (ha : 0 < a) (l : List (SamplePartition MixedAlphabetIndex × ℝ)) :
    sumMemSubmodule_2 a (of_applyInProof ((Y, a) :: l)) = of_applyInProof l := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [sumMemSubmodule_2, aevalEqRange, ht, ite_true]; exact (ofApplyEqBot l ht).symm
  · simp only [sumMemSubmodule_2, aevalEqRange, ht, ite_false]
    rw [ofApplyIdentity_16 Y a l (by linarith [not_le.1 ht])]
    simp only [show ¬ t + a ≤ a by linarith [not_le.1 ht], ite_false, add_sub_cancel_right]

theorem ofApplyIdentity_24 (Y : SamplePartition MixedAlphabetIndex) (l : List (SamplePartition MixedAlphabetIndex × ℝ)) : of_applyInProof ((Y, 0) :: l) = of_applyInProof l := by
  funext t
  by_cases ht : t ≤ 0
  · rw [ofApplyEqBot _ ht, ofApplyEqBot _ ht]
  · rw [ofApplyIdentity_16 Y 0 l (not_le.1 ht)]
    simp only [ht, ite_false, sub_zero]

theorem ofApplyIdentity_9 (Y : SamplePartition MixedAlphabetIndex) : PartitionPath.F Y = of_applyInProof [(Y, 1)] := by
  funext t
  by_cases ht : t ≤ 0
  · rw [ofApplyEqBot _ ht]; simp [PartitionPath.F, ht]
  · rw [ofApplyIdentity_16 Y 1 [] (not_le.1 ht)]
    by_cases h₁ : t ≤ 1
    · simp [PartitionPath.F, ht, h₁]
    · simp only [PartitionPath.F, ht, h₁, ite_false]
      exact (ofApplyEqTop (by linarith [not_le.1 h₁])).symm

theorem sSupIdentity_14 (I : Finset MixedAlphabetIndex) (Y : SamplePartition MixedAlphabetIndex) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    sSup (aevalEqZero_3 I ((PartitionPath.F Y).dilate a) r) = if r ≤ partitionEntropy I Y then a else 0 := by
  split_ifs with hY
  · have e : aevalEqZero_3 I ((PartitionPath.F Y).dilate a) r = Ioc 0 a := by
      ext t
      simp only [aevalEqZero_3, mem_ofPred_eq, mem_Ioc]
      constructor
      · rintro ⟨ht, hr'⟩
        refine ⟨ht, ?_⟩
        by_contra addBoundCls
        rw [evalIffEqTop Y ha ht, ite_eq_right addBoundCls, topEqZero_2] at hr'
        linarith
      · rintro ⟨ht, addBoundCls⟩
        exact ⟨ht, by rw [evalIffEqTop Y ha ht, ite_eq_left addBoundCls]; exact hY⟩
    rw [e, csSup_Ioc ha]
  · have e : aevalEqZero_3 I ((PartitionPath.F Y).dilate a) r = ∅ := by
      ext t
      simp only [aevalEqZero_3, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro ht
      rw [evalIffEqTop Y ha ht]
      split_ifs
      · exact lt_of_not_ge hY
      · rw [topEqZero_2]; exact hr
    rw [e, Real.sSup_empty]

theorem sSupEqSum {I : Finset MixedAlphabetIndex} {l : List (SamplePartition MixedAlphabetIndex × ℝ)} (h : ValuationCondition I l) {r : ℝ} (hr : 0 < r) :
    sSup (aevalEqZero_3 I (of_applyInProof l) r) = sumInProof_13 I l r := by
  induction l with
  | nil =>
    have e : aevalEqZero_3 I (of_applyInProof []) r = ∅ := by
      ext t
      simp only [aevalEqZero_3, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro ht
      rw [ofApplyEqTop ht, topEqZero_2]; exact hr
    simp [e, sumInProof_13]
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    have ha : 0 ≤ a := (h.2 (Y, a) List.mem_cons_self).2
    have hl : sumInProof_13 I ((Y, a) :: l) r = (if r ≤ partitionEntropy I Y then a else 0) + sumInProof_13 I l r := by
      simp [sumInProof_13]
    rw [hl]
    rcases ha.eq_or_lt with h₀ | hpos
    · subst h₀
      rw [ofApplyIdentity_24, ih h.computableGtTail]
      simp
    · have hLamIdentity : of_applyInProof ((Y, a) :: l) a = Y := by
        rw [ofApplyIdentity_16 Y a l hpos, ite_eq_left le_rfl]
      have first : ∀ t, 0 < t → t ≤ a → of_applyInProof ((Y, a) :: l) t = of_applyInProof ((Y, a) :: l) a := by
        intro t ht addBoundCls
        rw [hLamIdentity, ofApplyIdentity_16 Y a l ht, ite_eq_left addBoundCls]
      rw [sSupIdentity_8 (ofApply_6 h).2 hpos first hr, hLamIdentity, ofApplyIdentity_17 Y hpos, ih h.computableGtTail,
        sSupIdentity_14 I Y hpos hr]

theorem ofApplyLeValuationBound {I : Finset MixedAlphabetIndex} {l : List (SamplePartition MixedAlphabetIndex × ℝ)} (h : ValuationCondition I l) :
    ∀ t, 0 < t → partitionEntropy I (of_applyInProof l t) ≤ partitionEntropy I (coordinatePartition I) :=
  fun t ht => quotientSoundLe I ((ofApply_6 h).2.pos t ht)

theorem ofApply_7 {I : Finset MixedAlphabetIndex} {S : Set (SamplePartition MixedAlphabetIndex)} (hS : IsChain (· ≤ ·) S)
    {l l' : List (SamplePartition MixedAlphabetIndex × ℝ)} (h : ValuationCondition I l) (h' : ValuationCondition I l') (hLogBound_44 : ∀ p ∈ l, p.1 ∈ S)
    (hSMembership_5 : ∀ p ∈ l', p.1 ∈ S) : PartitionPath.OnCommonChain I (of_applyInProof l) (of_applyInProof l') := by
  obtain ⟨hc, hon⟩ := ofApply_6 h
  obtain ⟨hc', existsBoundOfContinuousOn⟩ := ofApply_6 h'
  refine ⟨hon, existsBoundOfContinuousOn, fun s t => ?_⟩
  by_cases hs : s ≤ 0
  · left; rw [valuationBoundIdentity_16 hc hs]; exact le_sup_right
  by_cases ht : t ≤ 0
  · right; rw [valuationBoundIdentity_16 hc' ht]; exact le_sup_right
  rw [supEqLeftPosEq hon (not_le.1 hs), supEqLeftPosEq existsBoundOfContinuousOn (not_le.1 ht)]
  rcases ofApplyIdentity_22 l (not_le.1 hs) with e | ⟨p, hp, e⟩
  · right; rw [e]; exact le_top
  rcases ofApplyIdentity_22 l' (not_le.1 ht) with e' | ⟨q, hq, e'⟩
  · left; rw [e']; exact le_top
  rw [e, e']
  exact hS.total (hLogBound_44 p hp) (hSMembership_5 q hq)

theorem matrixEqIoc {K : Type} [Field K] (A : GaussianGeometry K) {I : Finset MixedAlphabetIndex} {S : Set (SamplePartition MixedAlphabetIndex)}
    (hS : IsChain (· ≤ ·) S) {l l' : List (SamplePartition MixedAlphabetIndex × ℝ)} (h : ValuationCondition I l) (h' : ValuationCondition I l')
    (hLogBound_44 : ∀ p ∈ l, p.1 ∈ S) (hSMembership_5 : ∀ p ∈ l', p.1 ∈ S) :
    conePairing (A.F (of_applyInProof l)) (A.F (of_applyInProof l')) = ∫ r in Ioc 0 (partitionEntropy I (coordinatePartition I)), sumInProof_13 I l r * sumInProof_13 I l' r := by
  rw [A.matrixIdentity_249 (ofApply_7 hS h h' hLogBound_44 hSMembership_5),
    valuationBoundEqIoc (ofApply_6 h).1 (ofApply_6 h).2 (ofApply_6 h').1 (ofApply_6 h').2 (ofApplyLeValuationBound h)]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  rw [sSupEqSum h hr.1, sSupEqSum h' hr.1]

theorem matrixEqPow {X : Type*} [MetricSpace X] [RadialMetricAction X] (p : X) : conePairing p p = radius p ^ 2 := by
  simp only [conePairing, dist_self]; ring

theorem matrixEqZero_128 {X : Type*} [MetricSpace X] [RadialMetricAction X] (p : X) : conePairing p 0 = 0 := by
  simp only [conePairing, radius, dist_self]; ring

theorem xEqY {X : Type*} [MetricSpace X] [RadialMetricAction X] {p q : X} (h₁ : conePairing p p = conePairing p q)
    (h₂ : conePairing q q = conePairing p q) : p = q := by
  have e : dist p q ^ 2 = conePairing p p + conePairing q q - 2 * conePairing p q := by
    rw [matrixEqPow, matrixEqPow]; simp only [conePairing]; ring
  rw [h₁, h₂] at e
  have : dist p q = 0 := by nlinarith [dist_nonneg (x := p) (y := q)]
  exact dist_eq_zero.1 this

end ArtinLSeries.ShiftedCoefficientFamilies.IsChainSetIntegralCongrFunTheory
