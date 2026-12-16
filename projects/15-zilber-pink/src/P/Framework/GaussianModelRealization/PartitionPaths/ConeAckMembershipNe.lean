module
public import P.Framework.GaussianModelRealization.PartitionPaths.PfPe
public import P.Framework.GaussianModelRealization.PartitionPaths.YLeValuationBound

@[expose] public section

open Set
noncomputable section
namespace ArithmeticProofFramework.RenamingLeBotIffTheory
open PartitionPath
set_option linter.unusedSectionVars false
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I I' D : Finset N} {x x' y y' : PartitionPath N} {Y Y' : SamplePartition N}

def coneAckMembershipNe (I : Finset N) (x : PartitionPath N) (t : ℝ) : ℝ := partitionEntropy I (x.restrict I t)

theorem sSupIdentity_7 (x : PartitionPath N) (I : Finset N) : x.entropyQuantile I = sSupInProof_3 (coneAckMembershipNe I x) := rfl

theorem valuationBound_32 (h : x.IsFiltrationOn I) : AntiAntitoneIocPfData (partitionEntropy I (coordinatePartition I)) (coneAckMembershipNe I x) where
  anti _ _ hst := quotientSoundLe I (monotoneInProof_16 h hst)
  left t := by
    obtain ⟨ε, hε, hs⟩ := h.left t
    exact ⟨ε, hε, fun s hs' => by simp only [coneAckMembershipNe, PartitionPath.restrict, hs s hs']⟩
  low :=
    let ⟨a, ha⟩ := h.low
    ⟨a, fun t ht => by simp [coneAckMembershipNe, PartitionPath.restrict, le_bot_iff.1 ((h.mono ht).trans ha.le)]⟩
  high :=
    let ⟨b, hb⟩ := h.high
    ⟨b, fun t ht => by simp [coneAckMembershipNe, PartitionPath.restrict, top_le_iff.1 (hb.ge.trans (h.mono ht)), topEqZero_2]⟩

theorem valuationBoundIdentity_17 {u v : ℝ → ℝ} (h : ∀ r ∈ Ioc 0 (partitionEntropy I (coordinatePartition I)), u r = v r) :
    ∫ r in (0 : ℝ)..partitionEntropy I (coordinatePartition I), u r = ∫ r in (0 : ℝ)..partitionEntropy I (coordinatePartition I), v r := by
  simp only [intervalIntegral.integral_of_le (valueNonneg_43 I (coordinatePartition I))]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r hr => h r hr

section CoeffCondition
variable {r : ℝ}

theorem evalIffEqMul_4 (x : PartitionPath N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) : (x.dilate ξ).entropyQuantile I r = ξ * x.entropyQuantile I r :=
  by
  open Pointwise in
  have e : {t | r ≤ partitionEntropy I ((x.dilate ξ).restrict I t)} = ξ • {t | r ≤ partitionEntropy I (x.restrict I t)} := by
    ext t
    simp [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', PartitionPath.restrict, PartitionPath.dilate, div_eq_inv_mul]
  show sSup {t | r ≤ partitionEntropy I ((x.dilate ξ).restrict I t)} = ξ * sSup {t | r ≤ partitionEntropy I (x.restrict I t)}
  open Pointwise in rw [e, Real.sSup_smul_of_nonneg hξ.le, smul_eq_mul]

theorem liftEqAdd (h : x.IsFiltrationOn I) (ϱ : ℝ) (hr : r ∈ Ioc 0 (partitionEntropy I (coordinatePartition I))) :
    (x.lift ϱ I).entropyQuantile I r = ϱ + x.entropyQuantile I r := by
  rw [sSupIdentity_7, sSupIdentity_7]
  refine sSupEqA fun t => ?_
  show r ≤ partitionEntropy I ((x.lift ϱ I).restrict I t) ↔ _
  rw [liftEqSub]
  exact ((valuationBound_32 h).sSupIff hr (t - ϱ)).symm.trans sub_le_iff_le_add'

theorem aIdentity_64 {a : ℝ} (h : ∀ t, x.restrict I t = if t ≤ a then coordinatePartition I else ⊤)
    (hr : r ∈ Ioc 0 (partitionEntropy I (coordinatePartition I))) : x.entropyQuantile I r = a := by
  rw [sSupIdentity_7]
  refine sSupEqA fun t => ?_
  simp only [coneAckMembershipNe, h]
  split_ifs with ht <;> simp [ht, topEqZero_2, hr.1, hr.2]

theorem iffOfTrueZeroLeOneLe (h : Y.IsSupportedOn I) (hr : r ∈ Ioc 0 (partitionEntropy I (coordinatePartition I))) :
    (F Y).entropyQuantile I r = if r ≤ partitionEntropy I Y then 1 else 0 := by
  rw [sSupIdentity_7]
  refine sSupEqA fun t => ?_
  simp only [coneAckMembershipNe, valuationBoundIdentity_11 h]
  split_ifs <;> (try rw [topEqZero_2]) <;> constructor <;> intro <;> linarith [hr.1, hr.2]

theorem moveIdentity_20 {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) : (x.move g).entropyQuantile I = x.entropyQuantile I := by
  funext r
  simp only [PartitionPath.entropyQuantile, moveIdentity_23 hg, (hg.moveIdentity_11 (subringInProof_69 x I _)).2]

end CoeffCondition

theorem aevalIffEqZero_2 (x : PartitionPath N) : entropyProfilePairing I x PartitionPath.zero = 0 := by
  have hz : ∀ r ∈ Ioc 0 (partitionEntropy I (coordinatePartition I)), x.entropyQuantile I r * (PartitionPath.zero : PartitionPath N).entropyQuantile I r = 0 :=
    fun r hr => by rw [aIdentity_64 (a := 0) aevalIffEqValuationBound hr, mul_zero]
  show ∫ r in (0 : ℝ)..partitionEntropy I (coordinatePartition I), x.entropyQuantile I r * (PartitionPath.zero : PartitionPath N).entropyQuantile I r = 0
  rw [valuationBoundIdentity_17 hz]
  simp

theorem subringIocEq (h : Y.IsSupportedOn I) (le : Y ≤ Y') : entropyProfilePairing I (F Y) (F Y') = partitionEntropy I Y' := by
  have h' : Y'.IsSupportedOn I := le_trans h le
  have hc : partitionEntropy I Y' ≤ partitionEntropy I Y := quotientSoundLe I le
  have key : ∀ r ∈ Ioc 0 (partitionEntropy I (coordinatePartition I)),
      (F Y).entropyQuantile I r * (F Y').entropyQuantile I r = (Iic (partitionEntropy I Y')).indicator 1 r := fun r hr => by
    rw [iffOfTrueZeroLeOneLe h hr, iffOfTrueZeroLeOneLe h' hr, indicator_apply]
    split_ifs <;> simp_all <;> linarith
  show ∫ r in (0 : ℝ)..partitionEntropy I (coordinatePartition I), (F Y).entropyQuantile I r * (F Y').entropyQuantile I r = _
  rw [valuationBoundIdentity_17 key, intervalIntegral.integral_of_le (valueNonneg_43 _ _),
    MeasureTheory.integral_indicator_one measurableSet_Iic,
    MeasureTheory.measureReal_restrict_apply measurableSet_Iic, Iic_inter_Ioc_of_le (hc.trans (quotientSoundLe I h)),
    Real.volume_real_Ioc_of_le (valueNonneg_43 _ _), sub_zero]

theorem unionEqAdd_6 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') (t : ℝ) :
    coneAckMembershipNe (I ∪ I') (x.add x') t = coneAckMembershipNe I x t + coneAckMembershipNe I' x' t := by
  simp only [coneAckMembershipNe, unionIdentity_6 h h' hd, unionEqAdd_2 hd (subringInProof_69 _ _ _) (subringInProof_69 _ _ _)]

theorem unionEqAdd_3 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') :
    entropyProfilePairing (I ∪ I') (x.add x') (x.add x') = entropyProfilePairing I x x + entropyProfilePairing I' x' x' :=
  (valuationBound_32 h).sSupIdentity_6 (valuationBound_32 h') (valuationBound_32 (h.add h' hd)) (unionEqAdd_6 h h' hd)

theorem iteEqLeftIteEqRightLe (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) (hd : Disjoint I D) (hc : OnCommonChain (I ∪ D) x x')
    (hD : partitionEntropy D (coordinatePartition D) ≠ 0) {s t : ℝ} (hs : s ≤ 0) (ht : ¬t ≤ 0) : x.restrict I s ≤ x'.restrict I t := by
  have hxs : x.restrict (I ∪ D) s = x.restrict I s ⊓ coordinatePartition D := by simp [unionEqAevalIff h hd, aevalIffEqValuationBound, hs]
  have hxt : x'.restrict (I ∪ D) t = x'.restrict I t := by simp [unionEqAevalIff h' hd, aevalIffEqValuationBound, ht]
  rcases hc.2.2 s t with hle | hle <;> rw [hxs, hxt] at hle
  · exact yLeZ (subringInProof_69 _ _ _) (subringInProof_69 _ _ _) hd hle
  ·
    have hIE : coordinatePartition I ≤ coordinatePartition D := le_trans (le_trans (subringInProof_69 x' I t) hle) inf_le_right
    have e := unionEqAdd_2 hd (Y := coordinatePartition I) (Y' := coordinatePartition D) le_rfl le_rfl
    rw [inf_eq_left.2 hIE, disjointSdiffLeTopEq Finset.subset_union_left (Y := coordinatePartition I) le_rfl] at e
    exact absurd (by linarith) hD

theorem moreInProof (h : OnCommonChain I x x') : OnCommonChain I x' x := by
  exact ⟨h.2.1, h.1, fun s t => (h.2.2 t s).symm⟩

theorem unionIdentity_13 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) (hd : Disjoint I D) (hc : OnCommonChain (I ∪ D) x x') :
    entropyProfilePairing (I ∪ D) x x' = entropyProfilePairing I x x' := by
  have subfieldInProof_4 : 0 ≤ partitionEntropy D (coordinatePartition D) := valueNonneg_43 _ _
  have hf : ∀ s, coneAckMembershipNe D PartitionPath.zero s = if s ≤ 0 then partitionEntropy D (coordinatePartition D) else 0 := fun s => by
    split_ifs with hs <;> simp [coneAckMembershipNe, aevalIffEqValuationBound, hs, topEqZero_2]
  have hg : ∀ y : PartitionPath N, y.IsFiltrationOn I → ∀ s, coneAckMembershipNe (I ∪ D) y s = coneAckMembershipNe I y s + coneAckMembershipNe D PartitionPath.zero s :=
    fun y hy s => by
    simp only [coneAckMembershipNe, unionEqAevalIff hy hd, unionEqAdd_2 hd (subringInProof_69 _ _ _) (subringInProof_69 _ _ _)]
  have hzzImpl := aevalIffEqZero_2 (I := D) (PartitionPath.zero : PartitionPath N)
  simp only [PartitionPath.entropyProfilePairing, sSupIdentity_7] at hzzImpl ⊢
  have hz := valuationBound_32 (x := PartitionPath.zero) (I := D) aevalIff_6
  rw [AntiAntitoneIocPfData.sSupIdentity_5 (valuationBound_32 h) (valuationBound_32 h') hz hz (valuationBound_32 (h.elimConditionMonoFinite Finset.subset_union_left))
    (valuationBound_32 (h'.elimConditionMonoFinite Finset.subset_union_left)) ?_, hzzImpl, add_zero]
  intro s t
  rw [hg x h, hg x' h', hf, hf]
  rcases eq_or_ne (partitionEntropy D (coordinatePartition D)) 0 with hF | hF
  · simp [hF]
  by_cases hs : s ≤ 0 <;> by_cases ht : t ≤ 0 <;> simp only [hs, ht, ↓reduceIte, coneAckMembershipNe, min_def] <;>
    split_ifs <;> first
    | linarith
    | linarith [quotientSoundLe I (iteEqLeftIteEqRightLe h h' hd hc hF hs ht)]
    | linarith [quotientSoundLe I (iteEqLeftIteEqRightLe h' h hd (moreInProof hc) hF ht hs)]

theorem unionSdiffOfSubsetUnionIdentityEq (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) (le : I ⊆ I') (hc : OnCommonChain I' x x') :
    entropyProfilePairing I' x x' = entropyProfilePairing I x x' := by
  rw [← Finset.union_sdiff_of_subset le] at hc ⊢
  exact unionIdentity_13 h h' Finset.disjoint_sdiff hc

theorem leTotalImp (h : x.IsFiltrationOn I) : OnCommonChain I x x := by
  exact ⟨h, h, fun s t => (le_total s t).imp (monotoneInProof_16 h ·) (monotoneInProof_16 h ·)⟩

theorem xEqAevalIff (h : x.IsFiltrationOn I) (h₀ : entropyProfilePairing I x x = 0) : x = PartitionPath.zero := by
  obtain ⟨hp, hn⟩ := (valuationBound_32 h).intervalIntegralIntegralOfLeLe h₀
  funext t
  by_cases ht : t ≤ 0
  · have e : coordinatePartition I = x.restrict I t := yIdentity_13 le_rfl (subringInProof_69 x I t) (hn t ht).ge
    rw [h.neg t ht, ← e, valuationBoundEqBot]
    simp [PartitionPath.zero, PartitionPath.F, ht]
  · have ht' : 0 < t := not_le.1 ht
    rw [← supEqLeftPosEq h ht', yIdentity_13 (subringInProof_69 x I t) le_top (by rw [topEqZero_2]; exact (hp t ht').le)]
    simp [PartitionPath.zero, PartitionPath.F, ht]

end ArithmeticProofFramework.RenamingLeBotIffTheory
