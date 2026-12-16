module
public import P.Framework.GaussianModelRealization.PartitionPaths.BlockCopies
import P.Framework.GaussianModelRealization.PartitionPaths.ConeAckMembershipNe
import P.Framework.GaussianModelRealization.PartitionPaths.PartitionPathsAndColumnAxioms

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

namespace PartitionPath
open RenamingLeBotIffTheory
variable {I I' : Finset N} {x x' y : PartitionPath N}

private lemma valuationBoundEqOne_2 {r : ℝ} (hr : r ∈ Set.Ioc 0 (partitionEntropy I (coordinatePartition I))) : (F (coordinatePartition I)).entropyQuantile I r = 1 := by
  rw [iffOfTrueZeroLeOneLe le_rfl hr]; simp [hr.2]

private lemma renameEqTotalDegree {r : ℝ} (hr : r ∈ Set.Ioc 0 (partitionEntropy I (coordinatePartition I))) : (zero : PartitionPath N).entropyQuantile I r = 0 := by
  rw [zero, iffOfTrueZeroLeOneLe le_top hr, topEqZero_2]; simp [not_le.2 hr.1]

private lemma submoduleConditionIdentity_3 {r : ℝ} (hr : r ∈ Set.Ioc 0 (partitionEntropy I (coordinatePartition I))) : (negativeStep ⊤ I).entropyQuantile I r = -1 := by
  have e := liftEqAdd (submoduleCondition_2 (I := I) le_top) 1 hr
  rw [submoduleConditionEqAevalIff, renameEqTotalDegree hr] at e
  linarith

private lemma valueNonneg_53 (I : Finset N) (x : PartitionPath N) : 0 ≤ entropyProfilePairing I x x :=
  intervalIntegral.integral_nonneg (valueNonneg_43 _ _) fun _ _ => mul_self_nonneg _

theorem OnCommonChain.symm (h : OnCommonChain I x x') : OnCommonChain I x' x := moreInProof h

theorem IsFiltrationOn.evalIff_13 (h : x.IsFiltrationOn I) {ξ finiteIndexInProof : ℝ} (hξ : 0 < ξ) (hAevalIffEval : 0 < finiteIndexInProof) :
    OnCommonChain I (x.dilate ξ) (x.dilate finiteIndexInProof) :=
  ⟨h.evalIff hξ, h.evalIff hAevalIffEval, fun s t =>
    (le_total (s / ξ) (t / finiteIndexInProof)).imp (fun e => monotoneInProof_16 h e) fun e => monotoneInProof_16 h e⟩

theorem IsFiltrationOn.aevalIff_18 (h : x.IsFiltrationOn I) : OnCommonChain I x zero :=
  ⟨h, aevalIff_6, fun s t => by rw [aevalIffEqValuationBound]; exact yLeValuationBound (subringInProof_69 x I s) _⟩

theorem OnCommonChain.lift' (h : OnCommonChain I x x') {ϱ realInProof_38 : ℝ} (hLamBound_3 : 0 ≤ ϱ) (hValueNonneg_57 : 0 ≤ realInProof_38) :
    OnCommonChain I (x.lift ϱ I) (x'.lift realInProof_38 I) :=
  ⟨h.1.lift hLamBound_3, h.2.1.lift hValueNonneg_57, fun s t => by rw [liftEqSub, liftEqSub]; exact h.2.2 _ _⟩

theorem IsFiltrationOn.liftValuationBound (h : x.IsFiltrationOn I) {ϱ realInProof_38 : ℝ} (hLamBound_3 : 0 ≤ ϱ) (hValueNonneg_57 : 0 ≤ realInProof_38) :
    OnCommonChain I (x.lift ϱ I) (x.lift realInProof_38 I) ∧ OnCommonChain I (x.lift ϱ I) (F (coordinatePartition I)) ∧
      OnCommonChain I x (negativeStep ⊤ I) :=
  ⟨leTotalImp h |>.lift' hLamBound_3 hValueNonneg_57,
    ⟨h.lift hLamBound_3, zeroLeOneMove le_rfl, fun s t => by rw [valuationBoundIdentity_24]; exact yLeValuationBound (subringInProof_69 _ I s) _⟩,
    ⟨h, submoduleCondition_2 le_top, fun s t => by rw [submoduleConditionEqValuationBound]; exact yLeValuationBound (subringInProof_69 x I s) _⟩⟩

theorem OnCommonChain.lift (h : OnCommonChain I x x') {ϱ : ℝ} (hLamBound_3 : 0 ≤ ϱ) :
    OnCommonChain I (x.lift ϱ I) (x'.lift ϱ I) ∧ entropyProfileDist I (x.lift ϱ I) (x'.lift ϱ I) = entropyProfileDist I x x' := by
  refine ⟨h.lift' hLamBound_3 hLamBound_3, ?_⟩
  unfold entropyProfileDist
  rw [valuationBoundIdentity_17 fun r hr => by rw [liftEqAdd h.1 ϱ hr, liftEqAdd h.2.1 ϱ hr, add_sub_add_left_eq_sub]]

theorem valuationBoundIdentity_40 (x x' : PartitionPath N) {ξ finiteIndexInProof : ℝ} (hξ : 0 < ξ) (hAevalIffEval : 0 < finiteIndexInProof) :
    entropyProfilePairing I (x.dilate ξ) (x'.dilate finiteIndexInProof) = ξ * finiteIndexInProof * entropyProfilePairing I x x' := by
  simp only [entropyProfilePairing, evalIffEqMul_4 _ hξ, evalIffEqMul_4 _ hAevalIffEval, ← intervalIntegral.integral_const_mul]
  congr 1; ext r; ring

theorem OnCommonChain.evalIff (h : OnCommonChain I x x') {ξ finiteIndexInProof : ℝ} (hξ : 0 < ξ) (hAevalIffEval : 0 < finiteIndexInProof) :
    OnCommonChain I (x.dilate ξ) (x'.dilate finiteIndexInProof) ∧ entropyProfilePairing I (x.dilate ξ) (x'.dilate finiteIndexInProof) = ξ * finiteIndexInProof * entropyProfilePairing I x x' :=
  ⟨⟨h.1.evalIff hξ, h.2.1.evalIff hAevalIffEval, fun s t => h.2.2 (s / ξ) (t / finiteIndexInProof)⟩, valuationBoundIdentity_40 x x' hξ hAevalIffEval⟩

theorem valuationBoundIdentity_5 {Y Y' : SamplePartition N} (h : Y.IsSupportedOn I) (le : Y ≤ Y') :
    OnCommonChain I (F Y) (F Y') ∧ entropyProfilePairing I (F Y) (F Y') = partitionEntropy I Y' := by
  have h' : Y'.IsSupportedOn I := le_trans h le
  refine ⟨⟨zeroLeOneMove h, zeroLeOneMove h', fun s t => ?_⟩, subringIocEq h le⟩
  rw [valuationBoundIdentity_11 h, valuationBoundIdentity_11 h']
  split_ifs <;> first
    | exact Or.inl le_rfl | exact Or.inl le | exact Or.inl h | exact Or.inl h' | exact Or.inl le_top
    | exact Or.inr h | exact Or.inr h' | exact Or.inr le_top

theorem valuationBoundIdentity_38 (h : OnCommonChain I x x') (h' : OnCommonChain I' x x') : entropyProfilePairing I x x' = entropyProfilePairing I' x x' := by
  have hx := h.1.aevalIdentity_24 h'.1
  have hx' := h.2.1.aevalIdentity_24 h'.2.1
  rw [unionSdiffOfSubsetUnionIdentityEq hx hx' Finset.inter_subset_left h, unionSdiffOfSubsetUnionIdentityEq hx hx' Finset.inter_subset_right h']

theorem valuationBoundIdentity_4 (I : Finset N) (x x' : PartitionPath N) : entropyProfilePairing I x x' = entropyProfilePairing I x' x := by
  simp only [entropyProfilePairing]; congr 1; ext r; ring

private lemma valuationBoundIdentity_43 (I : Finset N) (x x' : PartitionPath N) :
    entropyProfilePairing I x x' = ∫ r in (0 : ℝ)..partitionEntropy I (coordinatePartition I), sSupInProof_3 (coneAckMembershipNe I x) r * sSupInProof_3 (coneAckMembershipNe I x') r := by
  simp only [entropyProfilePairing, sSupIdentity_7]

theorem valuationBoundIdentity_2 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) :
    entropyProfileDist I x x' ^ 2 = entropyProfilePairing I x x + entropyProfilePairing I x' x' - 2 * entropyProfilePairing I x x' := by
  rw [entropyProfileDist, Real.sq_sqrt (intervalIntegral.integral_nonneg (valueNonneg_43 _ _) fun _ _ => sq_nonneg _)]
  simp only [valuationBoundIdentity_43, sSupIdentity_7]
  have := (valuationBound_32 h).sSupIdentity (valuationBound_32 h') 1
  simp only [one_mul, one_pow, mul_one] at this
  rw [this]

theorem valuationBoundBound_3 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) :
    entropyProfilePairing I x x' ^ 2 ≤ entropyProfilePairing I x x * entropyProfilePairing I x' x' := by
  simp only [valuationBoundIdentity_43]; exact (valuationBound_32 h).sSupBound_8 (valuationBound_32 h')

set_option linter.unusedVariables false in
theorem valuationBoundIdentity_12 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) {ϱ : ℝ} (hLamBound_3 : 0 ≤ ϱ) :
    entropyProfilePairing I (x.lift ϱ I) x' = ϱ * entropyProfilePairing I (F (coordinatePartition I)) x' + entropyProfilePairing I x x' := by
  have e : entropyProfilePairing I (x.lift ϱ I) x' = ∫ r in (0 : ℝ)..partitionEntropy I (coordinatePartition I),
      (ϱ * ((F (coordinatePartition I)).entropyQuantile I r * x'.entropyQuantile I r) + x.entropyQuantile I r * x'.entropyQuantile I r) := by
    unfold entropyProfilePairing
    exact valuationBoundIdentity_17 fun r hr => by rw [liftEqAdd h ϱ hr, valuationBoundEqOne_2 hr]; ring
  have i₁ := (valuationBound_32 (zeroLeOneMove (I := I) le_rfl)).intervalIntegrableGtSSup (valuationBound_32 h')
  have i₂ := (valuationBound_32 h).intervalIntegrableGtSSup (valuationBound_32 h')
  simp only [← sSupIdentity_7] at i₁ i₂
  rw [e, intervalIntegral.integral_add (i₁.const_mul ϱ) i₂, intervalIntegral.integral_const_mul]
  rfl

set_option linter.unusedVariables false in
theorem valuationBoundIdentity_18 (h : x.IsFiltrationOn I) : entropyProfilePairing I (negativeStep ⊤ I) x = -entropyProfilePairing I (F (coordinatePartition I)) x := by
  unfold entropyProfilePairing
  rw [← intervalIntegral.integral_neg]
  exact valuationBoundIdentity_17 fun r hr => by rw [submoduleConditionIdentity_3 hr, valuationBoundEqOne_2 hr]; ring

open Classical in
def norm (x : PartitionPath N) : ℝ := if h : x.IsFinitelySupportedFiltration then √(entropyProfilePairing h.choose x x) else 0

theorem normNonneg (x : PartitionPath N) : 0 ≤ x.norm := by
  unfold norm
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]

theorem IsFiltrationOn.normEqValuationBound (h : x.IsFiltrationOn I) : x.norm ^ 2 = entropyProfilePairing I x x := by
  have hp : x.IsFinitelySupportedFiltration := ⟨I, h⟩
  simp only [norm, hp, ↓reduceDIte]
  rw [Real.sq_sqrt (valueNonneg_53 _ _)]
  exact valuationBoundIdentity_38 (leTotalImp hp.choose_spec) (leTotalImp h)

private lemma normEqB {b : ℝ} (hb : 0 ≤ b) (e : x.norm ^ 2 = b ^ 2) : x.norm = b := by
  rw [← Real.sqrt_sq (normNonneg x), e, Real.sqrt_sq hb]

theorem aevalIffEqZero : (zero : PartitionPath N).norm = 0 :=
  normEqB le_rfl <| by rw [(aevalIff_6 (I := (∅ : Finset N))).normEqValuationBound, aevalIffEqZero_2]; ring

theorem IsFinitelySupportedFiltration.normIff_4 (h : x.IsFinitelySupportedFiltration) : x.norm = 0 ↔ x = zero := by
  obtain ⟨I, hI⟩ := h
  refine ⟨fun h0 => xEqAevalIff hI ?_, fun e => e ▸ aevalIffEqZero⟩
  rw [← hI.normEqValuationBound, h0]; ring

theorem IsFinitelySupportedFiltration.evalIffEqNorm (h : x.IsFinitelySupportedFiltration) {ξ : ℝ} (hξ : 0 < ξ) : (x.dilate ξ).norm = ξ * x.norm := by
  obtain ⟨I, hI⟩ := h
  refine normEqB (mul_nonneg hξ.le (normNonneg _)) ?_
  rw [(hI.evalIff hξ).normEqValuationBound, valuationBoundIdentity_40 _ _ hξ hξ, mul_pow, hI.normEqValuationBound]; ring

theorem IsFinitelySupportedFiltration.moveEqNorm (h : x.IsFinitelySupportedFiltration) {g : Equiv.Perm (SampleSpace N)} (hg : IsRenaming g) : (x.move g).norm = x.norm := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, hJImpl⟩ := hg
  have hK := hJImpl.mono (Finset.subset_union_right (s₁ := I))
  have hx := hI.elimConditionMonoFinite (Finset.subset_union_left (s₂ := J))
  refine normEqB (normNonneg _) ?_
  rw [(hx.move hK.valuationBoundIdentity.1 hK.valuationBoundIdentity.2).normEqValuationBound, hx.normEqValuationBound]
  simp only [entropyProfilePairing, moveIdentity_20 hK]

theorem normIdentity_10 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') :
    (x.add x').norm ^ 2 = x.norm ^ 2 + x'.norm ^ 2 := by
  rw [(h.add h' hd).normEqValuationBound, unionEqAdd_3 h h' hd, h.normEqValuationBound, h'.normEqValuationBound]

theorem IsFiltrationOn.valuationBoundEqNorm_2 (h : x.IsFiltrationOn I) {ξ finiteIndexInProof : ℝ} (hξ : 0 < ξ) (hAevalIffEval : 0 < finiteIndexInProof) :
    entropyProfileDist I (x.dilate ξ) (x.dilate finiteIndexInProof) = |ξ - finiteIndexInProof| * x.norm := by
  have e : entropyProfileDist I (x.dilate ξ) (x.dilate finiteIndexInProof) = √((ξ - finiteIndexInProof) ^ 2 * entropyProfilePairing I x x) := by
    simp only [entropyProfileDist, entropyProfilePairing, evalIffEqMul_4 _ hξ, evalIffEqMul_4 _ hAevalIffEval, ← intervalIntegral.integral_const_mul]
    congr 2; ext r; ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, ← h.normEqValuationBound, Real.sqrt_sq (normNonneg _)]

theorem IsFiltrationOn.valuationBoundEqNorm (h : x.IsFiltrationOn I) : entropyProfileDist I x zero = x.norm := by
  rw [← Real.sqrt_sq (normNonneg x), h.normEqValuationBound, entropyProfileDist, entropyProfilePairing]
  congr 1
  exact valuationBoundIdentity_17 fun r hr => by rw [renameEqTotalDegree hr]; ring

theorem normIdentity_21 {J : Type} (s : Finset J) (x : J → PartitionPath N) (A : J → Finset N)
    (h : ∀ j ∈ s, (x j).IsFiltrationOn (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (mprInProof s x).norm ^ 2 = ∑ j ∈ s, (x j).norm ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [emptyEqAevalIff, aevalIffEqZero]; simp
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, (x i).IsFiltrationOn (A i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hds : (s : Set J).PairwiseDisjoint A := hd.subset (by simp)
    have hdj : Disjoint (A j) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2 fun i hi =>
      hd (by simp) (by simp [hi]) fun e => hj (e ▸ hi)
    rw [insertIdentity, normIdentity_10 (h j (Finset.mem_insert_self _ _)) (biUnionInProof s x A hs hds) hdj, ih hs hds,
      Finset.sum_insert hj]
end PartitionPath

open PartitionPath in
theorem BlockCopies.normEqOfFn {m : ℕ} (c : BlockCopies m) {x : Fin m → PartitionPath MixedAlphabetIndex}
    (h : ∀ j, (x j).IsFiltrationOn (c.I j)) :
    (c.pow x).norm = (PartitionPath.listSum (List.ofFn x)).norm := by
  classical
  have hm : ∀ j k, ((x j).move (c.g j k).1).IsFiltrationOn (c.I' j k) := fun j k => (h j).move (c.move_coordinatePartition j k) (c.move_outsidePartition j k)
  have hB : ∀ j, (mprInProof Finset.univ fun k => (x j).move (c.g j k).1).IsFiltrationOn (Finset.univ.biUnion (c.I' j)) := fun j =>
    biUnionInProof _ _ _ (fun k _ => hm j k) fun k _ k' _ hk => c.pairwise_disjoint_copies fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have hq : ∀ j, (0 : ℝ) < 1 / √(c.q j) := fun j => by have := c.pos j; positivity
  refine normEqB (normNonneg _) ?_
  simp only [BlockCopies.pow, ofFnEqUniv]
  rw [normIdentity_21 _ _ _ (fun j _ => (hB j).evalIff (hq j)) fun j _ j' _ hj =>
      (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2 fun k' _ =>
        c.pairwise_disjoint_copies fun e => hj (Sigma.mk.inj_iff.1 e).1,
    normIdentity_21 _ _ c.I (fun j _ => h j) fun j _ j' _ hj => c.pairwise_disjoint_blocks hj]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hq0Impl : (c.q j : ℝ) ≠ 0 := by exact_mod_cast (c.pos j).ne'
  rw [IsFinitelySupportedFiltration.evalIffEqNorm ⟨_, hB j⟩ (hq j), mul_pow, normIdentity_21 _ _ _ (fun k _ => hm j k)
      fun k _ k' _ hk => c.pairwise_disjoint_copies fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)]
  simp only [IsFinitelySupportedFiltration.moveEqNorm ⟨_, h j⟩ (c.g _ _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

open PartitionPath in
theorem PosMoveAddData.matrixEqNorm (W : PosMoveAddData) {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : (W.matrixInProof_44 x).norm = x.norm := by
  obtain ⟨I, hI⟩ := h
  have hcp : ∀ c, (x.mvPolynomialIffAeval_2 c).norm = x.norm := fun c => by
    obtain ⟨g, -, -, hg⟩ := moveIdentity_5 c I
    rw [hg x hI]; exact IsFinitelySupportedFiltration.moveEqNorm ⟨I, hI⟩ g.2
  refine normEqB (normNonneg _) ?_
  rw [PosMoveAddData.matrixInProof_44, normIdentity_21 _ _ (fun c => I.image (MixedAlphabetIndex.supIdentity c)) (fun c hc => (hI.mvPolynomialIffAeval_2 c).evalIff (W.pos c hc))
    fun c _ c' _ hcc => Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
      exact hcc (MixedAlphabetIndex.supIdentityIff e).1.symm]
  calc ∑ c ∈ W.s, ((x.mvPolynomialIffAeval_2 c).dilate (W.w c)).norm ^ 2 = ∑ c ∈ W.s, W.w c ^ 2 * x.norm ^ 2 :=
        Finset.sum_congr rfl fun c hc => by rw [IsFinitelySupportedFiltration.evalIffEqNorm ⟨_, hI.mvPolynomialIffAeval_2 c⟩ (W.pos c hc), mul_pow, hcp]
    _ = x.norm ^ 2 := by rw [← Finset.sum_mul, W.sq, one_mul]
end ArithmeticProofFramework
