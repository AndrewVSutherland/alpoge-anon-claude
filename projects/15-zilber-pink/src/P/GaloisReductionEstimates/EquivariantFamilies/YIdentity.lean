module
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.Renaming
public import P.WittLinearExtension.DenseCores.Core
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable {K : Type} [Field K] (W : GaussianGeometry K)

theorem distLeMul_3 {Γ : Type} [Fintype Γ] {Z Z' : MixedSampleSpace → Γ} (h : Loc Z) (h' : Loc Z') {τ T : ℝ}
    (hτ : eventProbability (fun ω => Z ω ≠ Z' ω) ≤ τ) (hτ2 : τ ≤ 1 / 2) (hT : Real.log (Fintype.card Γ) ≤ T) :
    dist (entropyFiltration W Z) (entropyFiltration W Z') ≤ 2 * binEntropyBound τ T := by
  set valuationLtOne_3 := eventProbability (fun ω => Z ω ≠ Z' ω) with hpe
  have hMeasureRealNonnegIdentity : 0 ≤ valuationLtOne_3 := by simp only [hpe, eventProbability]; exact MeasureTheory.measureReal_nonneg
  have inlInProof_57 : 0 ≤ τ := hMeasureRealNonnegIdentity.trans hτ
  have hcard : ∀ Y : MixedSampleSpace → Γ, (Set.range Y).ncard ≤ Fintype.card Γ := fun Y =>
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  have h1 := subLeBinEntropy h h' (hcard Z)
  have h2 := subLeBinEntropy h' h (hcard Z')
  have hsym : eventProbability (fun ω => Z' ω ≠ Z ω) = valuationLtOne_3 := by simp only [hpe, ne_comm]
  have pairInProof_27 : H (pairVariables Z' Z) = H (pairVariables Z Z') := by
    apply le_antisymm
    · exact logIdentityCardBoundLe (h.evalEqZero h') fun ω ω' e => by
        simp only [Prod.ext_iff] at e ⊢; exact ⟨e.2, e.1⟩
    · exact logIdentityCardBoundLe (h'.evalEqZero h) fun ω ω' e => by
        simp only [Prod.ext_iff] at e ⊢; exact ⟨e.2, e.1⟩
  have submoduleDep_17 : Real.binEntropy valuationLtOne_3 ≤ Real.binEntropy τ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hMeasureRealNonnegIdentity, by linarith⟩ ⟨inlInProof_57, by linarith⟩ hτ
  have differentiableOnEqExp : valuationLtOne_3 * Real.log (Fintype.card Γ) ≤ τ * T :=
    mul_le_mul hτ hT (Real.log_natCast_nonneg _) inlInProof_57
  have hA : H (pairVariables Z Z') - H Z' ≤ Real.binEntropy τ + τ * T := by linarith
  have hB : H (pairVariables Z Z') - H Z ≤ Real.binEntropy τ + τ * T := by
    rw [← pairInProof_27]; rw [hsym] at h2; linarith
  calc dist (entropyFiltration W Z) (entropyFiltration W Z') ≤ √(H (pairVariables Z Z') - H Z') + √(H (pairVariables Z Z') - H Z) := dist_entropyFiltration_le_sqrt_condEntropy_add h h'
    _ ≤ binEntropyBound τ T + binEntropyBound τ T := add_le_add (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
    _ = 2 * binEntropyBound τ T := by ring

section Box

variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type}

theorem spanIdentity_3 (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • boxSum s u = boxSum s fun i => c • u i := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, RadialMetricAction.boxIdentity, ih]

theorem spanIdentity_47 [DecidableEq σ] (s : Finset σ) (u : σ → X) {j : σ} (hj : j ∈ s)
    (h0 : ∀ i ∈ s, i ≠ j → u i = 0) : boxSum s u = u j := by
  unfold boxSum
  have key : ∀ l : List σ, l.Nodup → (∀ i ∈ l, i ≠ j → u i = 0) →
      List.foldr (· ⊞₂ ·) 0 (l.map u) = if j ∈ l then u j else 0 := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a l ih =>
      intro hnd hz
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2 fun i hi hij => hz i (List.mem_cons_of_mem a hi) hij
      simp only [List.map_cons, List.foldr_cons, ih']
      by_cases ha : a = j
      · subst ha
        simp [hnd.1]
      · rw [hz a (by simp) ha, RadialMetricAction.xIdentity]
        simp [List.mem_cons, Ne.symm ha]
  rw [key s.toList s.nodup_toList fun i hi hij => h0 i (Finset.mem_toList.1 hi) hij]
  simp [hj]

theorem foldrMembership {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦) (l : List σ) {u : σ → X} (hu : ∀ i, u i ∈ 𝒦) :
    List.foldr (· ⊞₂ ·) 0 (l.map u) ∈ 𝒦 := by
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hu a) _ ih

theorem spanMembership {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦) (s : Finset σ) {u : σ → X} (hu : ∀ i, u i ∈ 𝒦) :
    boxSum s u ∈ 𝒦 :=
  foldrMembership h _ hu

theorem elimBoxEq_3 {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦) {a A b B : X} (ha : a ∈ 𝒦) (hA : A ∈ 𝒦) (hb : b ∈ 𝒦)
    (hB : B ∈ 𝒦) : a ⊞₂ A ⊞₂ (b ⊞₂ B) = a ⊞₂ b ⊞₂ (A ⊞₂ B) := by
  rw [h.elimInProof ha hA (h.box _ hb _ hB), ← h.elimInProof hA hb hB, boxMidIdentityEq A b, h.elimInProof hb hA hB,
    ← h.elimInProof ha hb (h.box _ hA _ hB)]

theorem spanIdentity_45 {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦) (s : Finset σ) {u v : σ → X} (hu : ∀ i, u i ∈ 𝒦)
    (hvImpl : ∀ i, v i ∈ 𝒦) : boxSum s u ⊞₂ boxSum s v = boxSum s fun i => u i ⊞₂ v i := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih, elimBoxEq_3 h (hu a) (foldrMembership h l hu) (hvImpl a) (foldrMembership h l hvImpl)]

theorem matrixIdentity_40 {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦) {z : X} (hz : z ∈ 𝒦) (s : Finset σ) {u : σ → X}
    (hu : ∀ i, u i ∈ 𝒦) : conePairing z (boxSum s u) = ∑ i ∈ s, conePairing z (u i) := by
  rw [← Finset.sum_map_toList]
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [h.add _ (hu a) _ (foldrMembership h l hu) _ hz, ih]

end Box

variable {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, MixedSampleSpace → Γ j}

omit [Fintype ι] in
theorem foldrIdentity_14 {I : ι → Finset MixedAlphabetIndex} (hDepPos_3 : ∀ j, DependsOn (Z j) (I j : Set MixedAlphabetIndex))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (l : List ι) (hl : l.Nodup) :
    entropyFiltration W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) = List.foldr (· ⊞₂ ·) 0 (l.map fun j => entropyFiltration W (Z j)) := by
  classical
  induction l with
  | nil =>
    rw [List.map_nil, List.foldr_nil, ← valueEqZero_20 (W := W) ()]
    exact leAntisymmSetoidBoundEq (fun _ _ _ => funext fun j => absurd j.2 (by simp)) fun _ _ _ => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hdl : DependsOn (fun ω (j : {j // j ∈ l}) => Z j.1 ω) (l.toFinset.biUnion I : Set MixedAlphabetIndex) := by
      intro x y hxy
      funext j
      exact hDepPos_3 j.1 fun i hi => hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨j.1, List.mem_toFinset.2 j.2, Finset.mem_coe.1 hi⟩))
    have hdis : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd fun h => hl.1 (h ▸ List.mem_toFinset.1 hj)
    rw [List.map_cons, List.foldr_cons, ← ih hl.2, ← (entropyFiltration_pair_and_orthogonal_of_indep (W := W) (indepInProof (hDepPos_3 a) hdl hdis)).1]
    apply leAntisymmSetoidBoundEq
    · intro ω ω' e
      simp only [pairVariables, Prod.ext_iff] at e
      funext ⟨j, hj⟩
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact e.1
      · exact congrFun e.2 ⟨j, hj'⟩
    · intro ω ω' e
      exact Prod.ext (congrFun e ⟨a, by simp⟩) (funext fun j => congrFun e ⟨j.1, List.mem_cons_of_mem a j.2⟩)

theorem spanIdentity_79 {I : ι → Finset MixedAlphabetIndex} (hDepPos_3 : ∀ j, DependsOn (Z j) (I j : Set MixedAlphabetIndex))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) :
    entropyFiltration W (fun ω j => Z j ω) = boxSum Finset.univ fun j => entropyFiltration W (Z j) := by
  unfold boxSum
  rw [← foldrIdentity_14 W hDepPos_3 hd _ (Finset.nodup_toList _)]
  apply leAntisymmSetoidBoundEq
  · intro ω ω' e
    funext j
    exact congrFun e ⟨j, Finset.mem_toList.2 (Finset.mem_univ j)⟩
  · intro ω ω' e
    funext j
    exact congrFun e j.1

theorem locGt_2 (hL : ∀ j, Loc (Z j)) : Loc fun ω j => Z j ω := by
  classical
  choose I hI using hL
  refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => hI j fun i hi => hxy i ?_⟩
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_coe.1 hi⟩)

theorem matrixEqZero_129 (hZImpl : MutuallyIndependent Z) (hL : ∀ j, Loc (Z j)) {j k : ι} (hjk : j ≠ k) :
    conePairing (entropyFiltration W (Z j)) (entropyFiltration W (Z k)) = 0 := by
  obtain ⟨g, I, hd, hDepPos_3⟩ := hZImpl.pairwiseGtDisjoint
  rw [← matrixIdentity_11 g, locIdentity g (hL j), locIdentity g (hL k)]
  exact (entropyFiltration_pair_and_orthogonal_of_indep (indepInProof (hDepPos_3 j) (hDepPos_3 k) (hd hjk))).2

private theorem spanIdentity_10 (c : Core W) {σ : Type} (s : Finset σ) (u : σ → c.W'.M.F) :
    c.evalEqZero_2 (boxSum s u) = boxSum s fun i => c.evalEqZero_2 (u i) := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil]
    exact c.valueEqZero_31
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, c.coneIdentityMatrixEq, ih]

theorem unfoldSpanIdentityEq (c : Core W) (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : c.evalEqZero_2 (normLeBoundedContinuousFunction c.W' Z t) = normLeBoundedContinuousFunction W Z t := by
  unfold normLeBoundedContinuousFunction
  rw [spanIdentity_10]
  congr 1
  funext j
  rw [c.isometryDistEqEq, c.rangeStepEq (hL j)]

theorem existsMatrixConditionSubmoduleMatrix (c : Core W) (hZImpl : MutuallyIndependent Z) (hL : ∀ j, Loc (Z j)) :
    ∃ 𝒦 : Set c.W'.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ ∀ j, entropyFiltration c.W' (Z j) ∈ 𝒦 := by
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership (W := c.W') hZImpl (x := fun j => entropyFiltration c.W' (Z j))
    fun j => ⟨matrixCondition (hL j), submoduleMatrix_3 (hL j)⟩
  exact ⟨𝒦, spanInProof_19, hmem⟩

theorem matrixIdentity_348 {𝒦 : Set W.M.F} (spanInProof_19 : SmulBoxMatrixInfixlData 𝒦) (hmem : ∀ j, entropyFiltration W (Z j) ∈ 𝒦) {z : W.M.F} (hz : z ∈ 𝒦)
    (s : ι → ℝ≥0) : conePairing z (normLeBoundedContinuousFunction W Z s) = ∑ j, (s j : ℝ) * conePairing z (entropyFiltration W (Z j)) := by
  unfold normLeBoundedContinuousFunction
  rw [matrixIdentity_40 spanInProof_19 hz _ fun i => spanInProof_19.smul _ _ (hmem i)]
  simp only [RadialMetricAction.matrixIdentity_2]

theorem spanIdentitySmulApplyEq (c : ℝ≥0) (t : ι → ℝ≥0) : normLeBoundedContinuousFunction W Z (c • t) = c • normLeBoundedContinuousFunction W Z t := by
  simp only [normLeBoundedContinuousFunction, spanIdentity_3, Pi.smul_apply, smul_eq_mul, mul_smul]

theorem singleIdentity_17 [DecidableEq ι] (j : ι) (c : ℝ≥0) : normLeBoundedContinuousFunction W Z (Pi.single j c) = c • entropyFiltration W (Z j) := by
  unfold normLeBoundedContinuousFunction
  rw [spanIdentity_47 _ _ (Finset.mem_univ j) fun i _ hij => by simp [Pi.single_apply, hij]]
  simp

theorem addIdentity_48 (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (hZImpl : MutuallyIndependent Z) (hL : ∀ j, Loc (Z j)) (t t' : ι → ℝ≥0) :
    normLeBoundedContinuousFunction W Z (t + t') = normLeBoundedContinuousFunction W Z t ⊞₂ normLeBoundedContinuousFunction W Z t' := by
  obtain ⟨c⟩ := coreInProof_6 hK W
  obtain ⟨𝒦, spanInProof_19, hmem⟩ := existsMatrixConditionSubmoduleMatrix W c hZImpl hL
  rw [← unfoldSpanIdentityEq W c hL, ← unfoldSpanIdentityEq W c hL, ← unfoldSpanIdentityEq W c hL, ← c.coneIdentityMatrixEq]
  congr 1
  unfold normLeBoundedContinuousFunction
  rw [spanIdentity_45 spanInProof_19 _ (fun i => spanInProof_19.smul _ _ (hmem i)) fun i => spanInProof_19.smul _ _ (hmem i)]
  congr 1
  funext j
  rw [Pi.add_apply, RadialMetricAction.addIdentity_5]

theorem matrixEqAdd (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (hZImpl : MutuallyIndependent Z) (hL : ∀ j, Loc (Z j)) (t t' : ι → ℝ≥0) :
    conePairing (normLeBoundedContinuousFunction W Z t) (normLeBoundedContinuousFunction W Z t') = ∑ j, (t j : ℝ) * t' j * H (Z j) := by
  obtain ⟨c⟩ := coreInProof_6 hK W
  obtain ⟨𝒦, spanInProof_19, hmem⟩ := existsMatrixConditionSubmoduleMatrix W c hZImpl hL
  rw [← unfoldSpanIdentityEq W c hL, ← unfoldSpanIdentityEq W c hL, (c.isometryDistEqEq_2 _ _).1]
  have hm : normLeBoundedContinuousFunction c.W' Z t ∈ 𝒦 := spanMembership spanInProof_19 _ fun i => spanInProof_19.smul _ _ (hmem i)
  rw [matrixIdentity_348 c.W' spanInProof_19 hmem hm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [RadialMetricAction.matrixIdentity, matrixIdentity_348 c.W' spanInProof_19 hmem (hmem k), Finset.sum_eq_single k]
  · rw [RadialMetricAction.matrixEqPow, radius_sq_entropyFiltration_eq_entropy (hL k)]
    ring
  · intro j _ hjk
    rw [matrixEqZero_129 c.W' hZImpl hL (Ne.symm hjk), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem yIdentity (hZImpl : MutuallyIndependent Z) (hL : ∀ j, Loc (Z j)) : normLeBoundedContinuousFunction W Z 1 = entropyFiltration W (fun ω j => Z j ω) := by
  obtain ⟨g, I, hd, hDepPos_3⟩ := hZImpl.pairwiseGtDisjoint
  apply MulAction.injective g
  simp only [normLeBoundedContinuousFunction, spanIdentity_2, Pi.one_apply, one_smul]
  rw [locIdentity g (locGt_2 hL)]
  have h1 : (fun j => g • entropyFiltration W (Z j)) = fun j => entropyFiltration W (moveVar g (Z j)) := funext fun j => locIdentity g (hL j)
  rw [h1]
  exact (spanIdentity_79 W (Z := fun j => moveVar g (Z j)) hDepPos_3 hd).symm

end ZeroFreeHalfPlane
