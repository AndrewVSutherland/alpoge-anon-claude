module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.FinrankBound
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.InfinitePlaceLeCard

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData.MeasurableSetBiUnionOneAddMulLePowTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : LocalResolutionData L)

open Classical in
def logInProof_65 (f : MvPolynomialSubringCondition L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) : MvPolynomialSubringCondition L :=
  fun τ j => if j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ, j) ∈ A then f τ j else 0

def logInProof_81 (f : MvPolynomialSubringCondition L) (V : (L ≃ₐ[ℚ] L) × ℕ) : MvPolynomialSubringCondition L := logInProof_65 E f {V}

open Classical in
def logInProof_67 (v : PrimesResLargeErrData L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) : PrimesResLargeErrData L :=
  fun τ j k => if E.logInProof_8 (τ, j) ∈ A then v τ j k else 0

theorem localResolutionDataIfPosEq (v : PrimesResLargeErrData L) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    logInProof_67 E v {V} = E.logInProof_41 v V := by
  funext τ j k
  simp only [logInProof_67, LocalResolutionData.logInProof_41]
  by_cases hV : E.logInProof_8 (τ, j) = V
  · rw [if_pos (Finset.mem_singleton.2 hV), if_pos hV]
  · rw [if_neg (fun h => hV (Finset.mem_singleton.1 h)), if_neg hV]

theorem unfoldLocalResolutionDataEq_2 (v : PrimesResLargeErrData L) : E.coneAckMembershipNe (logInProof_67 E v E.kernelInProof) = E.coneAckMembershipNe v := by
  funext τ k μ
  unfold LocalResolutionData.coneAckMembershipNe
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [logInProof_67]
  rw [if_pos (logMembership E τ (Finset.mem_range.1 hj))]

open Classical in
theorem insertEqAdd_2 (v : PrimesResLargeErrData L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.coneAckMembershipNe (logInProof_67 E v (insert V A)) = E.coneAckMembershipNe (logInProof_67 E v A) + E.coneAckMembershipNe (E.logInProof_41 v V) := by
  funext τ k μ
  simp only [Pi.add_apply, LocalResolutionData.coneAckMembershipNe]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [logInProof_67, LocalResolutionData.logInProof_41, Finset.mem_insert]
  by_cases h1 : E.logInProof_8 (τ, j) = V
  · have h2 : E.logInProof_8 (τ, j) ∉ A := h1 ▸ hV
    rw [if_pos (Or.inl h1), if_neg h2, if_pos h1, zero_mul, zero_add]
  · by_cases h2 : E.logInProof_8 (τ, j) ∈ A
    · rw [if_pos (Or.inr h2), if_pos h2, if_neg h1, zero_mul, add_zero]
    · rw [if_neg (not_or.2 ⟨h1, h2⟩), if_neg h2, if_neg h1, zero_mul, zero_add]

theorem sumIdentity_614 (v : PrimesResLargeErrData L) : E.coneAckMembershipNe v = ∑ V ∈ E.kernelInProof, E.coneAckMembershipNe (E.logInProof_41 v V) := by
  classical
  funext τ k μ
  simp only [Finset.sum_apply, LocalResolutionData.coneAckMembershipNe, LocalResolutionData.logInProof_41]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (logMembership E τ (Finset.mem_range.1 hj))]

theorem idealInclusionBound_2 {v : PrimesResLargeErrData L} {f : MvPolynomialSubringCondition L} (h : ∀ τ k μ, E.coneAckMembershipNe v τ k μ ≤ E.idealInclusion f τ k μ)
    (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.coneAckMembershipNe (logInProof_67 E v A) τ k μ ≤ E.idealInclusion (logInProof_65 E f A) τ k μ := by
  by_cases hμ : ∃ j0Impl < E.intermediateFieldAlgebraicClosure, μ ∈ E.framePre_2 j0Impl
  · obtain ⟨j0Impl, hj0, h0⟩ := hμ
    have hvImpl := h τ k μ
    rw [unfoldLocalResolutionDataEq E _ hj0 h0, idealInclusionIdentity_20 E _ hj0 h0] at hvImpl
    rw [unfoldLocalResolutionDataEq E _ hj0 h0, idealInclusionIdentity_20 E _ hj0 h0]
    simp only [logInProof_67]
    by_cases hA : E.logInProof_8 (τ, j0Impl) ∈ A
    · have hc : logInProof_65 E f A τ j0Impl = f τ j0Impl := by
        simp only [logInProof_65]
        exact if_pos ⟨hj0, hA⟩
      rw [if_pos hA, hc]
      exact hvImpl
    · rw [if_neg hA]
      exact zero_le
  · push_neg at hμ
    rw [valueEqZero_368 E _ hμ]
    exact zero_le

theorem subringInProof_184 {m : ℕ} {v : PrimesResLargeErrData L} (h : MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.coneAckMembershipNe v)) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :
    MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.coneAckMembershipNe (logInProof_67 E v A)) := by
  intro τ
  obtain ⟨⟨hm, ⟨B, hB⟩, ha, hz⟩, ⟨hc, ho⟩, h1⟩ := h τ
  classical
  set S : Set ℝ := ⋃ j ∈ (Finset.range E.intermediateFieldAlgebraicClosure).filter (fun j => E.logInProof_8 (τ, j) ∈ A), E.framePre_2 j with hS
  have hValuationIdentity_2 : MeasurableSet S := Finset.measurableSet_biUnion _ fun j _ => measurableSetInProof_15 E j
  have hToSubringIff : ∀ {j0Impl : ℕ} {μ : ℝ}, j0Impl < E.intermediateFieldAlgebraicClosure → μ ∈ E.framePre_2 j0Impl → (μ ∈ S ↔ E.logInProof_8 (τ, j0Impl) ∈ A) := by
    intro j0Impl μ hj0 h0
    rw [hS, Set.mem_iUnion₂]
    constructor
    · rintro ⟨j, hj, hFinsuppIdentity⟩
      have hMvPolynomialLeMax := (Finset.mem_filter.1 hj).2
      by_cases hjj : j = j0Impl
      · exact hjj ▸ hMvPolynomialLeMax
      · exact (localResolutionDataMemIUnion E hjj hFinsuppIdentity h0).elim
    · intro hA
      exact ⟨j0Impl, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj0, hA⟩, h0⟩
  have key : ∀ k, E.coneAckMembershipNe (logInProof_67 E v A) τ k = S.indicator (E.coneAckMembershipNe v τ k) := by
    intro k
    funext μ
    by_cases hμ : ∃ j0Impl < E.intermediateFieldAlgebraicClosure, μ ∈ E.framePre_2 j0Impl
    · obtain ⟨j0Impl, hj0, h0⟩ := hμ
      rw [unfoldLocalResolutionDataEq E _ hj0 h0]
      simp only [logInProof_67]
      by_cases hA : E.logInProof_8 (τ, j0Impl) ∈ A
      · rw [if_pos hA, Set.indicator_of_mem ((hToSubringIff hj0 h0).2 hA), unfoldLocalResolutionDataEq E _ hj0 h0]
      · rw [if_neg hA, Set.indicator_of_notMem (fun hm' => hA ((hToSubringIff hj0 h0).1 hm'))]
    · push_neg at hμ
      rw [valueEqZero_368 E _ hμ]
      by_cases hS' : μ ∈ S
      · rw [Set.indicator_of_mem hS', valueEqZero_368 E _ hμ]
      · rw [Set.indicator_of_notMem hS']
  have hle : ∀ k μ, E.coneAckMembershipNe (logInProof_67 E v A) τ k μ ≤ E.coneAckMembershipNe v τ k μ := by
    intro k μ
    rw [key]
    exact Set.indicator_le_self S _ μ
  refine ⟨⟨fun k => ?_, ⟨B, fun k μ => (hle k μ).trans (hB k μ)⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨?_, ?_⟩,
    fun k μ => (hle k μ).trans (h1 k μ)⟩
  · rw [key]
    exact (hm k).indicator hValuationIdentity_2
  · rw [key, key]
    exact Set.indicator_le_indicator (ha k μ)
  · rw [key, hz k hk, Set.indicator_zero']
  · intro k i hi μ hμ μ' hμ'
    rw [key]
    have hiff : μ ∈ S ↔ μ' ∈ S := by
      rw [hS, Set.mem_iUnion₂, Set.mem_iUnion₂]
      simp only [framePreIff_2 E hμ, framePreIff_2 E hμ']
    by_cases hmSImpl : μ ∈ S
    · rw [Set.indicator_of_mem hmSImpl, Set.indicator_of_mem (hiff.1 hmSImpl)]
      exact hc k i hi μ hμ μ' hμ'
    · rw [Set.indicator_of_notMem hmSImpl, Set.indicator_of_notMem (fun h' => hmSImpl (hiff.2 h'))]
  · intro k μ hμ
    have h0 := ho k μ hμ
    rw [key]
    by_cases hmSImpl : μ ∈ S
    · rw [Set.indicator_of_mem hmSImpl, h0]
    · rw [Set.indicator_of_notMem hmSImpl]

theorem subringIdealInclusion {m : ℕ} {f : MvPolynomialSubringCondition L} (h : ∀ τ j, f τ j ≤ m) : MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.idealInclusion f) := by
  intro τ
  have hle : ∀ k μ, E.idealInclusion f τ k μ ≤ 1 := by
    intro k μ
    by_cases hμ : ∃ j0Impl < E.intermediateFieldAlgebraicClosure, μ ∈ E.framePre_2 j0Impl
    · obtain ⟨j0Impl, hj0, h0⟩ := hμ
      rw [idealInclusionIdentity_20 E _ hj0 h0]
      split_ifs
      · exact le_refl _
      · exact zero_le
    · push_neg at hμ
      rw [idealInclusionEqZero_2 E _ hμ]
      exact zero_le
  refine ⟨⟨fun k => ?_, ⟨1, hle⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨?_, ?_⟩, hle⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, if k < f τ j then (E.framePre_2 j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hk : k < f τ j
    · simp only [hk, if_true]
      exact measurable_const.indicator (measurableSetInProof_15 E j)
    · simp only [hk, if_false]
      exact measurable_const
  · simp only [LocalResolutionData.idealInclusion]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h1 : k + 1 < f τ j
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]
      exact zero_le
  · funext μ
    simp only [LocalResolutionData.idealInclusion, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := h τ j
    rw [if_neg (by omega)]
  · intro k i hi μ hμ μ' hμ'
    simp only [LocalResolutionData.idealInclusion]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ∈ E.framePre j
    · rw [Set.indicator_of_mem ((framePreIff_2 E hμ).2 hij),
        Set.indicator_of_mem ((framePreIff_2 E hμ').2 hij), Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem (fun h' => hij ((framePreIff_2 E hμ).1 h')),
        Set.indicator_of_notMem (fun h' => hij ((framePreIff_2 E hμ').1 h'))]
  · intro k μ hμ
    refine idealInclusionEqZero_2 E _ fun j hj hmem => ?_
    simp only [LocalResolutionData.framePre_2, Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨t, ht, hμt⟩ := hmem
    exact hμ t (tStrictBound_2 E ht hj) hμt

open Classical in
theorem disjointUnionInProof {m : ℕ} {f : MvPolynomialSubringCondition L} (h : ∀ τ j, f τ j ≤ m) (h0 : ∀ τ j, E.intermediateFieldAlgebraicClosure ≤ j → f τ j = 0) :
    E.MvPolynomialReflMoveIntegerCases m (E.disjointUnionImpl f) f := by
  suffices H : ∀ (n : ℕ) (f : MvPolynomialSubringCondition L), (∀ τ j, f τ j ≤ m) → (∀ τ j, E.intermediateFieldAlgebraicClosure ≤ j → f τ j = 0) →
      E.disjointUnionImpl f = n → E.MvPolynomialReflMoveIntegerCases m n f from H _ f h h0 rfl
  intro n
  induction n with
  | zero =>
    intro f hm hz ht
    have hf : f = 0 := by
      funext τ j
      by_cases hj : j < E.intermediateFieldAlgebraicClosure
      · have h1 := (Finset.sum_eq_zero_iff.1 ht) τ (Finset.mem_univ _)
        exact (Finset.sum_eq_zero_iff.1 h1) j (Finset.mem_range.2 hj)
      · exact hz τ j (not_lt.1 hj)
    exact ⟨fun _ => 0, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ τ j => Nat.zero_le _⟩, hf.symm⟩
  | succ n ih =>
    intro f hm hz ht
    obtain ⟨τ, j, hj, hpos⟩ : ∃ τ j, j < E.intermediateFieldAlgebraicClosure ∧ 0 < f τ j := by
      by_contra hNeInProof
      push_neg at hNeInProof
      have : E.disjointUnionImpl f = 0 := Finset.sum_eq_zero fun τ _ =>
        Finset.sum_eq_zero fun j hj => Nat.le_zero.1 (hNeInProof τ j (Finset.mem_range.1 hj))
      omega
    have hSubIdentity_56 := disjointUnionIdentity_2 E f τ hj (f τ j - 1)
    set f' : MvPolynomialSubringCondition L := Function.update f τ (Function.update (f τ) j (f τ j - 1)) with hf'
    have hle : ∀ τ' j', f' τ' j' ≤ f τ' j' := by
      intro τ' j'
      by_cases h1 : τ' = τ
      · subst h1
        by_cases h2 : j' = j
        · subst h2
          simp [hf']
        · simp [hf', Function.update_of_ne h2]
      · simp [hf', Function.update_of_ne h1]
    have coeffInProof_52 : E.disjointUnionImpl f' = n := by omega
    obtain ⟨F', hF', hHFInProof_9⟩ := ih f' (fun τ' j' => (hle τ' j').trans (hm τ' j'))
      (fun τ' j' hj' => Nat.eq_zero_of_le_zero ((hle τ' j').trans (hz τ' j' hj').le)) coeffInProof_52
    refine ⟨fun i => if i = n + 1 then f else F' i, ⟨?_, fun i hi => ?_, fun i hi τ' j' => ?_⟩, if_pos rfl⟩
    · show (if (0 : ℕ) = n + 1 then f else F' 0) = 0
      rw [if_neg (show ¬ (0 : ℕ) = n + 1 by omega)]
      exact hF'.1
    · by_cases hinImpl : i = n
      · refine ⟨τ, j, hj, ?_⟩
        dsimp only
        rw [if_pos (show i + 1 = n + 1 by omega), if_neg (show ¬ i = n + 1 by omega), hinImpl, hHFInProof_9]
        simp [hf', Nat.sub_add_cancel hpos]
      · dsimp only
        rw [if_neg (show ¬ i + 1 = n + 1 by omega), if_neg (show ¬ i = n + 1 by omega)]
        exact hF'.2.1 i (by omega)
    · dsimp only
      by_cases hinImpl : i = n + 1
      · rw [if_pos hinImpl]
        exact hm τ' j'
      · rw [if_neg hinImpl]
        exact hF'.2.2 i (by omega) τ' j'

theorem disjointUnionIdentity_4 (f : MvPolynomialSubringCondition L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.disjointUnionImpl (logInProof_81 E f V) = E.univRange f V := by
  unfold LocalResolutionData.disjointUnionImpl LocalResolutionData.univRange logInProof_81 logInProof_65
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j hj => ?_
  by_cases hV : E.logInProof_8 (τ, j) = V
  · rw [if_pos ⟨Finset.mem_range.1 hj, Finset.mem_singleton.2 hV⟩, if_pos hV]
  · rw [if_neg (fun hc => hV (Finset.mem_singleton.1 hc.2)), if_neg hV]

theorem ifNegHV (f f' : MvPolynomialSubringCondition L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.LogCondition_4 (logInProof_65 E f A) (logInProof_81 E f' V) := by
  intro x y _ _ hfx hfy hxy
  simp only [logInProof_81, logInProof_65] at hfx hfy
  have hA : E.logInProof_8 (x.1, x.2) ∈ A := by
    by_contra hn
    exact hfx (by rw [if_neg (fun hc => hn hc.2)])
  have hV' : E.logInProof_8 (y.1, y.2) = V := by
    by_contra hn
    exact hfy (by rw [if_neg (fun hc => hn (Finset.mem_singleton.1 hc.2))])
  simp only [Prod.mk.eta] at hA hV'
  rw [hxy, hV'] at hA
  exact hV hA

theorem disjointUnionBound {m : ℕ} {f : MvPolynomialSubringCondition L} (hm : (m : ℝ) ≤ E.Z) (h : ∀ τ j, f τ j ≤ m) :
    (E.disjointUnionImpl f : ℝ) ≤ E.Z ^ 3 / 4 := by
  have hZ0 : (0 : ℝ) ≤ E.Z := by linarith [E.hZBound]
  have h1 : E.disjointUnionImpl f ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.intermediateFieldAlgebraicClosure * m) := by
    unfold LocalResolutionData.disjointUnionImpl
    calc ∑ τ, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, f τ j ≤ ∑ sumLeSum : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.intermediateFieldAlgebraicClosure, m :=
          Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => h τ j
      _ = _ := by simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : (E.disjointUnionImpl f : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.intermediateFieldAlgebraicClosure : ℝ) * m) := by exact_mod_cast h1
  have hd := cardBound_117 E
  have hK := mulLeMulRightLe E
  calc (E.disjointUnionImpl f : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.intermediateFieldAlgebraicClosure : ℝ) * m) := h2
    _ ≤ (E.Z / 4) * ((E.Z / 2) * E.Z) := by gcongr
    _ ≤ E.Z ^ 3 / 4 := by
      rw [show E.Z / 4 * (E.Z / 2 * E.Z) = E.Z ^ 3 / 8 by ring]
      linarith [pow_nonneg hZ0 3]

theorem cardLePow_18 : (E.kernelInProof.card : ℝ) ≤ E.Z ^ 2 := by
  have hZ0 : (0 : ℝ) ≤ E.Z := by linarith [E.hZBound]
  have h1 : E.kernelInProof.card ≤ Fintype.card (L ≃ₐ[ℚ] L) * E.intermediateFieldAlgebraicClosure := by
    classical
    unfold LocalResolutionData.kernelInProof
    exact Finset.card_image_le.trans (le_of_eq (by simp [Finset.card_product]))
  have h2 : (E.kernelInProof.card : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.intermediateFieldAlgebraicClosure := by exact_mod_cast h1
  have hd := cardBound_117 E
  have hK := mulLeMulRightLe E
  calc (E.kernelInProof.card : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.intermediateFieldAlgebraicClosure := h2
    _ ≤ (E.Z / 4) * (E.Z / 2) := by gcongr
    _ ≤ E.Z ^ 2 := by nlinarith

theorem topInProof_18 {m r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (hY : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top) :
    E.NumberFieldCloseLogHeightSetupData m r E.top := by
  refine ⟨hY, ?_, Or.inr rfl⟩
  have hArithmeticIdentity := addBound_318 E
  have hZImpl := E.hZBound
  have hZ0 : (0 : ℝ) ≤ E.Z := by linarith
  have hc : r + 2 * E.υ ≤ ⌈E.Z ^ 5⌉₊ := by
    have a2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have a3 : E.Z * 10000 ≤ E.Z ^ 3 := by nlinarith
    have ackBound_2 := mul_le_mul_of_nonneg_left a2 (pow_nonneg hZ0 3)
    have : ((r + 2 * E.υ : ℕ) : ℝ) ≤ E.Z ^ 5 := by
      push_cast
      nlinarith
    exact Nat.cast_le.1 (this.trans (Nat.le_ceil _))
  show E.P ^ r * E.Υ ^ 2 ≤ E.top
  unfold LocalResolutionData.Υ LocalResolutionData.top
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right E.p.1.P.prop.pos (by omega)

theorem finrankBoundIdentity_45 {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : MixedSampleSpace → expIdentity E.w.D E.top)
    (H : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)) : E.finrankBound r (E.zModIdentity_15 r X H) = E.finrankBound r X := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ (rLePow_2 E hr)
  have e : ∀ n : ℕ, ((n % E.top : ℕ) : ZMod (E.P ^ r)) = (n : ZMod (E.P ^ r)) :=
    fun n => (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd _ hdvd)
  funext o j
  rw [finrankBoundEqZMod E r (E.zModIdentity_15 r X H)]
  simp only [LocalResolutionData.zModIdentity_15]
  rw [ZMod.val_natCast, e, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

theorem finrankBoundKey {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : MixedSampleSpace → expIdentity E.w.D E.top)
    (H : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)) (h : IsUniformLocal (fun o => (X o, H o))) : IsUniformLocal (E.zModIdentity_15 r X H) := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have htop := topEqSubmoduleSize E hr
  have hU2Impl := finrankBound_14 E hr X H h
  obtain ⟨hu, -⟩ := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.zModIdentity_15 (E.finrankBound r X) H hU2Impl
  have key : ∀ (N : ℕ) [NeZero N], N = E.P ^ r * E.localResolutionData r →
      IsUniformLocal (fun o (j : E.w.D) => ((((E.finrankBound r X o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N)) := by
    intro N _ hN
    subst hN
    convert hu
  exact key E.top htop

end ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_2

end

