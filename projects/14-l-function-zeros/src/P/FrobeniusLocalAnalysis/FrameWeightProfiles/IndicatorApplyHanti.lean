module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.ArtinLSeriesLocalResolutionData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.AddIdentity
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLeSum

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NLeMToNNRealZeroTheory

theorem iEqJ_2 (g : TendstoFinsetSumCondition) {i t : ℕ} {μ : ℝ} (hi : μ ∈ g.tendstoGtElimDistinct i) (ht : μ ∈ g.tendstoGtElimDistinct t) : i = t := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.tendstoGtElimDistinct a → μ ∈ g.tendstoGtElimDistinct b → False := by
    intro a b hab ha hb
    have hMulEqOneLeMulOfOneLeOfOneLe_2 : a + 1 ≤ b := hab
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hMulEqOneLeMulOfOneLeOfOneLe_2
    have h1 : g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab' g.hValuePos_2.le)) g.hValuePos.le
    simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i t with h | h | h
  · exact (key h hi ht).elim
  · exact h
  · exact (key h ht hi).elim

theorem tStrictBound (E : LocalResolutionData L) {j t : ℕ} (hj : j < E.intermediateFieldAlgebraicClosure) (ht : t ∈ E.framePre j) : t < E.g.K := by
  simp only [LocalResolutionData.framePre, Finset.mem_Ico] at ht
  rw [E.valuationIdentityIdentity_5]
  have h1 : (j + 1) * E.N₁ ≤ E.N₁ * E.intermediateFieldAlgebraicClosure := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj)
  exact lt_of_lt_of_le ht.2 ((Nat.sub_le _ _).trans h1)

theorem framePre_3 (E : LocalResolutionData L) {j j' t : ℕ} (h : t ∈ E.framePre j) (h' : t ∈ E.framePre j') : j = j' := by
  simp only [LocalResolutionData.framePre, Finset.mem_Ico] at h h'
  have key : ∀ {a b : ℕ}, a < b → t < (a + 1) * E.N₁ - 1 → b * E.N₁ ≤ t → False := by
    intro a b hab ha hb
    have h1 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hab)
    exact lt_irrefl t (lt_of_lt_of_le (lt_of_lt_of_le ha (Nat.sub_le _ _)) (h1.trans hb))
  rcases lt_trichotomy j j' with hl | hl | hl
  · exact (key hl h.2 h'.1).elim
  · exact hl
  · exact (key hl h'.2 h.1).elim

theorem framePreIff (E : LocalResolutionData L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.tendstoGtElimDistinct i) :
    μ ∈ E.framePre_2 j ↔ i ∈ E.framePre j := by
  simp only [LocalResolutionData.framePre_2, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    rwa [iEqJ_2 E.g hμ hμt]
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem iocIdentity_4 (E : LocalResolutionData L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.framePre_2 j) (h' : μ ∈ E.framePre_2 j') : j = j' := by
  simp only [LocalResolutionData.framePre_2, Set.mem_iUnion, exists_prop] at h h'
  obtain ⟨t, ht, hμt⟩ := h
  obtain ⟨t', ht', hNotLtOfGt⟩ := h'
  rw [iEqJ_2 E.g hμt hNotLtOfGt] at ht
  exact framePre_3 E ht ht'

theorem measurableSetInProof_5 (E : LocalResolutionData L) (j : ℕ) : MeasurableSet (E.framePre_2 j) := by
  unfold LocalResolutionData.framePre_2
  exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)

open Classical in
theorem logIdentity_31 (E : LocalResolutionData L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.logToNNReal σ r τ j k =
      if j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ, j) = (τ, j) ∧ k < r then (σ (τ, j) k / (E.A : ℝ)).toNNReal else 0 := rfl

theorem logMembership (E : LocalResolutionData L) {τ : L ≃ₐ[ℚ] L} {j : ℕ} (hj : j < E.intermediateFieldAlgebraicClosure) (ht : E.logInProof_8 (τ, j) = (τ, j)) :
    (τ, j) ∈ E.kernelInProof := by
  classical
  simp only [LocalResolutionData.kernelInProof, Finset.mem_image]
  exact ⟨(τ, j), by simp [hj], ht⟩

theorem oneBound_37 (E : LocalResolutionData L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} (r : ℕ)
    (hσ : ∀ V ∈ E.kernelInProof, ∀ k, σ V k ≤ E.A) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) : E.logToNNReal σ r τ j k ≤ 1 := by
  rw [logIdentity_31]
  split_ifs with hc
  · have h1 : σ (τ, j) k / (E.A : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (hσ _ (logMembership E hc.1 hc.2.1) k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

theorem addBound_53 (E : LocalResolutionData L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} (r : ℕ)
    (hσ : ∀ V ∈ E.kernelInProof, Antitone (σ V)) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.logToNNReal σ r τ j (k + 1) ≤ E.logToNNReal σ r τ j k := by
  rw [logIdentity_31, logIdentity_31]
  by_cases hc : j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ, j) = (τ, j) ∧ k + 1 < r
  · have hMulNonneg : k < r := by have := hc.2.2; omega
    have hc' : j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ, j) = (τ, j) ∧ k < r := ⟨hc.1, hc.2.1, hMulNonneg⟩
    rw [if_pos hc, if_pos hc']
    exact Real.toNNReal_le_toNNReal
      (div_le_div_of_nonneg_right (hσ _ (logMembership E hc.1 hc.2.1) (Nat.le_succ k)) E.A.coe_nonneg)
  · rw [if_neg hc]
    exact zero_le

theorem valueEqZero_107 (E : LocalResolutionData L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {r k : ℕ} (hk : r ≤ k)
    (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.logToNNReal σ r τ j k = 0 := by
  rw [logIdentity_31, if_neg]
  rintro ⟨_, _, h⟩
  omega

theorem oneBound_91 (E : LocalResolutionData L) {v : PrimesResLargeErrData L} (hvImpl : ∀ τ j k, v τ j k ≤ 1) (τ : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.coneAckMembershipNe v τ k μ ≤ 1 := by
  classical
  simp only [LocalResolutionData.coneAckMembershipNe]
  by_cases hμ : ∃ j₀ ∈ Finset.range E.intermediateFieldAlgebraicClosure, μ ∈ E.framePre_2 j₀
  · obtain ⟨j₀, hMulLeAdd, hIndicatorApply_3⟩ := hμ
    rw [Finset.sum_eq_single j₀]
    · rw [Set.indicator_of_mem hIndicatorApply_3, Pi.one_apply, mul_one]
      exact hvImpl τ j₀ k
    · intro b _ hb
      have hb' : μ ∉ E.framePre_2 b := fun h => hb (iocIdentity_4 E h hIndicatorApply_3)
      simp [Set.indicator_apply, hb']
    · intro h
      exact (h hMulLeAdd).elim
  · rw [Finset.sum_eq_zero]
    · exact zero_le_one
    · intro j hj
      have hj' : μ ∉ E.framePre_2 j := fun h => hμ ⟨j, hj, h⟩
      simp [Set.indicator_apply, hj']

theorem localResolutionDataSumCongr (E : LocalResolutionData L) (v : PrimesResLargeErrData L) (τ : L ≃ₐ[ℚ] L) : E.g.LamCondition (E.coneAckMembershipNe v τ) := by
  classical
  refine ⟨fun k i _ μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩
  · simp only [LocalResolutionData.coneAckMembershipNe]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    by_cases hc : i ∈ E.framePre j
    · rw [Set.indicator_of_mem ((framePreIff E hμ).2 hc),
        Set.indicator_of_mem ((framePreIff E hμ').2 hc)]
      rfl
    · have h1 : μ ∉ E.framePre_2 j := fun h => hc ((framePreIff E hμ).1 h)
      have h2 : μ' ∉ E.framePre_2 j := fun h => hc ((framePreIff E hμ').1 h)
      simp [Set.indicator_apply, h1, h2]
  · simp only [LocalResolutionData.coneAckMembershipNe]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have h1 : μ ∉ E.framePre_2 j := by
      intro h
      simp only [LocalResolutionData.framePre_2, Set.mem_iUnion, exists_prop] at h
      obtain ⟨t, ht, hμt⟩ := h
      exact hμ t (tStrictBound E (Finset.mem_range.mp hj) ht) hμt
    simp [Set.indicator_apply, h1]

theorem measurableCondition_43 (E : LocalResolutionData L) {v : PrimesResLargeErrData L} {m : ℕ} (hvImpl : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) (τ : L ≃ₐ[ℚ] L) :
    MeasurableCondition m (E.coneAckMembershipNe v τ) := by
  refine ⟨fun k => ?_, ⟨1, fun k μ => oneBound_91 E hvImpl τ k μ⟩, fun k μ => ?_, fun k hk => ?_⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, v τ j k * (E.framePre_2 j).indicator 1 μ)
    exact Finset.measurable_sum _
      (fun j _ => (measurable_one.indicator (measurableSetInProof_5 E j)).const_mul _)
  · simp only [LocalResolutionData.coneAckMembershipNe]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hanti τ j k) (zero_le))
  · funext μ
    have h0 : ∀ j, v τ j k = 0 := fun j => hm τ j k hk
    simp only [LocalResolutionData.coneAckMembershipNe, h0, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

theorem subringInProof_53 (E : LocalResolutionData L) {v : PrimesResLargeErrData L} {m : ℕ} (hvImpl : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) : MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.coneAckMembershipNe v) :=
  fun τ => ⟨measurableCondition_43 E hvImpl hanti hm τ, localResolutionDataSumCongr E v τ, fun k μ => oneBound_91 E hvImpl τ k μ⟩

open Classical in
def logInProof_130 (E : LocalResolutionData L) (f : MvPolynomialSubringCondition L) : MvPolynomialSubringCondition L := fun τ j =>
  if j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ, j) = (τ, j) then E.univRange f (τ, j) else 0

open Classical in
theorem logIdentity_238 (E : LocalResolutionData L) (f : MvPolynomialSubringCondition L) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    logInProof_130 E f τ j = if j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ, j) = (τ, j) then E.univRange f (τ, j) else 0 := rfl

theorem logLeF (E : LocalResolutionData L) {f : MvPolynomialSubringCondition L} {F : ℕ} (hF : ∀ V, E.univRange f V ≤ F) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    logInProof_130 E f τ j ≤ F := by
  rw [logIdentity_238]
  split_ifs
  · exact hF _
  · exact Nat.zero_le _

theorem logIdentity_166 (E : LocalResolutionData L) (f : MvPolynomialSubringCondition L) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.univRange (logInProof_130 E f) V = logInProof_130 E f V.1 V.2 := by
  classical
  unfold LocalResolutionData.univRange
  refine Finset.sum_eq_single V (fun b hb hNeInProof => ?_) (fun hV => ?_)
  · rw [Finset.mem_filter] at hb
    rw [logIdentity_238, if_neg]
    rintro ⟨_, ht⟩
    have ht' : E.logInProof_8 b = b := ht
    exact hNeInProof (ht'.symm.trans hb.2)
  · rw [logIdentity_238, if_neg]
    rintro ⟨hj, ht⟩
    exact hV (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hj⟩, ht⟩)

theorem idealInclusionBound_8 (E : LocalResolutionData L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} {f : MvPolynomialSubringCondition L} (r : ℕ)
    (hσ1 : ∀ V ∈ E.kernelInProof, ∀ k, σ V k ≤ E.A) (algebraMapInProof_146 : ∀ V ∈ E.kernelInProof, ∀ k, E.univRange f V ≤ k → σ V k = 0)
    (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) : E.coneAckMembershipNe (E.logToNNReal σ r) τ k μ ≤ E.idealInclusion (logInProof_130 E f) τ k μ := by
  classical
  simp only [LocalResolutionData.coneAckMembershipNe, LocalResolutionData.idealInclusion]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases hk : k < logInProof_130 E f τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left (zero_le) (oneBound_37 E r hσ1 τ j k)
  · rw [if_neg hk]
    have h0 : E.logToNNReal σ r τ j k = 0 := by
      rw [logIdentity_31]
      split_ifs with hc
      · rw [logIdentity_238, if_pos ⟨hc.1, hc.2.1⟩, not_lt] at hk
        rw [algebraMapInProof_146 _ (logMembership E hc.1 hc.2.1) k hk, zero_div, Real.toNNReal_zero]
      · rfl
    rw [h0, zero_mul]

end NLeMToNNRealZeroTheory

open NLeMToNNRealZeroTheory in
theorem localResolutionDataSubring_4 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → MvPolynomialSubringCondition L) (n m F : ℕ) (Λ : ℝ), E.NLeMDepthLeDisjointNLeMData f n m F Λ →
      MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.coneAckMembershipNe (E.logToNNReal (E.localStarCondition (artinLSeriesLocalResolutionData_3 f)) F)) ∧
        E.NeZeroSubmoduleCondition m F (E.Z ^ k)⁻¹ (E.coneAckMembershipNe (E.logToNNReal (E.localStarCondition (artinLSeriesLocalResolutionData_3 f)) F)) := by
  intro k
  obtain ⟨c, hc⟩ := localResolutionDataSubring hH k
  refine ⟨c, fun E hE ι _ _ f n m F Λ h => ?_⟩
  have hMulEqSubMem : ∀ V ∈ E.kernelInProof, ∀ j, E.localStarCondition (artinLSeriesLocalResolutionData_3 f) V j ≤ E.A := fun V hV j =>
    (E.mulBoundInProof_46 h hV j).trans h.hMulBound_17
  have hAntitoneIdentity : ∀ V ∈ E.kernelInProof, Antitone (E.localStarCondition (artinLSeriesLocalResolutionData_3 f) V) := fun V hV =>
    (E.antitoneBound (artinLSeriesLocalResolutionData_3 f) hV).1
  have algebraMapInProof_146 : ∀ V ∈ E.kernelInProof, ∀ j, E.univRange (artinLSeriesLocalResolutionData_3 f) V ≤ j → E.localStarCondition (artinLSeriesLocalResolutionData_3 f) V j = 0 :=
    fun V hV j hj => E.valueEqZero_299 (artinLSeriesLocalResolutionData_3 f) hV hj
  have hon : MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.coneAckMembershipNe (E.logToNNReal (E.localStarCondition (artinLSeriesLocalResolutionData_3 f)) F)) :=
    subringInProof_53 E (oneBound_37 E F hMulEqSubMem) (addBound_53 E F hAntitoneIdentity)
      (fun τ j k' hk' => valueEqZero_107 E _ (h.hFLeM.trans hk') τ j)
  refine ⟨hon, ?_⟩
  have hm1 : 1 ≤ m := h.nBound.trans h.n_le_m
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith [E.hZBound]
  have hmapSpan : (F : ℝ) ≤ E.Z ^ 3 := by
    calc (F : ℝ) ≤ m := by exact_mod_cast h.hFLeM
      _ ≤ E.Z := h.realInProof_10
      _ ≤ E.Z ^ 3 := le_self_pow₀ hZ1 (by norm_num)
  refine hc E hE m F _ (logInProof_130 E (artinLSeriesLocalResolutionData_3 f)) hm1 h.realInProof_10 h.natAbsLeSubgroup hmapSpan (fun τ j => ?_) hon
    (fun τ k' μ => idealInclusionBound_8 E F hMulEqSubMem algebraMapInProof_146 τ k' μ) (fun V => ?_)
  · exact (logLeF E h.flatLeM τ j).trans h.hFLeM
  · rw [logIdentity_166]
    exact logLeF E h.flatLeM V.1 V.2

end ArtinLSeries.LocalResolutionData

end
