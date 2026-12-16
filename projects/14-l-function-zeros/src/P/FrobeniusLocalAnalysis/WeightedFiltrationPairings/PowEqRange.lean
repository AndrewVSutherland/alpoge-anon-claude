module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisPrimeEstimates.ResidueVariableParts.RangeIndicator

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.AntitoneCoeToNNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ToNNRealOneIntegrableFinsetSumTheory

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

theorem powEqRange_5 (E : LocalResolutionData L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {m F : ℕ} (hF : F ≤ m)
    (h0 : ∀ V j, 0 ≤ σ V j) (h1 : ∀ V j, σ V j ≤ E.A) :
    (E.A : ℝ) ^ 2 * rangeIoi_5 m (E.coneAckMembershipNe (E.logToNNReal σ F)) (E.coneAckMembershipNe (E.logToNNReal σ F)) =
      ∑ V ∈ E.kernelInProof, E.localResolutionData_2 * ∑ j ∈ Finset.range F, σ V j ^ 2 := by
  classical
  have hind : ∀ j μ, (E.framePre_2 j).indicator (1 : ℝ → ℝ) μ =
      ∑ t ∈ E.framePre j, (E.g.tendstoGtElimDistinct t).indicator (1 : ℝ → ℝ) μ := by
    intro j μ
    by_cases h : μ ∈ E.framePre_2 j
    · obtain ⟨t, ht, hμt⟩ : ∃ t ∈ E.framePre j, μ ∈ E.g.tendstoGtElimDistinct t := by
        simpa [LocalResolutionData.framePre_2] using h
      rw [Set.indicator_of_mem h, Finset.sum_eq_single t (fun t' _ ht' => Set.indicator_of_notMem
        (fun h => ht' (iEqJ_2 E.g h hμt)) _) (fun h' => absurd ht h'),
        Set.indicator_of_mem hμt]
    · rw [Set.indicator_of_notMem h]
      refine (Finset.sum_eq_zero fun t ht => Set.indicator_of_notMem (fun hμ => h ?_) _).symm
      simp only [LocalResolutionData.framePre_2, Set.mem_iUnion]
      exact ⟨t, ht, hμ⟩
  have hcard : ∀ j, ((E.framePre j).card : ℝ) = (E.N₁ : ℝ) - 1 := by
    intro j
    have h2 := E.hLe_11
    have e : (j + 1) * E.N₁ - 1 - j * E.N₁ = E.N₁ - 1 := by rw [Nat.add_mul, one_mul]; omega
    rw [LocalResolutionData.framePre, Nat.card_Ico, e, Nat.cast_sub (by omega), Nat.cast_one]
  have hEvalEqMapZero : ∀ j, IntegrableOn (fun μ : ℝ => (E.framePre_2 j).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
    intro j
    simp_rw [hind, Finset.sum_div]
    exact integrable_finset_sum _ fun t _ => ToAlgEquivApplyToLinearEquivApplyTheory.integrableOnIndicator E.g t
  have hpiece : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (E.framePre_2 j).indicator (1 : ℝ → ℝ) μ / μ = E.localResolutionData_2 := by
    intro j
    simp_rw [hind, Finset.sum_div]
    rw [integral_finsetSum _ fun t _ => ToAlgEquivApplyToLinearEquivApplyTheory.integrableOnIndicator E.g t]
    simp_rw [ToAlgEquivApplyToLinearEquivApplyTheory.ioiIndicator]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, LocalResolutionData.localResolutionData_2]
  have hsq : ∀ τ k μ, ((E.coneAckMembershipNe (E.logToNNReal σ F) τ k μ : ℝ≥0) : ℝ) * ((E.coneAckMembershipNe (E.logToNNReal σ F) τ k μ : ℝ≥0) : ℝ) =
      ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, (E.logToNNReal σ F τ j k : ℝ) ^ 2 * (E.framePre_2 j).indicator (1 : ℝ → ℝ) μ := by
    intro τ k μ
    simp only [LocalResolutionData.coneAckMembershipNe, NNReal.coe_sum]
    by_cases hμ : ∃ j₀ ∈ Finset.range E.intermediateFieldAlgebraicClosure, μ ∈ E.framePre_2 j₀
    · obtain ⟨j₀, hMulLeAdd, hIndicatorApply_3⟩ := hμ
      have hz : ∀ b ∈ Finset.range E.intermediateFieldAlgebraicClosure, b ≠ j₀ → μ ∉ E.framePre_2 b :=
        fun b _ hb h => hb (iocIdentity_4 E h hIndicatorApply_3)
      have e1 : ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, ((E.logToNNReal σ F τ j k * (E.framePre_2 j).indicator 1 μ : ℝ≥0) : ℝ) =
          E.logToNNReal σ F τ j₀ k := by
        rw [Finset.sum_eq_single j₀]
        · simp [Set.indicator_apply, hIndicatorApply_3]
        · intro b hb hbj
          simp [Set.indicator_apply, hz b hb hbj]
        · intro h
          exact (h hMulLeAdd).elim
      have e2 : ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, (E.logToNNReal σ F τ j k : ℝ) ^ 2 * (E.framePre_2 j).indicator (1 : ℝ → ℝ) μ =
          (E.logToNNReal σ F τ j₀ k : ℝ) ^ 2 := by
        rw [Finset.sum_eq_single j₀]
        · simp [Set.indicator_apply, hIndicatorApply_3]
        · intro b hb hbj
          simp [Set.indicator_apply, hz b hb hbj]
        · intro h
          exact (h hMulLeAdd).elim
      rw [e1, e2, sq]
    · have hz : ∀ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, μ ∉ E.framePre_2 j := fun j hj h => hμ ⟨j, hj, h⟩
      have e1 : ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, ((E.logToNNReal σ F τ j k * (E.framePre_2 j).indicator 1 μ : ℝ≥0) : ℝ) = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [Set.indicator_apply, hz j hj]
      have e2 : ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, (E.logToNNReal σ F τ j k : ℝ) ^ 2 * (E.framePre_2 j).indicator (1 : ℝ → ℝ) μ =
          0 := Finset.sum_eq_zero fun j hj => by simp [Set.indicator_apply, hz j hj]
      rw [e1, e2, mul_zero]
  have hMulBound_31 : ∀ τ k, ∫ μ in Set.Ioi (0 : ℝ),
      ((E.coneAckMembershipNe (E.logToNNReal σ F) τ k μ : ℝ≥0) : ℝ) * ((E.coneAckMembershipNe (E.logToNNReal σ F) τ k μ : ℝ≥0) : ℝ) / μ =
        ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, (E.logToNNReal σ F τ j k : ℝ) ^ 2 * E.localResolutionData_2 := by
    intro τ k
    have h : (fun μ : ℝ => ((E.coneAckMembershipNe (E.logToNNReal σ F) τ k μ : ℝ≥0) : ℝ) *
        ((E.coneAckMembershipNe (E.logToNNReal σ F) τ k μ : ℝ≥0) : ℝ) / μ) = fun μ =>
        ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, (E.logToNNReal σ F τ j k : ℝ) ^ 2 * ((E.framePre_2 j).indicator (1 : ℝ → ℝ) μ / μ) := by
      funext μ
      rw [hsq, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _
    rw [h, integral_finsetSum _ fun j _ => (hEvalEqMapZero j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hpiece]
  have hθ : ∀ τ j k, (E.A : ℝ) ^ 2 * (E.logToNNReal σ F τ j k : ℝ) ^ 2 =
      if j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ, j) = (τ, j) ∧ k < F then σ (τ, j) k ^ 2 else 0 := by
    intro τ j k
    rw [← mul_pow]
    unfold LocalResolutionData.logToNNReal
    split_ifs with h
    · rw [Real.coe_toNNReal _ (div_nonneg (h0 _ _) E.A.coe_nonneg)]
      rcases eq_or_ne (E.A : ℝ) 0 with hA | hA
      · have h1Impl := h1 (τ, j) k
        rw [hA] at h1Impl ⊢
        have : σ (τ, j) k = 0 := le_antisymm h1Impl (h0 _ _)
        rw [this]
        ring
      · field_simp
    · simp
  have hfix : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.intermediateFieldAlgebraicClosure →
      E.logInProof_8 (E.logInProof_8 x) = E.logInProof_8 x ∧ (E.logInProof_8 x).2 < E.intermediateFieldAlgebraicClosure := by
    rintro ⟨τ', j'⟩ hj'
    have hm := E.hOneBound_2
    have h1 := Nat.mod_add_div (E.intermediateFieldAlgebraicClosure - 1 - j') E.m₁
    have h2 := Nat.mod_lt (E.intermediateFieldAlgebraicClosure - 1 - j') (by omega : 0 < E.m₁)
    rw [mul_comm] at h1
    have hk0Impl : (E.intermediateFieldAlgebraicClosure - 1 - (j' + (E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁ * E.m₁)) / E.m₁ = 0 :=
      Nat.div_eq_of_lt (by simp only at hj'; omega)
    refine ⟨?_, ?_⟩
    · show (E.frameInProof⁻¹ ^ ((E.intermediateFieldAlgebraicClosure - 1 - (j' + (E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁ * E.m₁)) / E.m₁) *
          (E.frameInProof⁻¹ ^ ((E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁) * τ'),
          j' + (E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁ * E.m₁ + (E.intermediateFieldAlgebraicClosure - 1 - (j' + (E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁ * E.m₁)) / E.m₁ * E.m₁) =
        (E.frameInProof⁻¹ ^ ((E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁) * τ', j' + (E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁ * E.m₁)
      rw [hk0Impl, pow_zero, one_mul, zero_mul, add_zero]
    · show j' + (E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁ * E.m₁ < E.intermediateFieldAlgebraicClosure
      simp only at hj'
      omega
  have hILtBase : E.kernelInProof = (Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure).filter (fun x => E.logInProof_8 x = x) := by
    ext x
    simp only [LocalResolutionData.kernelInProof, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hfix y hy).2, (hfix y hy).1⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨x, hx, hx'⟩
  unfold rangeIoi_5 rangeIoi
  simp_rw [hMulBound_31]
  rw [hILtBase, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [Finset.mul_sum, ← mul_assoc, hθ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < E.intermediateFieldAlgebraicClosure := Finset.mem_range.1 hj
  by_cases ht : E.logInProof_8 (τ, j) = (τ, j)
  · simp only [hj', ht, true_and, if_true, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have e : (Finset.range m).filter (· < F) = Finset.range F := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · simp [ht]

end ToNNRealOneIntegrableFinsetSumTheory

end ArtinLSeries.LocalResolutionData.AntitoneCoeToNNRealTheory

end
