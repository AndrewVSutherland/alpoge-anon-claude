module
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.ArtinLSeriesLocalResolutionData
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.AddIdentity
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.NLeMHantiTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace DvdNotUnitWellFoundedDvdNotUnitTheory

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

theorem iocIdentity_4 (E : LocalResolutionData L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.framePre_2 j) (h' : μ ∈ E.framePre_2 j') :
    j = j' := by
  simp only [LocalResolutionData.framePre_2, Set.mem_iUnion, exists_prop] at h h'
  obtain ⟨t, ht, hμt⟩ := h
  obtain ⟨t', ht', hNotLtOfGt⟩ := h'
  rw [iEqJ_2 E.g hμt hNotLtOfGt] at ht
  exact framePre_3 E ht ht'

theorem framePreIff (E : LocalResolutionData L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.tendstoGtElimDistinct i) :
    μ ∈ E.framePre_2 j ↔ i ∈ E.framePre j := by
  simp only [LocalResolutionData.framePre_2, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    rwa [iEqJ_2 E.g hμ hμt]
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem tStrictBound (E : LocalResolutionData L) {j t : ℕ} (hj : j < E.intermediateFieldAlgebraicClosure) (ht : t ∈ E.framePre j) : t < E.g.K := by
  simp only [LocalResolutionData.framePre, Finset.mem_Ico] at ht
  rw [E.valuationIdentityIdentity_5]
  have h1 : (j + 1) * E.N₁ ≤ E.N₁ * E.intermediateFieldAlgebraicClosure := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj)
  exact lt_of_lt_of_le ht.2 ((Nat.sub_le _ _).trans h1)

theorem measurableSetInProof_5 (E : LocalResolutionData L) (j : ℕ) : MeasurableSet (E.framePre_2 j) := by
  unfold LocalResolutionData.framePre_2
  exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)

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

theorem subringInProof_53 (E : LocalResolutionData L) {v : PrimesResLargeErrData L} {m : ℕ} (hvImpl : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) : MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.coneAckMembershipNe v) := by
  intro τ
  refine ⟨⟨fun k => ?_, ⟨1, fun k μ => oneBound_91 E hvImpl τ k μ⟩, fun k μ => ?_, fun k hk => ?_⟩,
    localResolutionDataSumCongr E v τ, fun k μ => oneBound_91 E hvImpl τ k μ⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, v τ j k * (E.framePre_2 j).indicator 1 μ)
    exact Finset.measurable_sum _
      (fun j _ => (measurable_one.indicator (measurableSetInProof_5 E j)).const_mul _)
  · simp only [LocalResolutionData.coneAckMembershipNe]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hanti τ j k) (zero_le))
  · funext μ
    have h0 : ∀ j, v τ j k = 0 := fun j => hm τ j k hk
    simp only [LocalResolutionData.coneAckMembershipNe, h0, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

theorem idealInclusionBound_3 (E : LocalResolutionData L) {v : PrimesResLargeErrData L} {g : MvPolynomialSubringCondition L} (hvImpl : ∀ τ j k, v τ j k ≤ 1)
    (h0 : ∀ τ j k, ¬ k < g τ j → v τ j k = 0) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.coneAckMembershipNe v τ k μ ≤ E.idealInclusion g τ k μ := by
  classical
  simp only [LocalResolutionData.coneAckMembershipNe, LocalResolutionData.idealInclusion]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases hk : k < g τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left (zero_le) (hvImpl τ j k)
  · rw [if_neg hk, h0 τ j k hk, zero_mul]

theorem logIdentity_52 (E : LocalResolutionData L) (x : (L ≃ₐ[ℚ] L) × ℕ) : E.logInProof_8 (E.logInProof_8 x) = E.logInProof_8 x := by
  have hm := E.hOneBound_2
  have h1 := Nat.div_add_mod' (E.intermediateFieldAlgebraicClosure - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.intermediateFieldAlgebraicClosure - 1 - x.2) (show E.m₁ > 0 by omega)
  have h3 := Nat.div_mul_le_self (E.intermediateFieldAlgebraicClosure - 1 - x.2) E.m₁
  have h0 : (E.intermediateFieldAlgebraicClosure - 1 - (x.2 + (E.intermediateFieldAlgebraicClosure - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0 := by
    apply Nat.div_eq_of_lt
    omega
  show (E.frameInProof⁻¹ ^ ((E.intermediateFieldAlgebraicClosure - 1 - (x.2 + (E.intermediateFieldAlgebraicClosure - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁) *
      (E.frameInProof⁻¹ ^ ((E.intermediateFieldAlgebraicClosure - 1 - x.2) / E.m₁) * x.1),
    x.2 + (E.intermediateFieldAlgebraicClosure - 1 - x.2) / E.m₁ * E.m₁ + (E.intermediateFieldAlgebraicClosure - 1 - (x.2 + (E.intermediateFieldAlgebraicClosure - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ * E.m₁) =
      (E.frameInProof⁻¹ ^ ((E.intermediateFieldAlgebraicClosure - 1 - x.2) / E.m₁) * x.1, x.2 + (E.intermediateFieldAlgebraicClosure - 1 - x.2) / E.m₁ * E.m₁)
  rw [h0, pow_zero, one_mul, zero_mul, add_zero]

theorem logStrictBound_9 (E : LocalResolutionData L) {x : (L ≃ₐ[ℚ] L) × ℕ} (hx : x.2 < E.intermediateFieldAlgebraicClosure) : (E.logInProof_8 x).2 < E.intermediateFieldAlgebraicClosure := by
  have h3 := Nat.div_mul_le_self (E.intermediateFieldAlgebraicClosure - 1 - x.2) E.m₁
  show x.2 + (E.intermediateFieldAlgebraicClosure - 1 - x.2) / E.m₁ * E.m₁ < E.intermediateFieldAlgebraicClosure
  omega

end DvdNotUnitWellFoundedDvdNotUnitTheory

end ArtinLSeries.LocalResolutionData.NLeMHantiTheory
