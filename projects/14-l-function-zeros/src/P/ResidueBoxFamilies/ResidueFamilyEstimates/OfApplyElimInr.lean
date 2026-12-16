module

public import P.GaloisGaussianGeometry.PartitionStepFunctions.OfApply

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.IsChainSetIntegralCongrFunTheory

open ArithmeticProofFramework ArithmeticProofFramework.ClassDefReducibilityWarnTheory RadialMetricAction

variable {K : Type} [Field K] (A : GaussianGeometry K) {I : Finset MixedAlphabetIndex} (Y : ℕ → SamplePartition MixedAlphabetIndex) (n : ℕ)

def elimInr_85 (w : Fin (n + 1) → ℝ) : List (SamplePartition MixedAlphabetIndex × ℝ) :=
  List.ofFn fun k => (Y (Fin.rev k : ℕ), w k)

variable {Y n}

theorem isChainLeRange (anti : Antitone Y) : IsChain (· ≤ ·) (Set.range Y) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  rcases le_total i j with h | h
  · exact Or.inr (anti h)
  · exact Or.inl (anti h)

theorem rangeMembership_45 (w : Fin (n + 1) → ℝ) : ∀ p ∈ elimInr_85 Y n w, p.1 ∈ Set.range Y := by
  intro p hp
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
  exact ⟨_, rfl⟩

theorem valuationConditionElimInr_2 (hon : ∀ i, (Y i).IsSupportedOn I) (anti : Antitone Y) {w : Fin (n + 1) → ℝ}
    (hw : ∀ k, 0 ≤ w k) : ValuationCondition I (elimInr_85 Y n w) := by
  refine ⟨List.pairwise_ofFn.2 fun i j hij => anti ?_, fun p hp => ?_⟩
  · exact Fin.le_def.1 (Fin.rev_lt_rev.2 hij).le
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
    exact ⟨hon _, hw k⟩

theorem sumEqRev (w : Fin (n + 1) → ℝ) (r : ℝ) :
    sumInProof_13 I (elimInr_85 Y n w) r = ∑ k, if r ≤ partitionEntropy I (Y (Fin.rev k : ℕ)) then w k else 0 := by
  rw [sumInProof_13, elimInr_85, List.map_ofFn, List.sum_ofFn]
  rfl

theorem sumIdentity_457 (w v : Fin (n + 1) → ℝ) (r : ℝ) :
    sumInProof_13 I (elimInr_85 Y n (w + v)) r = sumInProof_13 I (elimInr_85 Y n w) r + sumInProof_13 I (elimInr_85 Y n v) r := by
  rw [sumEqRev, sumEqRev, sumEqRev, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem sumIdentity_534 (c : ℝ) (w : Fin (n + 1) → ℝ) (r : ℝ) :
    sumInProof_13 I (elimInr_85 Y n fun k => c * w k) r = c * sumInProof_13 I (elimInr_85 Y n w) r := by
  rw [sumEqRev, sumEqRev, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem sumNonneg_9 {w : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (r : ℝ) :
    0 ≤ sumInProof_13 I (elimInr_85 Y n w) r := by
  rw [sumEqRev]
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> simp [hw k]

theorem sumBound_231 {w : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (r : ℝ) :
    sumInProof_13 I (elimInr_85 Y n w) r ≤ ∑ k, w k := by
  rw [sumEqRev]
  exact Finset.sum_le_sum fun k _ => by split_ifs <;> simp [hw k]

theorem measurableGtSum_4 (w : Fin (n + 1) → ℝ) :
    Measurable fun r => sumInProof_13 I (elimInr_85 Y n w) r := by
  simp_rw [sumEqRev]
  exact Finset.measurable_sum _ fun k _ => Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem integrableOnGtSum_2 {w v : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (hvImpl : ∀ k, 0 ≤ v k) (L : ℝ) :
    IntegrableOn (fun r => sumInProof_13 I (elimInr_85 Y n w) r * sumInProof_13 I (elimInr_85 Y n v) r) (Ioc 0 L) := by
  refine Measure.integrableOn_of_bounded (M := (∑ k, w k) * ∑ k, v k) measure_Ioc_lt_top.ne
    ((measurableGtSum_4 w).mul (measurableGtSum_4 v)).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sumNonneg_9 hw r) (sumNonneg_9 hvImpl r))]
  exact mul_le_mul (sumBound_231 hw r) (sumBound_231 hvImpl r) (sumNonneg_9 hvImpl r)
    (Finset.sum_nonneg fun k _ => hw k)

variable (Y n)

def ofApplyElimInr (w : Fin (n + 1) → ℝ) : A.M.F := A.F (of_applyInProof (elimInr_85 Y n w))

variable {Y n}

theorem matrixEqIoc_2 (hon : ∀ i, (Y i).IsSupportedOn I) (anti : Antitone Y) {w v : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hvImpl : ∀ k, 0 ≤ v k) : conePairing (ofApplyElimInr A Y n w) (ofApplyElimInr A Y n v) =
      ∫ r in Ioc 0 (partitionEntropy I (coordinatePartition I)), sumInProof_13 I (elimInr_85 Y n w) r * sumInProof_13 I (elimInr_85 Y n v) r :=
  matrixEqIoc A (isChainLeRange anti) (valuationConditionElimInr_2 hon anti hw) (valuationConditionElimInr_2 hon anti hvImpl) (rangeMembership_45 w)
    (rangeMembership_45 v)

theorem matrixIdentity_875 (hon : ∀ i, (Y i).IsSupportedOn I) (anti : Antitone Y) {u w v : Fin (n + 1) → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hw : ∀ k, 0 ≤ w k) (hvImpl : ∀ k, 0 ≤ v k) :
    conePairing (ofApplyElimInr A Y n u) (ofApplyElimInr A Y n (w + v)) = conePairing (ofApplyElimInr A Y n u) (ofApplyElimInr A Y n w) + conePairing (ofApplyElimInr A Y n u) (ofApplyElimInr A Y n v) := by
  have hwv : ∀ k, 0 ≤ (w + v) k := fun k => add_nonneg (hw k) (hvImpl k)
  rw [matrixEqIoc_2 A hon anti hu hwv, matrixEqIoc_2 A hon anti hu hw, matrixEqIoc_2 A hon anti hu hvImpl,
    ← integral_add (integrableOnGtSum_2 hu hw _) (integrableOnGtSum_2 hu hvImpl _)]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  simp only [sumIdentity_457, mul_add]

theorem matrixIdentity_1230 (hon : ∀ i, (Y i).IsSupportedOn I) (anti : Antitone Y) {u w : Fin (n + 1) → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hw : ∀ k, 0 ≤ w k) (c : ℝ≥0) :
    conePairing (ofApplyElimInr A Y n u) (ofApplyElimInr A Y n fun k => c * w k) = c * conePairing (ofApplyElimInr A Y n u) (ofApplyElimInr A Y n w) := by
  have algebraMapInProof_149 : ∀ k, 0 ≤ c * w k := fun k => mul_nonneg c.2 (hw k)
  rw [matrixEqIoc_2 A hon anti hu algebraMapInProof_149, matrixEqIoc_2 A hon anti hu hw, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  simp only [sumIdentity_534]
  ring

theorem valueNonneg_181 {X : Type*} [MetricSpace X] [RadialMetricAction X] (x : X) : 0 ≤ radius x := by
  unfold radius; exact dist_nonneg

theorem matrixEqZero_175 {X : Type*} [MetricSpace X] [RadialMetricAction X] (p : X) : conePairing 0 p = 0 := by
  rw [matrixIdentity, matrixEqZero_128]

theorem existsAddNonnegMatrixIdentity (hon : ∀ i, (Y i).IsSupportedOn I) (anti : Antitone Y) (adjoinLeSubmodule : ∀ i, n ≤ i → Y i = Y n) :
    ∃ 𝒦 : Set A.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ ∀ i, A.F (PartitionPath.F (Y i)) ∈ 𝒦 := by
  have prodIdentityIdentity_2 : ∀ {w v : Fin (n + 1) → ℝ}, (∀ k, 0 ≤ w k) → (∀ k, 0 ≤ v k) →
      ofApplyElimInr A Y n w ⊞₂ ofApplyElimInr A Y n v = ofApplyElimInr A Y n (w + v) := by
    intro w v hw hvImpl
    have hwv : ∀ k, 0 ≤ (w + v) k := fun k => add_nonneg (hw k) (hvImpl k)
    have hAntiIdentity_3 := matrixIdentity_875 A hon anti hwv hw hvImpl
    have hMatrixIdentityIdentity_13 := matrixIdentity_875 A hon anti hw hw hvImpl
    have hMatrixIdentityIdentity_11 := matrixIdentity_875 A hon anti hvImpl hw hvImpl
    have c₁ := matrixIdentity (ofApplyElimInr A Y n (w + v)) (ofApplyElimInr A Y n w)
    have c₂ := matrixIdentity (ofApplyElimInr A Y n (w + v)) (ofApplyElimInr A Y n v)
    have c₃ := matrixIdentity (ofApplyElimInr A Y n v) (ofApplyElimInr A Y n w)
    have hsq : radius (ofApplyElimInr A Y n w ⊞₂ ofApplyElimInr A Y n v) ^ 2 =
        conePairing (ofApplyElimInr A Y n (w + v)) (ofApplyElimInr A Y n w) + conePairing (ofApplyElimInr A Y n (w + v)) (ofApplyElimInr A Y n v) := by
      rw [powEqMatrix, ← matrixEqPow, ← matrixEqPow]
      linarith
    have hn : radius (ofApplyElimInr A Y n (w + v)) ^ 2 = radius (ofApplyElimInr A Y n w ⊞₂ ofApplyElimInr A Y n v) ^ 2 := by
      rw [← matrixEqPow, hAntiIdentity_3, hsq]
    exact (wIdentity ((sq_eq_sq₀ (valueNonneg_181 _) (valueNonneg_181 _)).1 hn).le hsq.le).symm
  refine ⟨{y | ∃ w : Fin (n + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ y = ofApplyElimInr A Y n w}, ⟨?_, ?_, ?_, ?_⟩, fun i => ?_⟩
  · refine ⟨0, fun _ => le_rfl, xEqY ?_ ?_⟩
    · rw [matrixEqZero_175, matrixEqZero_175]
    · rw [matrixEqZero_175, matrixEqIoc_2 A hon anti (w := 0) (v := 0) (fun _ => le_rfl) (fun _ => le_rfl)]
      simp [sumEqRev]
  · rintro a _ ⟨w, hw, rfl⟩
    have haw : ∀ k, 0 ≤ (a : ℝ) * w k := fun k => mul_nonneg a.2 (hw k)
    refine ⟨fun k => a * w k, haw, xEqY ?_ ?_⟩
    · rw [matrixIdentity_4, matrixIdentity, matrixIdentity_4, matrixIdentity_4, matrixIdentity_1230 A hon anti hw hw a]
    · rw [matrixIdentity_1230 A hon anti haw hw a, matrixIdentity, matrixIdentity_1230 A hon anti hw hw a, matrixIdentity_4,
        matrixIdentity_1230 A hon anti hw hw a]
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨v, hvImpl, rfl⟩
    exact ⟨w + v, fun k => add_nonneg (hw k) (hvImpl k), prodIdentityIdentity_2 hw hvImpl⟩
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨v, hvImpl, rfl⟩ _ ⟨u, hu, rfl⟩
    rw [prodIdentityIdentity_2 hw hvImpl]
    exact matrixIdentity_875 A hon anti hu hw hvImpl
  · have hj : min i n < n + 1 := Nat.lt_succ_of_le (min_le_right i n)
    set k : Fin (n + 1) := Fin.rev ⟨min i n, hj⟩ with hk
    have hValuationEqBy_4 : Y (Fin.rev k : ℕ) = Y i := by
      rw [hk, Fin.rev_rev]
      rcases le_total i n with h | h
      · simp [min_eq_left h]
      · simp only [min_eq_right h]
        exact (adjoinLeSubmodule i h).symm
    have he : ∀ k', 0 ≤ (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) k' := fun k' => by
      rw [Pi.single_apply]; split_ifs <;> norm_num
    refine ⟨Pi.single k 1, he, ?_⟩
    have hl : ∀ r, sumInProof_13 I [(Y i, 1)] r = sumInProof_13 I (elimInr_85 Y n (Pi.single k 1)) r := by
      intro r
      rw [sumEqRev, Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp), hValuationEqBy_4]
      simp [sumInProof_13]
    have hg : ValuationCondition I [(Y i, 1)] := ⟨List.pairwise_singleton _ _, by simp [hon i]⟩
    have hm : ∀ p ∈ [(Y i, (1 : ℝ))], p.1 ∈ Set.range Y := by simp
    have hS := isChainLeRange anti
    have hg' := valuationConditionElimInr_2 hon anti he
    rw [ofApplyIdentity_9]
    unfold ofApplyElimInr
    apply xEqY
    · rw [matrixEqIoc A hS hg hg hm hm, matrixEqIoc A hS hg hg' hm (rangeMembership_45 _)]
      simp_rw [hl]
    · rw [matrixEqIoc A hS hg' hg' (rangeMembership_45 _) (rangeMembership_45 _), matrixEqIoc A hS hg hg' hm (rangeMembership_45 _)]
      simp_rw [hl]

end ArtinLSeries.ShiftedCoefficientFamilies.IsChainSetIntegralCongrFunTheory
