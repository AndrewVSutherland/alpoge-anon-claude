module
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework

def TendstoFinsetSumCondition.leRfl (g : TendstoFinsetSumCondition) (i₀ i₁ : ℕ) : DepTauCardDepData g where
  φ := fun _ => 1
  f := fun i => if i₀ ≤ i ∧ i < i₁ then 1 else 0
  hOneBound_4 := fun _ => le_rfl
  φ_one := fun _ _ => rfl

def TowerConstantsImpl.cardBoundLeRfl {g : TendstoFinsetSumCondition} {L : ℕ} (t : TowerConstantsImpl g L) (iA : ℕ) : DepTauCardDepData g where
  φ := fun _ => 1
  f := fun i => if i < iA then t.cardBound_2 i else 0
  hOneBound_4 := fun _ => le_rfl
  φ_one := fun _ _ => rfl

theorem TendstoFinsetSumCondition.disjointInProof_10 (g : TendstoFinsetSumCondition) {i j : ℕ} (h : i ≠ j) : Disjoint (g.tendstoGtElimDistinct i) (g.tendstoGtElimDistinct j) := by
  wlog hij : i < j generalizing i j
  · exact (this (Ne.symm h) (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h))).symm
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hx hx'
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    apply mul_le_mul_of_nonneg_right _ g.hValuePos_2.le
    exact_mod_cast hij
  have : g.β * Real.exp (((i : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.hValuePos.le
  linarith [hx.2, hx'.1]

theorem TendstoFinsetSumCondition.rangeIdentity_94 (g : TendstoFinsetSumCondition) (p : ℕ → Prop) [DecidablePred p] (c : ℕ → ℝ≥0) {i₀ : ℕ}
    (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i₀) :
    ∑ i ∈ Finset.range g.K, (if p i then c i * (g.tendstoGtElimDistinct i).indicator 1 μ else 0) = if p i₀ then c i₀ else 0 := by
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro b _ hb
    have : μ ∉ g.tendstoGtElimDistinct b := fun h' => Set.disjoint_left.mp (g.disjointInProof_10 hb) h' hμ
    simp [Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

theorem TendstoFinsetSumCondition.rangeEqZero_5 (g : TendstoFinsetSumCondition) (p : ℕ → Prop) [DecidablePred p] (c : ℕ → ℝ≥0) {μ : ℝ}
    (hμ : ∀ i < g.K, μ ∉ g.tendstoGtElimDistinct i) :
    ∑ i ∈ Finset.range g.K, (if p i then c i * (g.tendstoGtElimDistinct i).indicator 1 μ else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  simp [Set.indicator_of_notMem (hμ i (Finset.mem_range.mp hi))]

theorem TendstoFinsetSumCondition.leRflEqIcoIndicator (g : TendstoFinsetSumCondition) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) :
    (g.leRfl i₀ i₁).of_applyInProof = g.icoIndicator i₀ i₁ := by
  funext m μ
  simp only [DepTauCardDepData.of_applyInProof, TendstoFinsetSumCondition.icoIndicator, TendstoFinsetSumCondition.leRfl, one_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [if_true]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨_, h'⟩
      by_contra hc
      rw [if_neg hc] at h'
      exact lt_irrefl 0 h'
    · rintro ⟨h₀, h₁⟩
      exact ⟨lt_of_lt_of_le h₁ h, by rw [if_pos ⟨h₀, h₁⟩]; exact Nat.one_pos⟩
  · rw [if_neg (Nat.pos_iff_ne_zero.mp hm)]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    split_ifs <;> omega

theorem TowerConstantsImpl.ofApplyIdentity {g : TendstoFinsetSumCondition} {L : ℕ} (t : TowerConstantsImpl g L) {iA : ℕ} (h : iA ≤ g.K) :
    (t.cardBoundLeRfl iA).of_applyInProof = t.rangeCardBound iA := by
  funext m μ
  simp only [DepTauCardDepData.of_applyInProof, TowerConstantsImpl.rangeCardBound, TowerConstantsImpl.cardBoundLeRfl, one_mul]
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have hz : ∑ i ∈ Finset.Ico iA g.K, (if m < (if i < iA then t.cardBound_2 i else 0) then
      (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ≥0) μ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (Finset.mem_Ico.mp hi).1.not_gt]
    simp
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [if_pos (Finset.mem_range.mp hi)]

theorem DepTauCardDepData.ofApply_2 {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) : g.LamCondition S.of_applyInProof := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · exact (g.rangeIdentity_94 (fun i => m < S.f i) S.φ hi hμ).trans
      (g.rangeIdentity_94 (fun i => m < S.f i) S.φ hi hμ').symm
  · exact g.rangeEqZero_5 (fun i => m < S.f i) S.φ hμ

theorem DepTauCardDepData.ofApplyLeOne {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) (m : ℕ) (μ : ℝ) : S.of_applyInProof m μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i, hi, hμ⟩ := h
    calc S.of_applyInProof m μ = (if m < S.f i then S.φ i else 0) :=
          g.rangeIdentity_94 (fun i => m < S.f i) S.φ hi hμ
      _ ≤ 1 := by
          split_ifs
          · exact S.hOneBound_4 i
          · exact zero_le_one
  · push_neg at h
    calc S.of_applyInProof m μ = 0 := g.rangeEqZero_5 (fun i => m < S.f i) S.φ h
      _ ≤ 1 := zero_le_one

theorem DepTauCardDepData.measurableConditionOfApply {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) {n : ℕ} (h : ∀ i, S.f i ≤ n) : MeasurableCondition n S.of_applyInProof := by
  refine ⟨fun m => ?_, ⟨1, S.ofApplyLeOne⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold DepTauCardDepData.of_applyInProof
    apply Finset.measurable_sum
    intro i _
    by_cases hc : m < S.f i
    · simp only [hc, if_true]
      exact (Measurable.indicator measurable_const measurableSet_Ioc).const_mul _
    · simp only [hc, if_false]
      exact measurable_const
  · unfold DepTauCardDepData.of_applyInProof
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    all_goals first | exact le_rfl | positivity | omega
  · funext μ
    unfold DepTauCardDepData.of_applyInProof
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg (by have := h i; omega)]

theorem icoIndicatorIdentity {g : TendstoFinsetSumCondition} {L : ℕ} (t : TowerConstantsImpl g L) {iA tA : ℕ} (hK : g.K ≤ 2 * L)
    (hL : L ≤ iA) (hIABound : iA ≤ tA) (htA : tA ≤ g.K) (h1 : ∀ i, iA ≤ i → i < tA → t.finiteTypeEqSpec i = 1)
    (h0 : ∀ i, tA ≤ i → t.finiteTypeEqSpec i = 0) : g.icoIndicator iA tA + t.rangeCardBound iA = t.rangeCardBound g.K := by
  funext m μ
  simp only [Pi.add_apply, TowerConstantsImpl.rangeCardBound, TendstoFinsetSumCondition.icoIndicator]
  rw [← Finset.sum_range_add_sum_Ico _ (hIABound.trans htA), add_comm]
  congr 1
  have complexInProof_14 : ∀ i ∈ Finset.Ico iA g.K, t.cardBound_2 i = if i < tA then 1 else 0 := by
    intro i hi
    obtain ⟨hi1, hi2Impl⟩ := Finset.mem_Ico.mp hi
    have hz : t.finiteTypeEqSpec (i + L) = 0 := t.zero _ (by omega)
    simp only [TowerConstantsImpl.cardBound_2, hz, Nat.sub_zero]
    split_ifs with hc
    · exact h1 i hi1 hc
    · exact h0 i (not_lt.mp hc)
  have hsum : ∑ i ∈ Finset.Ico iA g.K, (if m < t.cardBound_2 i then (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ≥0) μ else 0) =
      ∑ i ∈ Finset.Ico iA g.K,
        (if m < (if i < tA then 1 else 0) then (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ≥0) μ else 0) :=
    Finset.sum_congr rfl fun i hi => by rw [complexInProof_14 i hi]
  rw [hsum, ← Finset.sum_Ico_consecutive _ hIABound htA]
  have hAddBound_17 : ∑ i ∈ Finset.Ico tA g.K,
      (if m < (if i < tA then 1 else 0) then (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ≥0) μ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (Finset.mem_Ico.mp hi).1.not_gt, if_neg (Nat.not_lt_zero m)]
  rw [hAddBound_17, add_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [if_pos rfl]
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (Finset.mem_Ico.mp hi).2, if_pos Nat.one_pos]
  · rw [if_neg (Nat.pos_iff_ne_zero.mp hm)]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    split_ifs <;> omega

end ZeroFreeHalfPlane
