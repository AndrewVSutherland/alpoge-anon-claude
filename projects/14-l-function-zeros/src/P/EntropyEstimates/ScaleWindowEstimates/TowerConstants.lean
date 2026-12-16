module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.ResidueVariableParts.RangeIndicator
public import P.GaloisPrimeEstimates.TruncatedTowers.Trunc

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.TruncCoeSumTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.ToAlgEquivApplyToLinearEquivApplyTheory

abbrev coneRange_3 (g : TendstoFinsetSumCondition) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  ZeroFreeHalfPlane.Cone.coneInProof_2 n fun μ => ∑ i ∈ Finset.range g.K, (g.tendstoGtElimDistinct i).indicator 1 μ

theorem rangeIndicator_9 (g : TendstoFinsetSumCondition) (μ : ℝ) :
    ((∑ i ∈ Finset.range g.K, (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) = rangeIndicator_7 g (fun _ => 1) μ := by
  unfold rangeIndicator_7
  rw [NNReal.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [indicatorInProof_3, one_mul]

theorem mulIdentity_1209 (g : TendstoFinsetSumCondition) (μ : ℝ) :
    rangeIndicator_7 g (fun _ => 1) μ * rangeIndicator_7 g (fun _ => 1) μ = rangeIndicator_7 g (fun _ => 1) μ := by
  unfold rangeIndicator_7
  by_cases h : ∃ j ∈ Finset.range g.K, μ ∈ g.tendstoGtElimDistinct j
  · obtain ⟨j, hj, hμ⟩ := h
    have h1 : ∑ i ∈ Finset.range g.K, (1 : ℝ) * (g.tendstoGtElimDistinct i).indicator 1 μ = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [hμ]
      · intro i _ hij
        have : μ ∉ g.tendstoGtElimDistinct i := Set.disjoint_left.1 (disjointInProof_2 g (Ne.symm hij)) hμ
        simp [this]
      · intro hj'; exact absurd hj hj'
    rw [h1]; ring
  · push_neg at h
    have h0 : ∑ i ∈ Finset.range g.K, (1 : ℝ) * (g.tendstoGtElimDistinct i).indicator 1 μ = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [h i hi]
    rw [h0]; ring

theorem coneRangeEqMul (g : TendstoFinsetSumCondition) (n : ℕ) :
    rangeIoi n (coneRange_3 g n) (coneRange_3 g n) = n * (g.K * g.η) := by
  unfold rangeIoi
  have h : ∀ m ∈ Finset.range n,
      ∫ μ in Set.Ioi (0 : ℝ), ((coneRange_3 g n m μ : ℝ≥0) : ℝ) * coneRange_3 g n m μ / μ = g.K * g.η := by
    intro m hm
    have hm' : m < n := Finset.mem_range.1 hm
    have e : (fun μ => ((coneRange_3 g n m μ : ℝ≥0) : ℝ) * coneRange_3 g n m μ / μ) =
        fun μ => rangeIndicator_7 g (fun _ => 1) μ / μ := by
      funext μ
      simp only [coneRange_3, ZeroFreeHalfPlane.Cone.coneInProof_2, if_pos hm']
      rw [rangeIndicator_9, mulIdentity_1209]
    rw [e, ioiEqRange]
    simp [mul_comm]
  rw [Finset.sum_congr rfl h]
  simp

theorem coneRangeEqMul_2 (g : TendstoFinsetSumCondition) (n : ℕ) : rangeIoi_2 n (coneRange_3 g n) = n * (g.K * g.η) := by
  unfold rangeIoi_2
  have h : ∀ m ∈ Finset.range n,
      ∫ μ in Set.Ioi (0 : ℝ), ((coneRange_3 g n m μ : ℝ≥0) : ℝ) / μ = g.K * g.η := by
    intro m hm
    have hm' : m < n := Finset.mem_range.1 hm
    have e : (fun μ => ((coneRange_3 g n m μ : ℝ≥0) : ℝ) / μ) = fun μ => rangeIndicator_7 g (fun _ => 1) μ / μ := by
      funext μ
      simp only [coneRange_3, ZeroFreeHalfPlane.Cone.coneInProof_2, if_pos hm']
      rw [rangeIndicator_9]
    rw [e, ioiEqRange]
    simp [mul_comm]
  rw [Finset.sum_congr rfl h]
  simp

def towerConstants_8 (g : TendstoFinsetSumCondition) (n : ℕ) : TowerConstantsImpl g g.K where
  finiteTypeEqSpec := fun i => if i < g.K then n else 0
  anti := by
    intro i j hij
    try dsimp only
    split_ifs <;> omega
  flat := by
    intro i hi
    try dsimp only
    split_ifs <;> omega
  zero := by
    intro i hi
    try dsimp only
    rw [if_neg (by omega)]

theorem towerConstantsLeN (g : TendstoFinsetSumCondition) (n : ℕ) : (towerConstants_8 g n).n ≤ n := by
  unfold TowerConstantsImpl.n towerConstants_8
  try dsimp only
  split_ifs <;> omega

theorem towerConstantsEqN (g : TendstoFinsetSumCondition) (n : ℕ) {i : ℕ} (hi : i < g.K) :
    ((towerConstants_8 g n).trunc (towerConstants_8 g n).n).f i = n := by
  have hK : 0 < g.K := by omega
  show min (if i < g.K then n else 0) (if 0 < g.K then n else 0) -
    min (if i + g.K < g.K then n else 0) (if 0 < g.K then n else 0) = n
  rw [if_pos hi, if_pos hK, if_neg (by omega)]
  simp

theorem towerConstantsEqConeRange (g : TendstoFinsetSumCondition) (n : ℕ) :
    ((towerConstants_8 g n).trunc (towerConstants_8 g n).n).of_applyInProof = coneRange_3 g n := by
  funext m μ
  rw [show ((towerConstants_8 g n).trunc (towerConstants_8 g n).n).of_applyInProof m μ = ∑ i ∈ Finset.range g.K,
      if m < ((towerConstants_8 g n).trunc (towerConstants_8 g n).n).f i then 1 * (g.tendstoGtElimDistinct i).indicator 1 μ else 0 from rfl]
  by_cases hmn : m < n
  · simp only [coneRange_3, ZeroFreeHalfPlane.Cone.coneInProof_2, if_pos hmn]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [towerConstantsEqN g n (Finset.mem_range.1 hi), if_pos hmn, one_mul]
  · simp only [coneRange_3, ZeroFreeHalfPlane.Cone.coneInProof_2, if_neg hmn, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [towerConstantsEqN g n (Finset.mem_range.1 hi), if_neg hmn]

end ArtinLSeries.Filter.TruncCoeSumTheory
