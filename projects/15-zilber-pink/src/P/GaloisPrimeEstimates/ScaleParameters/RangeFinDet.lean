module

public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework MeasureTheory

def finDet (g : TendstoFinsetSumCondition) (S : DepTauCardDepData g) (hi s : ℝ) (P : ℕ) (i : ℕ) : ℝ :=
  if S.φ i ≠ 0 ∧ S.f i ≠ 0 ∧ 3 * hi / P ≤ g.β * Real.exp (i * g.η) then
    min (g.β * Real.exp (i * g.η)) (s / S.f i)
  else 0

def rangeFinDet (g : TendstoFinsetSumCondition) (S : DepTauCardDepData g) (hi s : ℝ) (P : ℕ) (matrixInProof_19 : ℝ) (k : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => ∑ i ∈ Finset.range g.K,
    ((((S.f i - (m + k) : ℕ) : ℝ) * finDet g S hi s P i / matrixInProof_19).toNNReal) * (g.tendstoGtElimDistinct i).indicator 1 μ

private theorem iEqJ_2 {g : TendstoFinsetSumCondition} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendstoGtElimDistinct i) (hj : μ ∈ g.tendstoGtElimDistinct j) :
    i = j := by
  have key : ∀ a b : ℕ, μ ∈ g.tendstoGtElimDistinct a → μ ∈ g.tendstoGtElimDistinct b → a < b → False := by
    intro a b ha hb hab
    have h1 : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η := by
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.hValuePos_2.le
    have h2 : g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.hValuePos.le
    simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j hi hj h).elim
  · exact h
  · exact (key j i hj hi h).elim

private theorem rangeIdentity_137 {R : Type*} [Semiring R] {g : TendstoFinsetSumCondition} (c : ℕ → R) {j : ℕ} (hj : j < g.K)
    {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct j) :
    ∑ i ∈ Finset.range g.K, c i * (g.tendstoGtElimDistinct i).indicator 1 μ = c j := by
  rw [Finset.sum_eq_single j]
  · simp [hμ]
  · intro i _ hij
    have : μ ∉ g.tendstoGtElimDistinct i := fun h => hij (iEqJ_2 h hμ)
    simp [this]
  · intro h
    exact absurd (Finset.mem_range.mpr hj) h

private theorem rangeEqZero_14 {R : Type*} [Semiring R] {g : TendstoFinsetSumCondition} (c : ℕ → R) {μ : ℝ}
    (h : ∀ i < g.K, μ ∉ g.tendstoGtElimDistinct i) :
    ∑ i ∈ Finset.range g.K, c i * (g.tendstoGtElimDistinct i).indicator 1 μ = 0 :=
  Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

private theorem finDetNonneg (g : TendstoFinsetSumCondition) (S : DepTauCardDepData g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    0 ≤ finDet g S hi s P i := by
  unfold finDet
  split_ifs
  · exact le_min (mul_pos g.hValuePos (Real.exp_pos _)).le (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

private theorem finDetLeS (g : TendstoFinsetSumCondition) (S : DepTauCardDepData g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    (S.f i : ℝ) * finDet g S hi s P i ≤ s := by
  unfold finDet
  split_ifs with h
  · have hf : (0 : ℝ) < S.f i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.2.1)
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hf.le).trans (le_of_eq (by field_simp))
  · simpa using hs

theorem measurableConditionLeOne (n : ℕ) (g : TendstoFinsetSumCondition) (P : Nat.Primes) (S : DepTauCardDepData g) (hi : ℝ) (hf : ∀ i, S.f i ≤ n)
    {s matrixInProof_19 : ℝ} (hs : 0 ≤ s) (isCoprimeAlgebraMap_2 : s ≤ matrixInProof_19) (k : ℕ) :
    MeasurableCondition n (rangeFinDet g S hi s P matrixInProof_19 k) ∧ g.LamCondition (rangeFinDet g S hi s P matrixInProof_19 k) ∧
      ∀ m μ, rangeFinDet g S hi s P matrixInProof_19 k m μ ≤ 1 := by
  have hMatrixNonneg_3 : 0 ≤ matrixInProof_19 := hs.trans isCoprimeAlgebraMap_2
  have hle : ∀ m μ, rangeFinDet g S hi s P matrixInProof_19 k m μ ≤ 1 := by
    intro m μ
    have hcoefImpl : ∀ i, ((((S.f i - (m + k) : ℕ) : ℝ) * finDet g S hi s P i / matrixInProof_19).toNNReal) ≤ 1 := by
      intro i
      rw [Real.toNNReal_le_one]
      refine div_le_one_of_le₀ ?_ hMatrixNonneg_3
      have h1 : ((S.f i - (m + k) : ℕ) : ℝ) ≤ S.f i := by exact_mod_cast Nat.sub_le _ _
      calc ((S.f i - (m + k) : ℕ) : ℝ) * finDet g S hi s P i
          ≤ S.f i * finDet g S hi s P i :=
            mul_le_mul_of_nonneg_right h1 (finDetNonneg g S hi hs P i)
        _ ≤ s := finDetLeS g S hi hs P i
        _ ≤ matrixInProof_19 := isCoprimeAlgebraMap_2
    unfold rangeFinDet
    by_cases h : ∃ j < g.K, μ ∈ g.tendstoGtElimDistinct j
    · obtain ⟨j, hj, hμ⟩ := h
      rw [rangeIdentity_137 (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * finDet g S hi s P i / matrixInProof_19).toNNReal))
        hj hμ]
      exact hcoefImpl j
    · push Not at h
      rw [rangeEqZero_14 _ h]
      exact zero_le_one
  refine ⟨⟨fun m => ?_, ⟨1, hle⟩, fun m μ => ?_, fun m hm => ?_⟩, ⟨fun m i hILeK μ hμ μ' hμ' => ?_, fun m μ h => ?_⟩, hle⟩
  · unfold rangeFinDet
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (measurable_const.indicator (by simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct]; exact measurableSet_Ioc))
  · unfold rangeFinDet
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right ?_ hMatrixNonneg_3))
      (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (finDetNonneg g S hi hs P i)
    exact_mod_cast Nat.sub_le_sub_left (by omega) _
  · funext μ
    unfold rangeFinDet
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hf i
    rw [Nat.sub_eq_zero_of_le (by omega : S.f i ≤ m + k)]
    simp
  · unfold rangeFinDet
    rw [rangeIdentity_137 (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * finDet g S hi s P i / matrixInProof_19).toNNReal))
        hILeK hμ,
      rangeIdentity_137 (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * finDet g S hi s P i / matrixInProof_19).toNNReal))
        hILeK hμ']
  · unfold rangeFinDet
    exact rangeEqZero_14 _ h

theorem matrixIdentity_220 (g : TendstoFinsetSumCondition) (S : DepTauCardDepData g) (hi : ℝ) (P : ℕ) {s matrixInProof_19 : ℝ} (hs : 0 ≤ s)
    (isCoprimeAlgebraMap_2 : 0 < matrixInProof_19) (k m : ℕ) (μ : ℝ) :
    (s / matrixInProof_19).toNNReal * rangeFinDet g S hi s P s k m μ = rangeFinDet g S hi s P matrixInProof_19 k m μ := by
  unfold rangeFinDet
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc]
  congr 1
  rcases hs.eq_or_lt with rfl | hs'
  · have h0 : finDet g S hi 0 P i = 0 := by
      unfold finDet
      split_ifs
      · simp [min_eq_right (mul_pos g.hValuePos (Real.exp_pos _)).le]
      · rfl
    simp [h0]
  · rw [← Real.toNNReal_mul (div_nonneg hs isCoprimeAlgebraMap_2.le)]
    congr 1
    field_simp

end ZeroFreeHalfPlane
