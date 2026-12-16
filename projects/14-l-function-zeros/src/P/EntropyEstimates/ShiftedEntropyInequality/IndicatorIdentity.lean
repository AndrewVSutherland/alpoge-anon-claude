module

public import P.EntropyEstimates.ShiftedEntropyInequality.IndicatorToNNReal

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.ToNNRealCoeCastSuccTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.SubalgebraAbsoluteValueCondition ArtinLSeries.Filter ArtinLSeries.Filter.SubfieldMassSubConeData

private theorem mulIdentity_1175 {r : ℕ} (f : ℝ → ℝ≥0) (i : Fin (r + 1)) (m : ℕ) (μ : ℝ) :
    coneInProof_6 r r f i m μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (if m < r then f μ else 0) := by
  simp only [coneInProof_6, ZeroFreeHalfPlane.Cone.coneInProof_2, Pi.smul_apply, nsmul_eq_mul]
  split_ifs <;> simp

private theorem mulIdentityReduceIte {r n : ℕ} (hrn : r ≤ n) {f : ℝ → ℝ≥0} (hf : Measurable f) (a : ℝ≥0)
    (hfaImpl : ∀ μ, f μ ≤ a) : MeasurableConditionCondition n (coneInProof_6 r r f) := by
  intro i
  refine ⟨fun m => ?_, ⟨r * a, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · rw [show coneInProof_6 r r f i m = fun μ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * (if m < r then f μ else 0) from
      funext (mulIdentity_1175 f i m)]
    by_cases h : m < r
    · simp only [h, ↓reduceIte]
      exact measurable_const.mul hf
    · simp only [h, ↓reduceIte]
      exact measurable_const
  · rw [mulIdentity_1175]
    refine mul_le_mul' (by exact_mod_cast Nat.sub_le r i) ?_
    split_ifs
    · exact hfaImpl μ
    · exact zero_le
  · rw [mulIdentity_1175, mulIdentity_1175]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · funext μ
    rw [mulIdentity_1175]
    have h : ¬ m < r := by omega
    simp [h]

private theorem mulIdentityMulLeMulOfNonnegRight (p : ℕ) {r : ℕ} (f : ℝ → ℝ≥0) : UnivFilterCondition_2 p (coneInProof_6 r r f) := by
  intro i j μ _
  rw [mulIdentity_1175, mulIdentity_1175]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  exact_mod_cast (by simp only [Fin.val_succ, Fin.coe_castSucc]; omega :
    r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ))

theorem indicatorIdentity_27 {p : ℕ} [Fact p.Prime] {r n : ℕ} (hrn : r ≤ n) {𝒥 : Set ℝ} (measurableSetInProof_35 : MeasurableSet 𝒥)
    (a : ℝ≥0) (k : ℕ) :
    MeasurableConditionCondition n (coneInProof_6 r r (indicatorMin_2 a k 𝒥)) ∧ UnivFilterCondition_2 p (coneInProof_6 r r (indicatorMin_2 a k 𝒥)) ∧
      MeasurableConditionCondition n (coneInProof_6 r r (indicatorToNNReal_3 a k 𝒥)) ∧ UnivFilterCondition_2 p (coneInProof_6 r r (indicatorToNNReal_3 a k 𝒥)) ∧
      CastSuccSuccCondition_2 p (fun μ => ((k : ℝ) * μ).toNNReal) (coneInProof_6 r r (indicatorMin_2 a k 𝒥)) ∧
      (k = 0 → coneInProof_6 r r (indicatorMin_2 a k 𝒥) = 0) ∧
      coneInProof_6 r r (indicatorMin_2 a k 𝒥) + coneInProof_6 r r (indicatorToNNReal_3 a k 𝒥) = a • coneInProof_6 r r (𝒥.indicator fun _ => (1 : ℝ≥0)) ∧
      Measurable (indicatorMin_2 a k 𝒥) ∧ Measurable (indicatorToNNReal_3 a k 𝒥) := by
  classical
  have hcmImpl : Measurable (indicatorMin_2 a k 𝒥) :=
    (measurable_const.min (measurable_const.mul measurable_id).real_toNNReal).indicator measurableSetInProof_35
  have hrm : Measurable (indicatorToNNReal_3 a k 𝒥) :=
    (measurable_const.sub (measurable_const.mul measurable_id).real_toNNReal).indicator measurableSetInProof_35
  have hca : ∀ μ, indicatorMin_2 a k 𝒥 μ ≤ a := by
    intro μ
    rw [indicatorMin_2, Set.indicator_apply]
    split_ifs
    · exact min_le_left _ _
    · exact zero_le
  have hTotalDegreeLePow : ∀ μ, indicatorMin_2 a k 𝒥 μ ≤ ((k : ℝ) * μ).toNNReal := by
    intro μ
    rw [indicatorMin_2, Set.indicator_apply]
    split_ifs
    · exact min_le_right _ _
    · exact zero_le
  have hra : ∀ μ, indicatorToNNReal_3 a k 𝒥 μ ≤ a := by
    intro μ
    rw [indicatorToNNReal_3, Set.indicator_apply]
    split_ifs
    · exact tsub_le_self
    · exact zero_le
  refine ⟨mulIdentityReduceIte hrn hcmImpl a hca, mulIdentityMulLeMulOfNonnegRight p _, mulIdentityReduceIte hrn hrm a hra, mulIdentityMulLeMulOfNonnegRight p _, ?_, ?_, ?_,
    hcmImpl, hrm⟩
  · intro i j μ _
    rw [mulIdentity_1175, mulIdentity_1175]
    have hi : r - ((i.castSucc : Fin (r + 1)) : ℕ) = r - ((i.succ : Fin (r + 1)) : ℕ) + 1 := by
      have := i.isLt
      simp only [Fin.val_succ, Fin.coe_castSucc]
      omega
    rw [hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine add_le_add le_rfl ?_
    split_ifs
    · exact hTotalDegreeLePow μ
    · exact zero_le
  · rintro rfl
    funext i j μ
    rw [mulIdentity_1175]
    simp [indicatorMin_2, min_eq_right (zero_le : (0 : ℝ≥0) ≤ a)]
  · funext i j μ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mulIdentity_1175, mulIdentity_1175, mulIdentity_1175]
    have key : indicatorMin_2 a k 𝒥 μ + indicatorToNNReal_3 a k 𝒥 μ = a * 𝒥.indicator (fun _ => (1 : ℝ≥0)) μ := by
      by_cases h : μ ∈ 𝒥
      · simp only [indicatorMin_2, indicatorToNNReal_3, Set.indicator_of_mem h, mul_one]
        rw [add_comm]
        exact tsub_add_min
      · simp [indicatorMin_2, indicatorToNNReal_3, h]
    split_ifs
    · rw [← mul_add, key]
      ring
    · simp

end ArtinLSeries.Filter.ToNNRealCoeCastSuccTheory
