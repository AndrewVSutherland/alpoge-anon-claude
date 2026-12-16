module
public import P.LogMeasureWeights.ConePointAverages.CardGam

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.MeasurableSetLeTsubOfAddLeRightTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ}

theorem gamIdentity (hUI : U ⊆ windowRange p) : ZeroFreeHalfPlane.aevalEqRange p (gam U) = gam U := by
  funext μ
  by_cases hμ : μ ∈ U
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem (hUI hμ)]
  · simp [ZeroFreeHalfPlane.aevalEqRange, gam, Set.indicator_apply, hμ]

theorem foldrEq (c : ℝ≥0) (γ : ℝ → ℝ≥0) : ZeroFreeHalfPlane.aevalEqRange p (c • γ) = c • ZeroFreeHalfPlane.aevalEqRange p γ := by
  funext μ
  by_cases hμ : μ ∈ windowRange p <;> simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_apply, hμ]

theorem measurePrimeIdentity_16 (a b : ℝ≥0) (γ γ' : ℝ → ℝ≥0) : weightInner p (a • γ) (b • γ') = a * b * weightInner p γ γ' := by
  unfold weightInner
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem rangeIdentity_25 (hUI : U ⊆ windowRange p) (n : ℕ) {f g : ℕ → ℝ → ℝ≥0} (cf cg : ℕ → ℝ≥0) (hf : ∀ i, f i = cf i • gam U)
    (hg : ∀ i, g i = cg i • gam U) :
    cardEqT p n f g = (∑ i ∈ Finset.range n, (cf i * cg i : ℝ)) * weightInner p (gam U) (gam U) := by
  unfold cardEqT
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf, hg, foldrEq, foldrEq, gamIdentity hUI, measurePrimeIdentity_16]

theorem rangeEqAdd_11 (A B : ℝ) {m n : ℕ} (hm : m < n) :
    ∑ i ∈ Finset.range n, (if i < m then A else if i = m then B else 0) = m * A + B := by
  obtain ⟨t, rfl⟩ : ∃ t, n = m + 1 + t := ⟨n - m - 1, by omega⟩
  induction t with
  | zero =>
    rw [Nat.add_zero, Finset.sum_range_succ, if_neg (lt_irrefl m), if_pos rfl]
    have : ∑ i ∈ Finset.range m, (if i < m then A else if i = m then B else 0) = ∑ _i ∈ Finset.range m, A :=
      Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.1 hi)
    rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  | succ t ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, ih (by omega), if_neg (by omega), if_neg (by omega), add_zero]

theorem measurableBound (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) :
    Measurable (gam U) ∧ ∀ μ, gam U μ ≤ (p : ℝ≥0) := by
  refine ⟨measurable_real_toNNReal.indicator hU, fun μ => ?_⟩
  by_cases hμ : μ ∈ U
  · have h := (hUI hμ).2
    simp only [gam, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    push_cast
    linarith
  · simp [gam, hμ]

theorem measurableConditionGtGam (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {n : ℕ} {f : ℕ → ℝ → ℝ≥0} (cf : ℕ → ℝ≥0)
    (hf : ∀ i, f i = cf i • gam U) (hc1 : ∀ i, cf i ≤ 1) (hdec : ∀ i, cf (i + 1) ≤ cf i)
    (hz : ∀ i, n ≤ i → cf i = 0) : MeasurableCondition n f := by
  obtain ⟨hmeas, hbdImpl⟩ := measurableBound hU hUI
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · rw [hf]; exact hmeas.const_smul _
  · rw [hf, Pi.smul_apply, smul_eq_mul]
    calc cf i * gam U μ ≤ 1 * p := mul_le_mul (hc1 i) (hbdImpl μ) (by positivity) zero_le_one
      _ = p := one_mul _
  · rw [hf, hf, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hdec i) (by positivity)
  · rw [hf, hz i hi, zero_smul]

theorem rangeEqAdd_3 {m n : ℕ} (hm : m < n) (x₀ x₁ y₀ y₁ : ℝ≥0) :
    ∑ i ∈ Finset.range n, (((if i < m then x₀ else if i = m then x₁ else 0 : ℝ≥0) : ℝ) *
      ((if i < m then y₀ else if i = m then y₁ else 0 : ℝ≥0) : ℝ)) = m * ((x₀ : ℝ) * y₀) + (x₁ : ℝ) * y₁ := by
  rw [← rangeEqAdd_11 ((x₀ : ℝ) * y₀) ((x₁ : ℝ) * y₁) hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem gamIdentity_12 (m : ℕ) (i : ℕ) :
    coneInProof_2 (m + 1) (gam U) i = (if i < m then 1 else if i = m then 1 else 0 : ℝ≥0) • gam U := by
  unfold coneInProof_2
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h, Nat.lt_succ_of_lt h]
  · simp
  · simp [not_lt.2 h.le, h.ne', show ¬ i < m + 1 by omega]

theorem gamIdentity_8 (m : ℕ) (i : ℕ) :
    coneInProof_2 m (gam U) i = (if i < m then 1 else if i = m then 0 else 0 : ℝ≥0) • gam U := by
  unfold coneInProof_2
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem gamIdentity_13 (m : ℕ) (ε : ℝ≥0) (i : ℕ) :
    gam_5 U m ε i = (if i < m then 1 else if i = m then 1 - ε else 0 : ℝ≥0) • gam U := by
  unfold gam_5
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem gamIdentity_11 (m : ℕ) (ε : ℝ≥0) (i : ℕ) :
    gam_4 U m ε i = (if i < m then 1 else if i = m then ε else 0 : ℝ≥0) • gam U := by
  unfold gam_4
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem measurableCondition_14 (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m n : ℕ} (hm : m < n) {f : ℕ → ℝ → ℝ≥0}
    (x₁ : ℝ≥0) (hx : x₁ ≤ 1) (hf : ∀ i, f i = (if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) • gam U) :
    MeasurableCondition n f := by
  refine measurableConditionGtGam hU hUI _ hf (fun i => ?_) (fun i => ?_) (fun i hi => ?_)
  · split_ifs <;> simp [hx]
  · rcases lt_trichotomy (i + 1) m with h | h | h
    · simp [h, show i < m by omega]
    · simp [h, show i < m by omega, hx]
    · simp [not_lt.2 h.le, h.ne']
  · simp [show ¬ i < m by omega, show i ≠ m by omega]

end ZeroFreeHalfPlane.Cone.MeasurableSetLeTsubOfAddLeRightTheory
