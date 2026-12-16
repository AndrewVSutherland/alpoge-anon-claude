module
public import P.LogMeasureWeights.ConePointApproximation.RangeFilter

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι] {A C : ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}

omit [Fact p.Prime] in
theorem gamEqZero_3 (γ : ℕ → ι → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : ∀ i, μ ∉ U i) : gam_6 U γ m μ = 0 :=
  Finset.sum_eq_zero fun i _ => by simp [gam, Set.indicator_of_notMem (hμ i)]

omit [Fact p.Prime] in
theorem gamEqToNNReal (hUdImpl : Pairwise (Function.onFun Disjoint U)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) {i : ι} {μ : ℝ}
    (hμ : μ ∈ U i) : gam_6 U γ m μ = γ m i * μ.toNNReal := by
  unfold gam_6
  rw [Finset.sum_eq_single i]
  · simp [gam, Set.indicator_of_mem hμ]
  · intro j _ hj
    have : μ ∉ U j := fun h => Set.disjoint_left.1 (hUdImpl hj) h hμ
    simp [gam, Set.indicator_of_notMem this]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [Fact p.Prime] in
theorem elimLeSub {m : ℕ} (hm : m < n) {i : ι} {μ : ℝ} (hμ : μ ∈ U i) (hpos : 0 < μ) :
    elimInProof_15 n U A C m i * μ.toNNReal ≤ A m μ - C m μ := by
  unfold elimInProof_15
  rw [if_pos hm]
  have h := ciInf_le (OrderBot.bddBelow (Set.range fun μ : U i => (A m μ - C m μ) / (μ : ℝ).toNNReal))
    (⟨μ, hμ⟩ : U i)
  have hNeInProof : μ.toNNReal ≠ 0 := by simpa using hpos
  calc (⨅ μ : U i, (A m μ - C m μ) / (μ : ℝ).toNNReal) * μ.toNNReal
      ≤ (A m μ - C m μ) / μ.toNNReal * μ.toNNReal := mul_le_mul_of_nonneg_right h zero_le
    _ = A m μ - C m μ := div_mul_cancel₀ _ hNeInProof

omit [Fact p.Prime] in
theorem rangeEqIco_2 (n j : ℕ) : (Finset.range n).filter (j < ·) = Finset.Ico (j + 1) n := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

omit [Fact p.Prime] in
theorem gamLeSub (hUdImpl : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (m : ℕ) (μ : ℝ) :
    gam_6 U (elimInProof_15 n U A C) m μ ≤ A m μ - C m μ := by
  by_cases hμ : ∃ i, μ ∈ U i
  · obtain ⟨i, hi⟩ := hμ
    rw [gamEqToNNReal hUdImpl _ _ hi]
    by_cases hm : m < n
    · exact elimLeSub hm hi (hpos i μ hi)
    · simp [elimInProof_15, hm]
  · push_neg at hμ
    rw [gamEqZero_3 _ _ hμ]
    exact zero_le

omit [Fact p.Prime] in
theorem le_length_append_of_length_eq_zero (hUdImpl : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ)
    (hUc : (⋃ i, U i) = windowRange p) (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (j : ℕ) (μ : ℝ) :
    ∑ m ∈ (Finset.range n).filter (j < ·), gam_6 U (elimInProof_15 n U A C) m μ ≤ C j μ := by
  by_cases hIooIdentity : μ ∈ windowRange p
  · rw [rangeEqIco_2]
    induction h : n - j using Nat.strong_induction_on generalizing j with
    | _ k ih =>
      by_cases hj : j + 1 < n
      · rw [Finset.sum_eq_sum_Ico_succ_bot hj]
        have h1 := ih (n - (j + 1)) (by omega) (j + 1) rfl
        have h2 := gamLeSub (A := A) (C := C) (n := n) hUdImpl hpos (j + 1) μ
        have h3 := (hAC (j + 1) μ hIooIdentity).1
        have h4 := (hAC j μ hIooIdentity).2
        calc gam_6 U (elimInProof_15 n U A C) (j + 1) μ + ∑ m ∈ Finset.Ico (j + 1 + 1) n, gam_6 U (elimInProof_15 n U A C) m μ
            ≤ (A (j + 1) μ - C (j + 1) μ) + C (j + 1) μ := add_le_add h2 h1
          _ = A (j + 1) μ := tsub_add_cancel_of_le h3
          _ ≤ C j μ := h4
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
        exact zero_le
  · have hμ : ∀ i, μ ∉ U i := fun i hi => hIooIdentity (hUc ▸ Set.mem_iUnion.2 ⟨i, hi⟩)
    rw [Finset.sum_eq_zero fun m _ => gamEqZero_3 _ m hμ]
    exact zero_le

omit [Fact p.Prime] in
theorem rangeFilterIdentity (hUdImpl : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ)
    (hUc : (⋃ i, U i) = windowRange p) (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (j : ℕ) (μ : ℝ) :
    rangeFilter_2 n U (elimInProof_15 n U A C) (rangeFilter_4 n U A C) j μ = C j μ :=
  tsub_add_cancel_of_le (le_length_append_of_length_eq_zero hUdImpl hpos hUc hAC j μ)

omit [Fact p.Prime] in
theorem measurableGam (measurableSetInProof_34 : ∀ i, MeasurableSet (U i)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) :
    Measurable (gam_6 U γ m) := by
  unfold gam_6
  exact Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (Measurable.indicator measurable_real_toNNReal (measurableSetInProof_34 i))

omit [Fact p.Prime] in
theorem measurableConditionRangeFilter (hC : MeasurableCondition n C) (measurableSetInProof_34 : ∀ i, MeasurableSet (U i))
    (hUdImpl : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = windowRange p)
    (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) : MeasurableCondition n (rangeFilter_4 n U A C) := by
  obtain ⟨hCm, ⟨B, hB⟩, arithmeticSubmoduleMatrix_87, hCz⟩ := hC
  refine ⟨fun j => (hCm j).sub (Finset.measurable_sum _ fun m _ => measurableGam measurableSetInProof_34 _ m),
    ⟨B, fun j μ => tsub_le_self.trans (hB j μ)⟩, fun j μ => ?_, fun j hj => ?_⟩
  · by_cases hIooIdentity : μ ∈ windowRange p
    · by_cases hj : j + 1 < n
      · unfold rangeFilter_4
        rw [rangeEqIco_2 n j, Finset.sum_eq_sum_Ico_succ_bot hj, ← rangeEqIco_2 n (j + 1)]
        have hS := le_length_append_of_length_eq_zero (n := n) hUdImpl hpos hUc hAC (j + 1) μ
        have hMvPolynomialIdentity_18 := le_length_append_of_length_eq_zero (n := n) hUdImpl hpos hUc hAC j μ
        rw [rangeEqIco_2 n j, Finset.sum_eq_sum_Ico_succ_bot hj, ← rangeEqIco_2 n (j + 1)] at hMvPolynomialIdentity_18
        have h2 := gamLeSub (A := A) (C := C) (n := n) hUdImpl hpos (j + 1) μ
        have h3 := (hAC (j + 1) μ hIooIdentity).1
        have h4 := (hAC j μ hIooIdentity).2
        rw [le_tsub_iff_right hMvPolynomialIdentity_18, ← add_assoc, add_comm (C (j + 1) μ - _) _, add_assoc,
          tsub_add_cancel_of_le hS]
        calc gam_6 U (elimInProof_15 n U A C) (j + 1) μ + C (j + 1) μ
            ≤ (A (j + 1) μ - C (j + 1) μ) + C (j + 1) μ := add_le_add h2 le_rfl
          _ = A (j + 1) μ := tsub_add_cancel_of_le h3
          _ ≤ C j μ := h4
      · unfold rangeFilter_4
        rw [hCz (j + 1) (by omega)]
        simp
    · have hμ : ∀ i, μ ∉ U i := fun i hi => hIooIdentity (hUc ▸ Set.mem_iUnion.2 ⟨i, hi⟩)
      unfold rangeFilter_4
      simp only [gamEqZero_3 _ _ hμ, Finset.sum_const_zero, tsub_zero]
      exact arithmeticSubmoduleMatrix_87 j μ
  · funext μ
    unfold rangeFilter_4
    rw [hCz j hj]
    simp

end ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory
