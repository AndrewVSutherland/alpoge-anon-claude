module
public import P.GaloisPrimeEstimates.ExponentialGrids.LogBound
public import P.GaloisPrimeEstimates.ExponentialGrids.IndicatorIdentityEqRefl

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal
noncomputable section
namespace ZeroFreeHalfPlane
namespace IccIndicatorApplyTheory

variable {A : ℕ} {φ : ℝ → ℝ} {P₁ Q₁ P₂ Q₂ : ℝ}

theorem rangeLeAdd_3 (hx : ∀ μ, φ μ ∈ Set.Icc 0 1)
    (htrans : ∀ μ, 0 < μ → 0 < φ μ → φ μ < 1 → (P₁ ≤ μ ∧ μ ≤ Q₁) ∨ (P₂ ≤ μ ∧ μ ≤ Q₂)) {μ : ℝ}
    (hμ : 0 < μ) :
    ∑ α ∈ Finset.range A, (matrixEqCard A α (φ μ) - if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0) ≤
      (if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0) + (if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0) := by
  refine le_trans (rangeBound_25 A (hx μ)) ?_
  have h0 : (0 : ℝ) ≤ if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0 := by split_ifs <;> norm_num
  have h0Impl : (0 : ℝ) ≤ if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0 := by split_ifs <;> norm_num
  by_cases h : 0 < φ μ ∧ φ μ < 1
  · rw [if_pos h]
    rcases htrans μ hμ h.1 h.2 with h1 | h1
    · rw [if_pos h1]; linarith
    · rw [if_pos (show P₂ ≤ μ ∧ μ ≤ Q₂ from h1)]; linarith
  · rw [if_neg h]; linarith

theorem addBound_210 (hx : ∀ μ, φ μ ∈ Set.Icc 0 1)
    (htrans : ∀ μ, 0 < μ → 0 < φ μ → φ μ < 1 → (P₁ ≤ μ ∧ μ ≤ Q₁) ∨ (P₂ ≤ μ ∧ μ ≤ Q₂)) {μ : ℝ}
    (hμ : 0 < μ) {α : ℕ} (hα : α < A) :
    matrixEqCard A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0) ≤
      (if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0) + (if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0) :=
  le_trans (Finset.single_le_sum (f := fun β => matrixEqCard A β (φ μ) - if (β : ℝ) + 1 ≤ A * φ μ then 1 else 0)
    (fun β _ => sub_nonneg.2 (addBound_127 A β _)) (Finset.mem_range.2 hα)) (rangeLeAdd_3 hx htrans hμ)

theorem expIdentity_52 (g : TendstoFinsetSumCondition) {i t : ℕ} (hitImpl : i ≤ t) (μ : ℝ) :
    ((g.icoIndicator i t 0 μ : ℝ≥0) : ℝ) =
      if g.β * Real.exp (i * g.η) < μ ∧ μ ≤ g.β * Real.exp (t * g.η) then 1 else 0 := by
  rw [icoIndicatorEqIoc g hitImpl μ, Set.indicator_apply]
  simp only [Set.mem_Ioc]
  split_ifs <;> simp

theorem measurableOfApply (g : TendstoFinsetSumCondition) (i t : ℕ) :
    Measurable (fun μ => ((g.icoIndicator i t 0 μ : ℝ≥0) : ℝ)) := by
  apply measurable_coe_nnreal_real.comp
  have e : g.icoIndicator i t 0 = fun μ => ∑ k ∈ Finset.Ico i t, (g.tendstoGtElimDistinct k).indicator 1 μ := by
    funext μ
    simp [TendstoFinsetSumCondition.icoIndicator]
  rw [e]
  exact Finset.measurable_sum _ (fun k _ => measurable_one.indicator (by unfold TendstoFinsetSumCondition.tendstoGtElimDistinct; exact measurableSet_Ioc))

theorem bLeIcc {a b P Q R S T U W X μ : ℝ} (hμ : 0 < μ)
    (h : a ≤ (if P ≤ μ ∧ μ ≤ Q then 1 else 0) + (if R ≤ μ ∧ μ ≤ S then 1 else 0) +
      (if T ≤ μ ∧ μ ≤ U then 1 else 0) + (if W ≤ μ ∧ μ ≤ X then 1 else 0)) (hb : b = a / μ) :
    b ≤ (Set.Icc P Q).indicator (fun μ : ℝ => 1 / μ) μ + (Set.Icc R S).indicator (fun μ : ℝ => 1 / μ) μ +
      (Set.Icc T U).indicator (fun μ : ℝ => 1 / μ) μ + (Set.Icc W X).indicator (fun μ : ℝ => 1 / μ) μ := by
  rw [indicatorIdentityEqRefl, indicatorIdentityEqRefl, indicatorIdentityEqRefl, indicatorIdentityEqRefl, ← add_div, ← add_div, ← add_div, hb]
  exact div_le_div_of_nonneg_right h hμ.le

theorem rangeLeLog_6 (g : TendstoFinsetSumCondition) (measurableInProof_43 : Measurable φ) (hx : ∀ μ, φ μ ∈ Set.Icc 0 1)
    (htrans : ∀ μ, 0 < μ → 0 < φ μ → φ μ < 1 → (P₁ ≤ μ ∧ μ ≤ Q₁) ∨ (P₂ ≤ μ ∧ μ ≤ Q₂))
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hLe_94 : P₁ ≤ Q₁) (hLe_92 : P₂ ≤ Q₂) (u v : ℕ → ℝ) (iA tA : ℕ → ℕ)
    (hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * φ μ ↔ u α ≤ μ ∧ μ < v α))
    (hu : ∀ α < A, 0 < u α) (hvImpl : ∀ α < A, 0 < v α)
    (hU : ∀ α < A, u α ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) < u α * Real.exp g.η)
    (hV : ∀ α < A, v α ≤ g.β * Real.exp (tA α * g.η) ∧ g.β * Real.exp (tA α * g.η) < v α * Real.exp g.η)
    (hitImpl : ∀ α < A, iA α ≤ tA α) :
    ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi (0 : ℝ),
        (matrixEqCard A α (φ μ) - ((g.icoIndicator (iA α) (tA α) 0 μ : ℝ≥0) : ℝ)) ^ 2 / μ ≤
      (Real.log Q₁ - Real.log P₁) + (Real.log Q₂ - Real.log P₂) + A * (2 * g.η) := by
  have hptImpl : ∀ α < A, ∀ μ, 0 < μ → (matrixEqCard A α (φ μ) - ((g.icoIndicator (iA α) (tA α) 0 μ : ℝ≥0) : ℝ)) ^ 2 ≤
      (matrixEqCard A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
        ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
          (if v α ≤ μ ∧ μ ≤ g.β * Real.exp (tA α * g.η) then 1 else 0)) := by
    intro α hα μ hμ
    rw [expIdentity_52 g (hitImpl α hα) μ]
    have h1 := powLeAdd_8
      (S := if g.β * Real.exp (iA α * g.η) < μ ∧ μ ≤ g.β * Real.exp (tA α * g.η) then (1 : ℝ) else 0)
      (oneBound_47 A α (φ μ)) (by split_ifs <;> simp) (by split_ifs <;> simp) (addBound_127 A α (φ μ))
    have h2 := h0InProof (hU α hα).1 (hV α hα).1 (hI α hα μ hμ) Iff.rfl
    linarith
  refine le_trans (rangeLeLog_2 measurableSet_Ioi
    (fun α μ => (matrixEqCard A α (φ μ) - ((g.icoIndicator (iA α) (tA α) 0 μ : ℝ≥0) : ℝ)) ^ 2 / μ)
    (fun α => ((((continuousInProof_9 A α).measurable.comp measurableInProof_43).sub (measurableOfApply g _ _)).pow_const 2).div
      measurable_id)
    u (fun α => g.β * Real.exp (iA α * g.η)) v (fun α => g.β * Real.exp (tA α * g.η)) hP₁ hP₂ hLe_94 hLe_92
    (fun α hα => ⟨hu α hα, (hU α hα).1⟩) (fun α hα => ⟨hvImpl α hα, (hV α hα).1⟩)
    (fun α _ μ hμ => div_nonneg (sq_nonneg _) (le_of_lt hμ)) ?_ ?_) ?_
  · intro α hα μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    refine bLeIcc hμ' ?_ rfl
    linarith [hptImpl α hα μ hμ', addBound_210 hx htrans hμ' hα]
  · intro μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    calc ∑ α ∈ Finset.range A, (matrixEqCard A α (φ μ) - ((g.icoIndicator (iA α) (tA α) 0 μ : ℝ≥0) : ℝ)) ^ 2 / μ
        ≤ ∑ α ∈ Finset.range A, ((matrixEqCard A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if v α ≤ μ ∧ μ ≤ g.β * Real.exp (tA α * g.η) then 1 else 0))) / μ :=
          Finset.sum_le_sum fun α hα =>
            div_le_div_of_nonneg_right (hptImpl α (Finset.mem_range.1 hα) μ hμ') hμ'.le
      _ = (∑ α ∈ Finset.range A, (matrixEqCard A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ∑ α ∈ Finset.range A, ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if v α ≤ μ ∧ μ ≤ g.β * Real.exp (tA α * g.η) then 1 else 0))) / μ := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ ((if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0) + (if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0) +
          ∑ α ∈ Finset.range A, ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if v α ≤ μ ∧ μ ≤ g.β * Real.exp (tA α * g.η) then 1 else 0))) / μ :=
          div_le_div_of_nonneg_right (by linarith [rangeLeAdd_3 (A := A) hx htrans hμ']) hμ'.le
      _ = _ := by
          rw [indicatorIdentityEqRefl, indicatorIdentityEqRefl, add_div, add_div, Finset.sum_div]
          congr 1
          exact Finset.sum_congr rfl fun α _ => by rw [indicatorIdentityEqRefl, indicatorIdentityEqRefl, add_div]
  · have hs : ∑ α ∈ Finset.range A, ((Real.log (g.β * Real.exp (iA α * g.η)) - Real.log (u α)) +
        (Real.log (g.β * Real.exp (tA α * g.η)) - Real.log (v α))) ≤ ∑ α ∈ Finset.range A, 2 * g.η :=
      Finset.sum_le_sum fun α hα => by
        have hα' := Finset.mem_range.1 hα
        have h1 := logBound_45 (hu α hα') (by have := g.hValuePos; positivity) (hU α hα').2
        have h2 := logBound_45 (hvImpl α hα') (by have := g.hValuePos; positivity) (hV α hα').2
        linarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith

theorem ioiLeRange (g : TendstoFinsetSumCondition) (hx : ∀ μ, φ μ ∈ Set.Icc 0 1) (h0 : ∀ μ, μ ≤ 0 → φ μ = 0)
    {W : ℝ} (hPolynomialGtAlgebraMap : 0 ≤ W) (hW : ∀ μ, 0 < μ → 0 < φ μ → μ ≤ W) (u v : ℕ → ℝ) (tA : ℕ → ℕ)
    (hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * φ μ ↔ u α ≤ μ ∧ μ < v α))
    (hV : ∀ α < A, v α ≤ g.β * Real.exp (tA α * g.η)) :
    A * ∫ μ in Set.Ioi (0 : ℝ), φ μ ≤ ∑ α ∈ Finset.range A, g.β * Real.exp (tA α * g.η) + W := by
  refine ioiLeRange_2 φ (fun μ => (hx μ).1) (fun α => g.β * Real.exp (tA α * g.η))
    (fun α _ => by have := g.hValuePos; positivity) hPolynomialGtAlgebraMap ?_
  intro μ
  by_cases hμ : 0 < μ
  · have hs := rangeBound_25 A (hx μ)
    rw [Finset.sum_sub_distrib] at hs
    have hslImpl := rangeEqMul_3 A (hx μ)
    have hb1 : ∑ α ∈ Finset.range A, (if (α : ℝ) + 1 ≤ A * φ μ then (1 : ℝ) else 0) ≤
        ∑ α ∈ Finset.range A,
          (Set.Icc 0 (g.β * Real.exp (tA α * g.η))).indicator (fun _ : ℝ => (1 : ℝ)) μ :=
      Finset.sum_le_sum fun α hα => by
        have hα' := Finset.mem_range.1 hα
        by_cases h1 : (α : ℝ) + 1 ≤ A * φ μ
        · have hmem : μ ∈ Set.Icc 0 (g.β * Real.exp (tA α * g.η)) :=
            ⟨hμ.le, by linarith [hV α hα', ((hI α hα' μ hμ).1 h1).2]⟩
          simp only [if_pos h1, Set.indicator_of_mem hmem, le_refl]
        · rw [if_neg h1]
          exact iccNonneg _ μ
    have hb2 : (if 0 < φ μ ∧ φ μ < 1 then (1 : ℝ) else 0) ≤
        (Set.Icc 0 W).indicator (fun _ : ℝ => (1 : ℝ)) μ := by
      by_cases h1 : 0 < φ μ ∧ φ μ < 1
      · have hmem : μ ∈ Set.Icc 0 W := ⟨hμ.le, hW μ hμ h1.1⟩
        simp only [if_pos h1, Set.indicator_of_mem hmem, le_refl]
      · rw [if_neg h1]
        exact iccNonneg _ μ
    linarith
  · rw [h0 μ (not_lt.1 hμ), mul_zero]
    exact add_nonneg (Finset.sum_nonneg fun α _ => iccNonneg _ μ) (iccNonneg _ μ)

end IccIndicatorApplyTheory
end ZeroFreeHalfPlane
