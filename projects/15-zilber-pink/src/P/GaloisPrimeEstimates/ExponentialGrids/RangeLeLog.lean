module
public import P.GaloisPrimeEstimates.ExponentialGrids.IoiLeRange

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

theorem rangeLeLog_5 (g : TendstoFinsetSumCondition) {ψ : ℝ → ℝ} (measurableInProof_45 : Measurable ψ) (hx : ∀ μ, φ μ ∈ Set.Icc 0 1)
    (htrans : ∀ μ, 0 < μ → 0 < φ μ → φ μ < 1 → (P₁ ≤ μ ∧ μ ≤ Q₁) ∨ (P₂ ≤ μ ∧ μ ≤ Q₂))
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hLe_94 : P₁ ≤ Q₁) (hLe_92 : P₂ ≤ Q₂) (u v : ℕ → ℝ) (iA : ℕ → ℕ)
    (hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * φ μ ↔ u α ≤ μ ∧ μ < v α))
    (hu : ∀ α < A, 0 < u α)
    (hU : ∀ α < A, u α ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) < u α * Real.exp g.η)
    {j₀ : ℝ} (hMulLeAdd : 0 < j₀)
    (hsplit : ∀ μ, j₀ < μ → (ψ μ = 1 - φ μ ∧ ∀ α < A, μ < v α) ∨
      (ψ μ = 0 ∧ ∀ α < A, g.β * Real.exp (iA α * g.η) < μ)) :
    ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi j₀,
        (matrixEqCard A (A - 1 - α) (ψ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
      (Real.log Q₁ - Real.log P₁) + (Real.log Q₂ - Real.log P₂) + A * g.η := by
  have hptImpl : ∀ α < A, ∀ μ, j₀ < μ →
      (matrixEqCard A (A - 1 - α) (ψ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 ≤
        (matrixEqCard A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0)) := by
    intro α hα μ hμ
    have hμ0 : 0 < μ := lt_trans hMulLeAdd hμ
    have hexc := sub_nonneg.2 (addBound_127 A α (φ μ))
    have prodMulDistribHprod : (0 : ℝ) ≤ if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0 := by
      split_ifs <;> norm_num
    have hCardEqHY : (0 : ℝ) ≤ if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0 := by split_ifs <;> norm_num
    rcases hsplit μ hμ with ⟨hψ, hvImpl⟩ | ⟨hψ, hUnitsIdentity_2⟩
    · have hcomp := addEqOne_8 hα (φ μ)
      rw [hψ, show matrixEqCard A (A - 1 - α) (1 - φ μ) = 1 - matrixEqCard A α (φ μ) by linarith]
      have h1 := powLeAdd_8 (S := if g.β * Real.exp (iA α * g.η) < μ ∧ μ ≤ v α then (1 : ℝ) else 0)
        (oneBound_47 A α (φ μ)) (by split_ifs <;> simp) (by split_ifs <;> simp)
        (addBound_127 A α (φ μ))
      have h2 := h0InProof (hU α hα).1 (le_refl (v α)) (hI α hα μ hμ0) Iff.rfl
      have h3 : (if v α ≤ μ ∧ μ ≤ v α then (1 : ℝ) else 0) = 0 :=
        if_neg (fun h => by linarith [h.1, hvImpl α hα])
      have h4 : (1 - matrixEqCard A α (φ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 =
          (matrixEqCard A α (φ μ) - if g.β * Real.exp (iA α * g.η) < μ ∧ μ ≤ v α then 1 else 0) ^ 2 := by
        by_cases hμU : μ ≤ g.β * Real.exp (iA α * g.η)
        · rw [if_pos hμU, if_neg (fun h => by linarith [h.1])]
          ring
        · rw [if_neg hμU, if_pos ⟨lt_of_not_ge hμU, (hvImpl α hα).le⟩]
          ring
      rw [h4]
      linarith
    · rw [hψ, valueEqZero_98, if_neg (not_le.2 (hUnitsIdentity_2 α hα))]
      have h0 : ((0 : ℝ) - 0) ^ 2 = 0 := by norm_num
      rw [h0]
      linarith
  refine le_trans (rangeLeLog_2 measurableSet_Ioi
    (fun α μ => (matrixEqCard A (A - 1 - α) (ψ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ)
    (fun α => ((((continuousInProof_9 A (A - 1 - α)).measurable.comp measurableInProof_45).sub
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)).pow_const 2).div measurable_id)
    u (fun α => g.β * Real.exp (iA α * g.η)) (fun _ => 1) (fun _ => 1) hP₁ hP₂ hLe_94 hLe_92
    (fun α hα => ⟨hu α hα, (hU α hα).1⟩) (fun _ _ => ⟨one_pos, le_rfl⟩)
    (fun α _ μ hμ => div_nonneg (sq_nonneg _) (le_of_lt (lt_trans hMulLeAdd hμ))) ?_ ?_) ?_
  · intro α hα μ hμ
    have hμ' : (0 : ℝ) < μ := lt_trans hMulLeAdd hμ
    refine bLeIcc hμ' ?_ rfl
    linarith [hptImpl α hα μ hμ, addBound_210 hx htrans hμ' hα]
  · intro μ hμ
    have hμ' : (0 : ℝ) < μ := lt_trans hMulLeAdd hμ
    calc ∑ α ∈ Finset.range A,
          (matrixEqCard A (A - 1 - α) (ψ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ
        ≤ ∑ α ∈ Finset.range A, ((matrixEqCard A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0))) / μ :=
          Finset.sum_le_sum fun α hα =>
            div_le_div_of_nonneg_right (hptImpl α (Finset.mem_range.1 hα) μ hμ) hμ'.le
      _ = (∑ α ∈ Finset.range A, (matrixEqCard A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ∑ α ∈ Finset.range A, ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0))) / μ := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ ((if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0) + (if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0) +
          ∑ α ∈ Finset.range A, ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0))) / μ :=
          div_le_div_of_nonneg_right (by linarith [rangeLeAdd_3 (A := A) hx htrans hμ']) hμ'.le
      _ = _ := by
          rw [indicatorIdentityEqRefl, indicatorIdentityEqRefl, add_div, add_div, Finset.sum_div]
          congr 1
          exact Finset.sum_congr rfl fun α _ => by rw [indicatorIdentityEqRefl, indicatorIdentityEqRefl, add_div]
  · have hs : ∑ α ∈ Finset.range A, ((Real.log (g.β * Real.exp (iA α * g.η)) - Real.log (u α)) +
        (Real.log 1 - Real.log 1)) ≤ ∑ α ∈ Finset.range A, g.η :=
      Finset.sum_le_sum fun α hα => by
        have hα' := Finset.mem_range.1 hα
        have h1 := logBound_45 (hu α hα') (by have := g.hValuePos; positivity) (hU α hα').2
        linarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith

end IccIndicatorApplyTheory
end ZeroFreeHalfPlane
