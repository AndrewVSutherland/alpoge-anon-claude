module

public import P.ResidueConePoints.CoordinateUpdates.MatrixCard
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.DigitShiftInvariance.UpdateIdentity
public import P.ResidueConePoints.CoordinateUpdates.ConeLeLog
public import P.ResidueConePoints.CoordinateUpdates.ConeLeMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

variable {p : ℕ} [Fact p.Prime]

theorem measurableConditionUpdate (hW : IooCondition) {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, MeasurableCondition n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k)
    (hsupp : ∀ β m μ, A β m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hac : ∀ i, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (hd : ∀ m, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, A α m μ = A γ m μ ∨ (2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ)) :
    ∀ β, MeasurableCondition n ((Function.update (Function.update A α (A α - Cone.toNNRealInProof_6 k (A α) (A γ))) γ
        (A γ + Cone.toNNRealInProof_6 k (A α) (A γ))) β) := by
  have hIooIdentity : ArithmeticProofFramework.PrimePowerModules.windowRange p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hoff : ∀ β m μ, μ ∉ ArithmeticProofFramework.PrimePowerModules.windowRange p → A β m μ = 0 := by
    intro β m μ hμ
    by_contra h
    exact hμ (hIooIdentity ▸ hsupp β m μ h)
  set t := Cone.toNNRealInProof_6 k (A α) (A γ) with ht
  have hHchain_2 : ∀ m μ, μ ∉ ArithmeticProofFramework.PrimePowerModules.windowRange p → t m μ = 0 := by
    intro m μ hμ
    simp [ht, Cone.toNNRealInProof_6, hoff α m μ hμ, hoff γ m μ hμ]
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have heightLogHeight : ∀ m μ, (t m μ : ℝ) + t m μ ≤ (A α m μ : ℝ) - A γ m μ := by
    intro m μ
    by_cases hμ : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p
    · rcases hd m μ hμ with h | ⟨h1, _⟩
      · simp [ht, Cone.toNNRealInProof_6, h]
      · have hNeInProof : A α m μ ≠ A γ m μ := by
          intro h; rw [h, sub_self] at h1
          have : (0 : ℝ) < 2 * μ / k := by
            have : (1 : ℝ) < μ := by rw [hIooIdentity] at hμ; exact hμ.1
            positivity
          linarith
        have hμ0 : 0 ≤ μ := by rw [hIooIdentity] at hμ; linarith [hμ.1]
        simp only [ht, Cone.toNNRealInProof_6, hNeInProof, if_false]
        rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0]
        have : μ / k + μ / k = 2 * μ / k := by ring
        push_cast
        linarith
    · simp [hHchain_2 m μ hμ, hoff α m μ hμ, hoff γ m μ hμ]
  have hmeas : ∀ m, Measurable (t m) := by
    intro m
    have h1 : MeasurableSet {μ | A α m μ = A γ m μ} :=
      measurableSet_eq_fun ((hA α).1 m) ((hA γ).1 m)
    exact Measurable.ite h1 measurable_const (measurable_real_toNNReal.div_const _)
  have hHchain : ∀ m μ, (0 : ℝ) ≤ t m μ := fun m μ => (t m μ).2
  have cardNonneg_3 : ∀ m μ, t m μ ≤ A α m μ := by
    intro m μ
    have := heightLogHeight m μ
    have h2 := hHchain m μ
    have h3 : (0 : ℝ) ≤ A γ m μ := (A γ m μ).2
    exact_mod_cast (by linarith : (t m μ : ℝ) ≤ A α m μ)
  have hchain : ∀ m μ, (A α (m + 1) μ : ℝ) ≤ A γ m μ := by
    intro m μ
    by_cases hμ : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p
    · exact_mod_cast (hac m μ hμ).2
    · simp [hoff α (m + 1) μ hμ, hoff γ m μ hμ]
  have hAddEqBy_92 : ∀ m μ, (A α (m + 1) μ : ℝ) - t (m + 1) μ ≤ A α m μ - t m μ := by
    intro m μ
    have h1 := heightLogHeight m μ
    have h2 := hHchain (m + 1) μ
    have h3 := hchain m μ
    have h4 := hHchain m μ
    linarith
  have hAddEqBy_84 : ∀ m μ, (A γ (m + 1) μ : ℝ) + t (m + 1) μ ≤ A γ m μ + t m μ := by
    intro m μ
    have h1 := heightLogHeight (m + 1) μ
    have h2 := hHchain (m + 1) μ
    have h3 := hchain m μ
    have h4 := hHchain m μ
    linarith
  have valueEqZero_19 : ∀ m, n ≤ m → t m = 0 := by
    intro m hm
    funext μ
    simp [ht, Cone.toNNRealInProof_6, (hA α).2.2.2 m hm, (hA γ).2.2.2 m hm]
  have hsa : MeasurableCondition n (A α - t) := by
    refine ⟨fun m => ((hA α).1 m).sub (hmeas m), ?_, ?_, ?_⟩
    · obtain ⟨B, hB⟩ := (hA α).2.1
      exact ⟨B, fun m μ => (tsub_le_self).trans (hB m μ)⟩
    · intro m μ
      have e1 : ((A α - t) (m + 1) μ : ℝ) = A α (m + 1) μ - t (m + 1) μ := by
        simp only [Pi.sub_apply]; exact NNReal.coe_sub (cardNonneg_3 (m + 1) μ)
      have e2 : ((A α - t) m μ : ℝ) = A α m μ - t m μ := by
        simp only [Pi.sub_apply]; exact NNReal.coe_sub (cardNonneg_3 m μ)
      have := hAddEqBy_92 m μ
      exact_mod_cast (show ((A α - t) (m + 1) μ : ℝ) ≤ (A α - t) m μ by rw [e1, e2]; exact this)
    · intro m hm
      show A α m - t m = 0
      rw [valueEqZero_19 m hm, (hA α).2.2.2 m hm]
      simp
  have hscImpl : MeasurableCondition n (A γ + t) := by
    refine ⟨fun m => ((hA γ).1 m).add (hmeas m), ?_, ?_, ?_⟩
    · obtain ⟨B, hB⟩ := (hA α).2.1
      obtain ⟨B', hB'⟩ := (hA γ).2.1
      refine ⟨B' + B, fun m μ => add_le_add (hB' m μ) ((cardNonneg_3 m μ).trans (hB m μ))⟩
    · intro m μ
      have := hAddEqBy_84 m μ
      exact_mod_cast this
    · intro m hm
      show A γ m + t m = 0
      rw [valueEqZero_19 m hm, (hA γ).2.2.2 m hm]
      simp
  intro β
  by_cases hNeInProof_8 : β = γ
  · subst hNeInProof_8
    simpa [Function.update_apply] using hscImpl
  · by_cases hβα : β = α
    · subst hβα
      simpa [Function.update_apply, hNeInProof_8] using hsa
    · simpa [Function.update_apply, hNeInProof_8, hβα] using hA β

theorem coneLeMatrix_3 (hW : IooCondition) {n : ℕ} {T matrixInProof_20 lo hi : ℝ} (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, MeasurableCondition n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k) (hhi : hi ≤ matrixInProof_20)
    (hac : ∀ i, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (hMatrixBound : ∀ m μ, (A α m μ : ℝ) - A γ m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧
      (A α m μ : ℝ) - A γ m μ ≤ μ) (hlo : 0 < lo) (hlh : lo ≤ hi) :
    (k : ℝ) * √(∑ β, Cone.finrankZMod p n ((Function.update (Function.update A α (A α - Cone.toNNRealInProof_6 k (A α) (A γ))) γ
        (A γ + Cone.toNNRealInProof_6 k (A α) (A γ))) β) (A β)) ≤ 2 * matrixInProof_20 * T := by
  exact coneLeMatrix_5 hW hT hn hA hαγ hk hhi hac hMatrixBound hlo hlh

end ZeroFreeHalfPlane
