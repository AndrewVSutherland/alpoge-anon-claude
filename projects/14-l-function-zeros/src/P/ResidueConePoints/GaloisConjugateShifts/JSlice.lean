module

public import P.ResidueConePoints.GaloisConjugateShifts.Slice

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.JMinLeMinTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.GaloisConjugateShifts

def logInProof_8 (h η μ : ℝ) : ℤ := ⌈Real.log (μ / h) / η⌉ - 1

theorem expStrictBound_12 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (logInProof_8 h η μ * η) < μ ∧ μ ≤ h * Real.exp ((logInProof_8 h η μ + 1) * η) := by
  have hc1 := Int.ceil_lt_add_one (Real.log (μ / h) / η)
  have hc2Impl := Int.le_ceil (Real.log (μ / h) / η)
  have formHeightInProof_9 : 0 < μ / h := div_pos hμ hh
  unfold logInProof_8
  push_cast
  constructor
  · have h1 : ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) * η < Real.log (μ / h) := by
      have := (lt_div_iff₀ hη).1 (by linarith : (⌈Real.log (μ / h) / η⌉ : ℝ) - 1 < Real.log (μ / h) / η)
      linarith
    have h2 := (Real.lt_log_iff_exp_lt formHeightInProof_9).1 h1
    rw [lt_div_iff₀ hh] at h2
    linarith
  · have h1 : Real.log (μ / h) ≤ ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) * η := by
      have := (div_le_iff₀ hη).1 hc2Impl
      linarith
    have h2 := (Real.log_le_iff_le_exp formHeightInProof_9).1 h1
    rw [div_le_iff₀ hh] at h2
    linarith

theorem logEqK {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) {K : ℤ} (h1 : h * Real.exp (K * η) < μ)
    (h2 : μ ≤ h * Real.exp ((K + 1) * η)) : logInProof_8 h η μ = K := by
  have hμ : 0 < μ := lt_of_le_of_lt (by positivity) h1
  have formHeightInProof_9 : 0 < μ / h := div_pos hμ hh
  have l1 : (K : ℝ) * η < Real.log (μ / h) := by
    rw [Real.lt_log_iff_exp_lt formHeightInProof_9, lt_div_iff₀ hh]
    linarith
  have l2Impl : Real.log (μ / h) ≤ ((K : ℝ) + 1) * η := by
    rw [Real.log_le_iff_le_exp formHeightInProof_9, div_le_iff₀ hh]
    linarith
  unfold logInProof_8
  have : ⌈Real.log (μ / h) / η⌉ = K + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor
    · rw [lt_div_iff₀ hη]; linarith
    · rw [div_le_iff₀ hη]; linarith
  rw [this]
  ring

theorem matrixEqLog_3 {P : MatrixInProof} {h η μ : ℝ} {j : ℕ} (hμ : 0 < μ) : MatrixInProof.of_applyInProof P h η j μ = P j (logInProof_8 h η μ) := by
  simp [MatrixInProof.of_applyInProof, hμ, logInProof_8]

theorem oneIdentity_146 (g : ℕ → ℝ → ℝ≥0) (hanti : ∀ j' j μ, j' ≤ j → g j μ ≤ g j' μ) (hle : ∀ j μ, g j μ ≤ 1)
    {h η : ℝ} {m j : ℕ} (hj : j < m) (K : ℤ) :
    j < rangeFilter_8 g h η m K ↔ ∀ μ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) → g j μ = 1 := by
  classical
  have hdownImpl : ∀ j' j'', j' ≤ j'' → (∀ μ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) → g j'' μ = 1) →
      ∀ μ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) → g j' μ = 1 := by
    intro j' j'' hjj hP μ h1 h2
    exact le_antisymm (hle j' μ) ((hP μ h1 h2).symm.le.trans (hanti j' j'' μ hjj))
  unfold rangeFilter_8
  constructor
  · intro hlt
    by_contra hP
    have hsub : ((Finset.range m).filter fun j'' =>
        ∀ μ : ℝ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) → g j'' μ = 1) ⊆ Finset.range j := by
      intro j'' hHyDistinct
      simp only [Finset.mem_filter, Finset.mem_range] at hHyDistinct ⊢
      by_contra hgeImpl
      exact hP (hdownImpl j j'' (not_lt.1 hgeImpl) hHyDistinct.2)
    have := (Finset.card_le_card hsub).trans_eq (Finset.card_range j)
    omega
  · intro hP
    have hsub : Finset.range (j + 1) ⊆ ((Finset.range m).filter fun j'' =>
        ∀ μ : ℝ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) → g j'' μ = 1) := by
      intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_range] at hj' ⊢
      exact ⟨by omega, hdownImpl j' j (by omega) hP⟩
    have := (Finset.card_range (j + 1)).symm.le.trans (Finset.card_le_card hsub)
    omega

theorem rangeBound_45 (x : ℝ) (D : ℕ) :
    ((Finset.range D).filter fun α : ℕ => (α : ℝ) < x ∧ x < α + 2).card ≤ 2 := by
  classical
  have hsub : ((Finset.range D).filter fun α : ℕ => (α : ℝ) < x ∧ x < α + 2) ⊆ Finset.Ico (⌈x⌉₊ - 2) ⌈x⌉₊ := by
    intro α hα
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hα ⊢
    have h1 : α < ⌈x⌉₊ := Nat.lt_ceil.2 hα.2.1
    have h2 : ⌈x⌉₊ ≤ α + 2 := Nat.ceil_le.2 (by push_cast; exact hα.2.2.le)
    omega
  calc _ ≤ (Finset.Ico (⌈x⌉₊ - 2) ⌈x⌉₊).card := Finset.card_le_card hsub
    _ = ⌈x⌉₊ - (⌈x⌉₊ - 2) := Nat.card_Ico _ _
    _ ≤ 2 := by omega

theorem sliceBound {D : ℕ} {Θ : ℝ} (hΘ : 0 < Θ) {a : ℕ → ℝ → ℝ≥0} {j' j : ℕ} {μ : ℝ} (α : ℕ)
    (h : a j μ ≤ a j' μ) : slice D Θ a α j μ ≤ slice D Θ a α j' μ := by
  unfold slice
  refine min_le_min le_rfl (Real.toNNReal_le_toNNReal ?_)
  have : (a j μ : ℝ) ≤ a j' μ := by exact_mod_cast h
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left this hD
  have := div_le_div_of_nonneg_right this hΘ.le
  linarith

end ArtinLSeries.GaloisConjugateShifts.JMinLeMinTheory
