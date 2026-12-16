module

public import P.ResidueBoxFamilies.GaloisShiftParameters.AntitoneIco
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory

open ZeroFreeHalfPlane

def expToNat {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50) (k₀ k₁ : ℤ) : TendstoFinsetSumCondition :=
  ⟨h * Real.exp (k₀ * η), η, (k₁ - k₀).toNat, by positivity, hη, existsCongr⟩

theorem expIffMul {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50) (k₀ k₁ : ℤ) (i : ℕ) (μ : ℝ) :
    μ ∈ (expToNat hh hη existsCongr k₀ k₁).tendstoGtElimDistinct i ↔ 0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 = k₀ + i := by
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, expToNat, Set.mem_Ioc]
  have e1 : h * Real.exp (k₀ * η) * Real.exp (i * η) = h * Real.exp (((k₀ + i : ℤ) : ℝ) * η) := by
    rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
  have e2 : h * Real.exp (k₀ * η) * Real.exp ((i + 1) * η) =
      h * Real.exp ((((k₀ + i : ℤ) : ℝ) + 1) * η) := by
    rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
  rw [e1, e2, sub_eq_iff_eq_add, Int.ceil_eq_iff]
  constructor
  · rintro ⟨hl, hr⟩
    have hμ : 0 < μ := lt_trans (by positivity) hl
    refine ⟨hμ, ?_, ?_⟩
    · have := Real.log_lt_log (by positivity) hl
      rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      rw [Real.log_div hμ.ne' hh.ne', lt_div_iff₀ hη]
      push_cast at this ⊢
      linarith
    · have := Real.log_le_log hμ hr
      rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      rw [Real.log_div hμ.ne' hh.ne', div_le_iff₀ hη]
      push_cast at this ⊢
      linarith
  · rintro ⟨hμ, hl, hr⟩
    rw [Real.log_div hμ.ne' hh.ne', lt_div_iff₀ hη] at hl
    rw [Real.log_div hμ.ne' hh.ne', div_le_iff₀ hη] at hr
    push_cast at hl hr
    constructor
    · rw [← Real.exp_log hμ, ← Real.exp_log hh, ← Real.exp_add]
      exact Real.exp_lt_exp.2 (by push_cast; linarith)
    · rw [← Real.exp_log hμ, ← Real.exp_log hh, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by push_cast; linarith)

theorem measurableConditionOfApply_2 (P : MatrixInProof) {m : ℕ} {k₀ k₁ : ℤ} (hP : P.SubringLamCondition m k₀ k₁) {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (existsCongr : η ≤ 1 / 50) :
    MeasurableCondition m (P.of_applyInProof h η) ∧ (∀ j μ, P.of_applyInProof h η j μ ≤ 1) ∧
      (expToNat hh hη existsCongr k₀ k₁).LamCondition (P.of_applyInProof h η) ∧
      ∀ j μ, P.of_applyInProof h η j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + (expToNat hh hη existsCongr k₀ k₁).K),
        μ ∈ (expToNat hh hη existsCongr k₀ k₁).tendstoGtElimDistinct i := by
  obtain ⟨hanti, hle, hzeroImpl, hsupp⟩ := hP
  have hsup : ∀ j μ, P.of_applyInProof h η j μ ≠ 0 → ∃ i < (expToNat hh hη existsCongr k₀ k₁).K,
      μ ∈ (expToNat hh hη existsCongr k₀ k₁).tendstoGtElimDistinct i := by
    intro j μ hNeInProof
    unfold MatrixInProof.of_applyInProof at hNeInProof
    split_ifs at hNeInProof with hμ
    · obtain ⟨hk0Impl, hk1Impl⟩ := hsupp j _ hNeInProof
      refine ⟨(⌈Real.log (μ / h) / η⌉ - 1 - k₀).toNat, ?_, ?_⟩
      · show _ < (k₁ - k₀).toNat
        omega
      · rw [expIffMul]
        exact ⟨hμ, by omega⟩
    · exact absurd rfl hNeInProof
  have hle1 : ∀ j μ, P.of_applyInProof h η j μ ≤ 1 := by
    intro j μ
    unfold MatrixInProof.of_applyInProof
    split_ifs
    · exact hle _ _
    · exact zero_le_one
  refine ⟨⟨fun j => ?_, ⟨1, hle1⟩, fun j μ => ?_, fun j hj => ?_⟩, hle1, ⟨?_, ?_⟩, ?_⟩
  · have hc : Measurable fun μ : ℝ => ⌈Real.log (μ / h) / η⌉ :=
      Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)
    unfold MatrixInProof.of_applyInProof
    exact Measurable.ite measurableSet_Ioi ((measurable_of_countable fun k : ℤ => P j (k - 1)).comp hc)
      measurable_const
  · unfold MatrixInProof.of_applyInProof
    split_ifs
    · exact hanti _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold MatrixInProof.of_applyInProof
    split_ifs
    · exact hzeroImpl _ _ hj
    · rfl
  · intro j i _ μ hμ μ' hμ'
    rw [expIffMul] at hμ hμ'
    unfold MatrixInProof.of_applyInProof
    rw [if_pos hμ.1, if_pos hμ'.1, hμ.2, hμ'.2]
  · intro j μ hoff
    by_contra hNeInProof
    obtain ⟨i, hi, hμ⟩ := hsup j μ hNeInProof
    exact hoff i hi hμ
  · intro j μ hNeInProof
    obtain ⟨i, hi, hμ⟩ := hsup j μ hNeInProof
    exact ⟨i, Finset.mem_Ico.2 ⟨Nat.zero_le _, by simpa using hi⟩, hμ⟩

end ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory
