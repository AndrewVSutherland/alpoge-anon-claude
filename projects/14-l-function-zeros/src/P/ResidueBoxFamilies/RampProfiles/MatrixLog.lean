module

public import P.ResidueBoxFamilies.GaloisShiftParameters.AntitoneIco
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory.ToExtBigOperatorsTheory

open ArtinLSeries.FilterExpCondition

theorem matrixLog_3 {f : ℤ → ℕ} {m : ℕ} {η : ℝ} (hη : 0 < η) (hf : ∀ k, f k ≤ m)
    (hw : ∀ k : ℤ, f k ≠ 0 → 0 ≤ k ∧ Real.exp ((k + 1) * η) ≤ 1.8) :
    (MatrixInProof.matrixInProof_42 f).SubringLamCondition m 0 (logInProof_3 η) := by
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · intro a b hab
    simp only [MatrixInProof.matrixInProof_42]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [MatrixInProof.matrixInProof_42]
    split_ifs <;> simp
  · simp only [MatrixInProof.matrixInProof_42]
    have := hf k
    split_ifs with h1
    · omega
    · rfl
  · have hfkImpl : f k ≠ 0 := by
      intro h0
      apply hNeInProof
      simp [MatrixInProof.matrixInProof_42, h0]
    obtain ⟨hk0Impl, hk1Impl⟩ := hw k hfkImpl
    refine ⟨hk0Impl, ?_⟩
    have hl : ((k : ℝ) + 1) * η ≤ Real.log 1.8 := by
      rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
      exact hk1Impl
    have hq : (k : ℝ) + 1 ≤ Real.log 1.8 / η := by
      rw [le_div_iff₀ hη]; exact hl
    have hc : Real.log 1.8 / η ≤ (⌈Real.log 1.8 / η⌉ : ℝ) := Int.le_ceil _
    have : (k : ℝ) + 1 ≤ (⌈Real.log 1.8 / η⌉ : ℝ) := le_trans hq hc
    unfold logInProof_3
    exact_mod_cast (show (k : ℝ) < (⌈Real.log 1.8 / η⌉ : ℝ) by linarith)

end ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory.ToExtBigOperatorsTheory
