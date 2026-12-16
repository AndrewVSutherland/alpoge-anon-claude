module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LogPowPowPos

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisTopTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem topBound_2 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r : ℕ) (a : MeasurableBddAboveCarrier L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → MeasurableBddAboveCarrier.subringInProof_3 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.NumberFieldCloseLogHeightSetupData m r E.top →
      E.MatrixPosCardBitsData m a E.top ∧ E.MatrixPosCardBitsData m a (E.localResolutionData E.υ) := by
  obtain ⟨c, hc⟩ := IsGaloisNeZeroTheory_5.tEq_2 (L := L)
  refine ⟨c, fun E hE m r a hm realInProof_34 hmn ha hr hS => ?_⟩
  have hadm := hc E hE m r E.top hm realInProof_34 hmn hr hS
  refine ⟨⟨hm, hmn, realInProof_34, ha, hadm⟩, ⟨hm, hmn, realInProof_34, ha, ?_⟩⟩
  obtain ⟨hS1, hS2, -⟩ := hS
  have ncardInProof_6 : 5 ≤ E.P := E.mBound
  have hArithmeticIdentity : E.υ ≤ ⌈E.Z ^ 5⌉₊ := by
    have h1 : E.P ^ E.υ ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := by
      have h2 : E.P ^ E.υ ≤ E.P ^ r * E.Υ ^ 2 := by
        show E.P ^ E.υ ≤ E.P ^ r * (E.P ^ E.υ) ^ 2
        calc E.P ^ E.υ ≤ (E.P ^ E.υ) ^ 2 := Nat.le_self_pow (by norm_num) _
          _ ≤ E.P ^ r * (E.P ^ E.υ) ^ 2 := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
      exact h2.trans hS2
    exact (Nat.pow_le_pow_iff_right (by omega)).1 h1
  have hTopEqBy_3 : E.localResolutionData E.υ * E.Υ = E.top := by
    show E.P ^ (⌈E.Z ^ 5⌉₊ - E.υ) * E.P ^ E.υ = E.P ^ ⌈E.Z ^ 5⌉₊
    rw [← pow_add, Nat.sub_add_cancel hArithmeticIdentity]
  have htop : (E.localResolutionData E.υ : ℝ) * E.Υ = E.top := by exact_mod_cast hTopEqBy_3
  have hOneLeIffNeZeroIdentity : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne E.Υ)
  have hOneLeLo : 1 ≤ E.sc.lo := by
    obtain ⟨⟨-, -, -, hβ, hlo, -⟩, -⟩ := E.logBound
    have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
    have hAddBound_15 : 1 ≤ E.g.β := le_trans (one_le_pow₀ hT) hβ
    have logInProof_149 : 1 ≤ E.g.β * E.sc.T := by nlinarith
    exact le_trans (one_le_pow₀ logInProof_149) hlo
  have hLeSelfPowIdentity : E.sc.lo ≤ E.Υ := by
    have h1 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have h := E.hPowBound_9
      show E.sc.lo ^ 2 ≤ ((E.P ^ E.υ : ℕ) : ℝ)
      push_cast
      exact h
    nlinarith
  have hd1Impl : (1 : ℝ) ≤ E.localResolutionData E.υ := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (E.localResolutionData E.υ))
  refine ⟨?_, ?_⟩
  · rcases lt_or_ge (E.sc.Y ^ m) 0 with hneg | hnn
    · have h : E.sc.Y ^ m * E.sc.lo < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
      linarith
    · have h1 : E.sc.Y ^ m * E.Υ * E.Υ ≤ E.localResolutionData E.υ * E.Υ := by
        rw [htop]
        nlinarith
      have h2 : E.sc.Y ^ m * E.Υ ≤ E.localResolutionData E.υ := le_of_mul_le_mul_right h1 (by linarith)
      exact le_trans (mul_le_mul_of_nonneg_left hLeSelfPowIdentity hnn) h2
  · have hle : (E.localResolutionData E.υ : ℝ) ≤ E.top := by
      rw [← htop]
      nlinarith
    have differentiableOnEqExp : Real.log (E.localResolutionData E.υ) ≤ Real.log E.top := Real.log_le_log (by linarith) hle
    have hd0Impl : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_left differentiableOnEqExp hd0Impl) hadm.2

end ArtinLSeries.LocalResolutionData.IsGaloisTopTheory

end
