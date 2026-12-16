module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ResidueField

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory.IsGaloisMeasureTheoryTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem oneBound_358 (E : LocalResolutionData L) : 1 ≤ E.sc.lo := by
  obtain ⟨⟨-, -, -, hβ, hlo, -⟩, -⟩ := E.logBound
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hAddBound_15 : 1 ≤ E.g.β := le_trans (one_le_pow₀ hT) hβ
  have logInProof_149 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  exact le_trans (one_le_pow₀ logInProof_149) hlo

theorem existsLocalResolutionDataArtin : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, ArtinLSeries.IntegralIdentityLogCondition E.w E.sc F.m F.q₁ := by
  refine ⟨0, fun E _ F => ?_⟩
  have hOneLeLo := oneBound_358 E
  have hLogEqBy_2 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have h := E.hPowBound_9
    unfold LocalResolutionData.Υ
    push_cast
    exact h
  have hOneLeIffNeZeroIdentity : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hOneLeIffNeZeroIdentity_6 : 1 ≤ F.q₁ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hLeTransIdentity_10 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have hAddEqBy_156 : F.q < (F.q₁ + 1) * E.Υ := by
    rw [F.q₁_eq]
    have h1 := Nat.div_add_mod F.q E.Υ
    have h2 := Nat.mod_lt F.q (show 0 < E.Υ by omega)
    nlinarith
  have hadm := F.adm
  unfold ArtinLSeries.IntegralIdentityLogCondition at hadm ⊢
  obtain ⟨-, hadm2⟩ := hadm
  obtain ⟨hCardBound_12, -, -⟩ := F.side
  refine ⟨?_, ?_⟩
  · have hlt : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by exact_mod_cast hAddEqBy_156
    have hk1Impl : (1 : ℝ) ≤ F.q₁ := by exact_mod_cast hOneLeIffNeZeroIdentity_6
    have hOneLeIffNeZero : (1 : ℝ) ≤ E.Υ := by exact_mod_cast hOneLeIffNeZeroIdentity
    have hLeSelfPowIdentity : E.sc.lo ≤ E.Υ := by nlinarith
    rcases le_or_gt (E.sc.Y ^ F.m) 0 with ha | ha
    · have h := mul_le_mul_of_nonneg_right ha (le_trans zero_le_one hOneLeLo)
      linarith
    · rcases Nat.lt_or_ge E.Υ 2 with hOneBound_29 | hOneBound_29
      · have hOneLeIffNeZero_2 : E.Υ = 1 := by omega
        have hDivOneIdentity : F.q₁ = F.q :=  by rw [F.q₁_eq, hOneLeIffNeZero_2, Nat.div_one]
        rw [hOneLeIffNeZero_2] at hCardBound_12 hLeSelfPowIdentity
        rw [hDivOneIdentity]
        push_cast at hCardBound_12 hLeSelfPowIdentity
        have h := mul_le_mul_of_nonneg_left hLeSelfPowIdentity ha.le
        linarith
      · have hPowEqLocalResolutionData : (2 : ℝ) ≤ E.Υ := by exact_mod_cast hOneBound_29
        set a := E.sc.Y ^ F.m with mvPowerSeriesSlice
        set u : ℝ := (E.Υ : ℝ) with hu
        set k : ℝ := (F.q₁ : ℝ) with hk
        have h1 : a * u ^ 3 < k + 1 := by
          by_contra hc
          push_neg at hc
          have := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ u by linarith)
          nlinarith
        have h2 : 4 * u ≤ u ^ 3 := by
          have hu2 : 4 ≤ u ^ 2 := by nlinarith
          have h := mul_le_mul_of_nonneg_left hu2 (by linarith : (0 : ℝ) ≤ u)
          calc 4 * u = u * 4 := by ring
            _ ≤ u * u ^ 2 := h
            _ = u ^ 3 := by ring
        have h3 : a * E.sc.lo ≤ a * u :=    mul_le_mul_of_nonneg_left hLeSelfPowIdentity ha.le
        have h4 : a * (4 * u) ≤ a * u ^     3 := mul_le_mul_of_nonneg_left h2 ha.le
        nlinarith
  · have hCastPosIdentity_4 : (0 : ℝ) < F.q₁ := by exact_mod_cast hOneLeIffNeZeroIdentity_6
    have differentiableOnEqExp : Real.log F.q₁ ≤ Real.log F.q := Real.log_le_log hCastPosIdentity_4 (by exact_mod_cast hLeTransIdentity_10)
    exact le_trans (mul_le_mul_of_nonneg_left differentiableOnEqExp (Nat.cast_nonneg _)) hadm2

end ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory.IsGaloisMeasureTheoryTheory

end
