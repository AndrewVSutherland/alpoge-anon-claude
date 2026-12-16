module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.PrimeAlgebraicNumbers

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_5
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem oneBound_42 (E : LocalResolutionData L) : 1 ≤ E.sc.lo := by
  obtain ⟨⟨-, -, -, hβ, hlo, -⟩, -⟩ := E.logBound
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hAddBound_15 : 1 ≤ E.g.β := le_trans (one_le_pow₀ hT) hβ
  have logInProof_149 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  exact le_trans (one_le_pow₀ logInProof_149) hlo

theorem existsLocalResolutionData_2 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ m r : ℕ, 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
    (r : ℝ) ≤ E.Z ^ 3 → ∃ e : ℕ, E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e) ∧ E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 2) ∧
      E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 4) := by
  refine ⟨0, fun E _ m r hm realInProof_34 _ hr => ?_⟩
  have hZImpl := E.hZBound
  have ncardInProof_6 : 5 ≤ E.P := E.mBound
  have hLogPow : (5 : ℝ) ≤ E.P := by exact_mod_cast ncardInProof_6
  have hP0 : (0 : ℝ) < E.P := by linarith
  have hLogLeS : 1 ≤ Real.log E.P := by
    have h := Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ (E.P : ℝ) by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at h
  have hPowEqPowLePowRight_95 : √E.Z ≤ E.Z := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hSqrtEqMulNonneg : 0 ≤ √E.Z := Real.sqrt_nonneg _
  have hOneLeLo := oneBound_42 E
  have hArithmeticIdentity : (E.υ : ℝ) ≤ 1 + 2 * √E.Z := by
    have h1 : (E.P : ℝ) ^ E.υ ≤ E.P * E.sc.lo ^ 2 := E.hPowBound_21
    have h2 := Real.log_le_log (pow_pos hP0 _) h1
    rw [Real.log_pow, Real.log_mul hP0.ne' (pow_pos (by linarith) 2).ne', Real.log_pow] at h2
    push_cast at h2
    have h3 := E.hLogLeSqrt_2
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ E.υ - 1 by linarith) (show (0 : ℝ) ≤ Real.log E.P - 1 by linarith)]
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌈E.Z ^ 3⌉₊ := ⟨_, rfl⟩
  have hZ0 : (0 : ℝ) ≤ E.Z := by linarith
  have hEquivIdentity : E.Z ^ 3 ≤ s := by rw [hs]; exact Nat.le_ceil _
  have hPowEqCeilLtAddOne : (s : ℝ) < E.Z ^ 3 + 1 := by rw [hs]; exact Nat.ceil_lt_add_one (pow_nonneg hZ0 3)
  have hPowIdentity_904 : E.Z ≤ E.Z ^ 3 :=
    calc E.Z = E.Z * 1 := by ring
      _ ≤ E.Z * E.Z ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hZ0
      _ = E.Z ^ 3 := by ring
  have hSubringEqMulLeMulOfNonnegLeft : E.Z * E.Z ≤ E.Z ^ 3 :=
    calc E.Z * E.Z = E.Z * E.Z * 1 := by ring
      _ ≤ E.Z * E.Z * E.Z := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hZ0 hZ0)
      _ = E.Z ^ 3 := by ring
  have hY : E.sc.Y ^ m ≤ (E.P : ℝ) ^ s := by
    refine (le_abs_self _).trans ?_
    rw [abs_pow]
    rcases eq_or_ne E.sc.Y 0 with h0 | h0
    · rw [h0, abs_zero, zero_pow (by omega)]
      exact (pow_pos hP0 _).le
    · have hA : 0 < |E.sc.Y| := abs_pos.2 h0
      rw [← Real.log_le_log_iff (pow_pos hA _) (pow_pos hP0 _), Real.log_pow, Real.log_pow, Real.log_abs]
      have h1 := E.hLogLeSqrt
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have h2 : (m : ℝ) * Real.log E.sc.Y ≤ m * √E.Z := mul_le_mul_of_nonneg_left h1 hm0
      have h3 : (m : ℝ) * √E.Z ≤ E.Z * E.Z := mul_le_mul realInProof_34 hPowEqPowLePowRight_95 hSqrtEqMulNonneg hZ0
      have h4 : (s : ℝ) ≤ s * Real.log E.P := by
        nlinarith [mul_nonneg (Nat.cast_nonneg s : (0 : ℝ) ≤ s) (show (0 : ℝ) ≤ Real.log E.P - 1 by linarith)]
      linarith
  have hexpImpl : s + 7 * E.υ ≤ ⌈E.Z ^ 5⌉₊ := by
    have h5 : E.Z ^ 5 ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := Nat.le_ceil _
    have hPowEqLeTrans_7 : 1 ≤ E.Z ^ 3 := one_le_pow₀ (by linarith)
    have hPowEqPowLePowRight_6 : 100 ^ 2 * E.Z ^ 3 ≤ E.Z ^ 5 := by
      have e : E.Z ^ 5 = E.Z ^ 2 * E.Z ^ 3 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have h : ((s + 7 * E.υ : ℕ) : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := by push_cast; linarith
    exact_mod_cast h
  have hrs : r ≤ s := by exact_mod_cast hr.trans hEquivIdentity
  have hOneBound_29 : E.Υ = E.P ^ E.υ := rfl
  have key : ∀ e', s + 2 * E.υ ≤ e' → e' + E.υ ≤ ⌈E.Z ^ 5⌉₊ → E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e') := by
    intro e' h1 h2
    refine ⟨?_, ?_, Or.inl ?_⟩
    · have hPowEqLocalResolutionData : ((E.Υ : ℕ) : ℝ) ^ 2 = (E.P : ℝ) ^ (2 * E.υ) := by
        rw [hOneBound_29]
        push_cast
        rw [← pow_mul, mul_comm]
      rw [hPowEqLocalResolutionData]
      push_cast
      calc E.sc.Y ^ m * (E.P : ℝ) ^ (2 * E.υ) ≤ (E.P : ℝ) ^ s * (E.P : ℝ) ^ (2 * E.υ) :=
            mul_le_mul_of_nonneg_right hY (by positivity)
        _ = (E.P : ℝ) ^ (s + 2 * E.υ) := by rw [pow_add]
        _ ≤ (E.P : ℝ) ^ e' := pow_le_pow_right₀ (by linarith) h1
    · rw [hOneBound_29, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · show E.P ^ e' * E.Υ ≤ E.P ^ ⌈E.Z ^ 5⌉₊
      rw [hOneBound_29, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) h2
  refine ⟨s + 2 * E.υ, key (s + 2 * E.υ) le_rfl (by omega), ?_, ?_⟩
  · have e2 : E.P ^ (s + 2 * E.υ) * E.Υ ^ 2 = E.P ^ (s + 4 * E.υ) := by
      rw [hOneBound_29, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e2]
    exact key (s + 4 * E.υ) (by omega) (by omega)
  · have e4 : E.P ^ (s + 2 * E.υ) * E.Υ ^ 4 = E.P ^ (s + 6 * E.υ) := by
      rw [hOneBound_29, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e4]
    exact key (s + 6 * E.υ) (by omega) (by omega)

theorem tEq_2 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ m r q : ℕ, 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
    (r : ℝ) ≤ E.Z ^ 3 → E.NumberFieldCloseLogHeightSetupData m r q → IntegralIdentityLogCondition E.w E.sc m q := by
  refine ⟨7, fun E hE m r q _ _ _ _ hS => ?_⟩
  obtain ⟨hS1, hS2, frameInProof_2⟩ := hS
  have hZImpl := E.hZBound
  have hZ0 : (0 : ℝ) ≤ E.Z := by linarith
  have ncardInProof_6 : 5 ≤ E.P := E.mBound
  have hP0 : (0 : ℝ) < E.P := by exact_mod_cast (show 0 < E.P by omega)
  have hOneLeLo := oneBound_42 E
  have hOneLeIffNeZeroIdentity : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne E.Υ)
  have hq1Impl : 1 ≤ q := by
    have h : 1 ≤ E.P ^ r * E.Υ ^ 2 :=
      Nat.one_le_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ (NeZero.ne _)))
    omega
  have hTopEqLeTrans : q ≤ E.top := by
    rcases frameInProof_2 with h | h
    · exact le_trans (Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero (NeZero.ne E.Υ))) h
    · exact h.le
  refine ⟨?_, ?_⟩
  · have hLeSelfPowIdentity : E.sc.lo ≤ (E.Υ : ℝ) ^ 2 := by
      have h1 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
        have h := E.hPowBound_9
        show E.sc.lo ^ 2 ≤ ((E.P ^ E.υ : ℕ) : ℝ)
        push_cast
        exact h
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ E.sc.lo - 1 by linarith) (show (0 : ℝ) ≤ E.sc.lo by linarith),
        mul_nonneg (show (0 : ℝ) ≤ (E.Υ : ℝ) - 1 by linarith) (show (0 : ℝ) ≤ (E.Υ : ℝ) by linarith)]
    rcases lt_or_ge (E.sc.Y ^ m) 0 with hneg | hnn
    · have h : E.sc.Y ^ m * E.sc.lo < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
      have hq0Impl : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      linarith
    · exact le_trans (mul_le_mul_of_nonneg_left hLeSelfPowIdentity hnn) hS1
  · have hMulLeM : (1 : ℝ) ≤ q := by exact_mod_cast hq1Impl
    have logInProof_150 : Real.log q ≤ ⌈E.Z  ^ 5⌉₊ * Real.log E.P := by
      have h : (q : ℝ) ≤ (E.P : ℝ)    ^ ⌈E.Z ^ 5⌉₊ := by exact_mod_cast hTopEqLeTrans
      calc Real.log q ≤ Real.log ((E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊) := Real.log_le_log (by linarith) h
        _ = _ := Real.log_pow _ _
    have hdP : (Fintype.card E.w.D    : ℝ) * Real.log E.P ≤ E.Z := by
      have h1 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
      have h2 := Real.log_le_log (pow_pos hP0 _) h1
      rw [Real.log_pow] at h2
      have h3 := Real.log_le_sub_one_of_pos (show 0 < E.Z by linarith)
      linarith
    have hLogEqLogNonneg_15 : 0 ≤ Real.log E.P   := Real.log_nonneg (by linarith [show (5 : ℝ) ≤ E.P by exact_mod_cast ncardInProof_6])
    have hPowEqPowNonneg_19 : 0 ≤ E.Z ^ 5 := pow_nonneg hZ0 5
    have complexInProof_9 : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one hPowEqPowNonneg_19).le
    have hT : E.Z ^ 7 ≤ E.sc.T :=     hE.2.1
    have hd0Impl : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have h6Impl : E.Z ≤ E.Z ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have h7 : 2 * E.Z ^ 6 ≤ E.Z ^     7 := by
      rw [pow_succ]
      nlinarith [pow_nonneg hZ0 6]
    calc (Fintype.card E.w.D : ℝ)     * Real.log q ≤ Fintype.card E.w.D * (⌈E.Z ^ 5⌉₊ * Real.log E.P) :=
          mul_le_mul_of_nonneg_left   logInProof_150 hd0Impl
      _ = ⌈E.Z ^ 5⌉₊ * (Fintype.card  E.w.D * Real.log E.P) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul complexInProof_9 hdP (mul_nonneg hd0Impl hLogEqLogNonneg_15) (by linarith)
      _ = E.Z ^ 6 + E.Z := by ring
      _ ≤ E.Z ^ 7 := by linarith
      _ ≤ E.sc.T := hT

end ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_5

end
