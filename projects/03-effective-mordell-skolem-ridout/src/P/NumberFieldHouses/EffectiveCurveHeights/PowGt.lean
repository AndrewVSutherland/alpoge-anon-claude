import P.NumberFieldHouses.EffectiveCurveHeights.Shift
import P.NumberFieldHouses.IntegralPointsAllDegrees.SupportHouse
import P.NumberFieldHouses.EffectiveCurveHeights.EvalNeZero
import P.NumberFieldHouses.EffectiveCurveHeights.ChartSupport
import P.NumberFieldHouses.EffectiveCurveHeights.IrreducibleLift
import P.NumberFieldHouses.EffectiveCurveHeights.JLeSubring
import P.NumberFieldHouses.EffectiveCurveHeights.SupportCoeffLePow
import P.NumberFieldHouses.EffectiveCurveHeights.AbcStatementIdentity

noncomputable section
namespace Arithmetic.EffectiveCurveHeights
open D E

section HyperbolicUniformPointsCondition
variable {F : Type} [Field F] [NumberField F]

private theorem valueNonneg_2 (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem singleIdentity_7 : AbcStatement.ht (1 : F) = 0 := by
  rw [AbcStatement.ht, Height.logHeight₁_one, zero_div]

private theorem logBound_10 (n : ℕ) : AbcStatement.ht (n : F) ≤ n := by
  have h := PairFilterLogUpdateCommData.abcStatementBound (0 : F) n
  have h0 : AbcStatement.ht (0 : F) = 0 := by rw [AbcStatement.ht, Height.logHeight₁_zero, zero_div]
  rw [zero_add, h0, zero_add] at h
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem mvPolynomialLeAbcStatement {σ : Type} (c : F) : hP (MvPolynomial.C c : MvPolynomial σ F) ≤ AbcStatement.ht c := by
  classical
  unfold hP
  by_cases hc : c = 0
  · subst hc
    simp [valueNonneg_2]
  · simp [MvPolynomial.support_C, hc]

private theorem valueNonneg_107 {σ : Type} (P : MvPolynomial σ F) : 0 ≤ hP P :=
  Finset.sum_nonneg fun _ _ => valueNonneg_2 _

end HyperbolicUniformPointsCondition

theorem powGt_11 : D.NumberFieldMvPolynomialCondition_58 (fun N => 100 * (N + 1) ^ 6) := by
  intro N F _ _ hN G hS
  have hG0Impl : G ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := hS.2 (fun _ => 1) fun h => one_ne_zero (congrFun h 0)
    simp at hi
  obtain ⟨u, v, hu, hvImpl, hc⟩ := SmoothEtaleChart.evalNeZero hS.1 hG0Impl
  obtain ⟨j, hj, hR⟩ := SmoothEtaleChart.jLeSubring hN hS hc
  have hH := SmoothEtaleChart.supportCoeffLePow (F := F) hS.1 hu hvImpl
  have hA := valueNonneg_107 G
  set A := hP G with hAEqAdd
  set Q : ℝ := ((N : ℝ) + 1) ^ 6 with hQEqAdd
  have hQ1Impl : (1 : ℝ) ≤ Q := one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hQ2Impl : ((N : ℝ) + 1) ^ 2 ≤ Q := pow_le_pow_right₀ hN1 (by norm_num)
  have hPowBound_80 : ((N : ℝ) + 1) ^ 3 ≤ Q := pow_le_pow_right₀ hN1 (by norm_num)
  have hOneLeMul_3 : 0 ≤ Q * A := mul_nonneg (by linarith) hA
  refine ⟨SmoothEtaleChart.existsMatrixFull G u v, 1, j, MvPolynomial.C ((j : F) ^ 2),
    ⟨le_rfl, by omega, SmoothEtaleChart.chartSupport hS.1 hc, MvPolynomial.isHomogeneous_C _ _,
      SmoothEtaleChart.irreducibleLift hS hc, hR⟩, ?_, ?_⟩
  · have hj1 : (j : ℝ) ≤ 2 * Q := by
      have : j ≤ 2 * (N + 1) ^ 6 :=
        hj.trans (Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_left (Nat.le_succ N) 3).trans
          (Nat.pow_le_pow_right (Nat.succ_pos N) (by norm_num))))
      rw [hQEqAdd]
      exact_mod_cast this
    have hj2 : ((j ^ 2 : ℕ) : ℝ) ≤ 4 * Q := by
      have : j ^ 2 ≤ 4 * (N + 1) ^ 6 := by
        calc j ^ 2 ≤ (2 * N ^ 3) ^ 2 := Nat.pow_le_pow_left hj 2
          _ = 4 * N ^ 6 := by ring
          _ ≤ 4 * (N + 1) ^ 6 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.le_succ N) 6)
      rw [hQEqAdd]
      exact_mod_cast this
    have h3 := logBound_10 (F := F) j
    have h4 : hP (MvPolynomial.C ((j : F) ^ 2) : subringInProof_4 F) ≤ ((j ^ 2 : ℕ) : ℝ) := by
      refine (mvPolynomialLeAbcStatement _).trans ?_
      have := logBound_10 (F := F) (j ^ 2)
      rwa [Nat.cast_pow] at this
    rw [singleIdentity_7]
    push_cast
    nlinarith
  · intro P _ hPG i k hi
    push_cast
    rcases SmoothEtaleChart.abcStatementIdentity_4 hS.1 hu hvImpl hc hPG hi with h | ⟨s, t, hst, h⟩
    · left
      nlinarith
    · right
      refine ⟨s, t, hst, ?_⟩
      have hT := valueNonneg_2 t
      have h5 : 3 * ((N : ℝ) + 1) ^ 3 * (1 + AbcStatement.ht t) ≤ 3 * Q * (1 + AbcStatement.ht t) := by
        gcongr
      have hLogLePow_11 : 0 ≤ Q * AbcStatement.ht t := mul_nonneg (by linarith) hT
      nlinarith

end Arithmetic.EffectiveCurveHeights
