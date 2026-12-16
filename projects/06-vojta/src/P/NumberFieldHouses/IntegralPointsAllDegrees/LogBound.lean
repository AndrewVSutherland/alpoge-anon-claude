import P.NumberFieldHouses.IntegralPointsAllDegrees.LamNonneg
import P.NumberFieldHouses.IntegralPointsAllDegrees.SupportHouse

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module Height Polynomial Arithmetic.D

variable {F : Type} [Field F] [NumberField F]

theorem abcStatementBound_14 (x y : F) : AbcStatement.ht (x + y) ≤ AbcStatement.ht x + AbcStatement.ht y + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have mapDomainEqDegree : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have h := logHeight₁_add_le x y
  rw [mapDomainEqDegree] at h
  unfold AbcStatement.ht
  rw [div_le_iff₀ hd]
  have e : (logHeight₁ x / finrank ℚ F + logHeight₁ y / finrank ℚ F + Real.log 2) * finrank ℚ F =
      logHeight₁ x + logHeight₁ y + finrank ℚ F * Real.log 2 := by
    field_simp
  rw [e]
  linarith

theorem abcStatementLeLog_10 (n : ℕ) : AbcStatement.ht (n : F) ≤ Real.log (1 + n) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have mapDomainEqDegree : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have e : (n : F) = ∑ _k ∈ Finset.range n, (1 : F) := by simp
  have h := logHeight₁_sum_le (Finset.range n) (fun _ => (1 : F))
  simp only [logHeight₁_one, Finset.sum_const_zero, add_zero, Finset.card_range, mapDomainEqDegree] at h
  have differentiableOnEqExp : Real.log n ≤ Real.log (1 + n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.log_le_log (by exact_mod_cast hn) (by linarith)
  unfold AbcStatement.ht
  rw [e, div_le_iff₀ hd]
  nlinarith

theorem abcStatementBound_21 (u : F) (n : ℕ) :
    AbcStatement.ht (u + n) ≤ AbcStatement.ht u + Real.log 2 + Real.log (1 + n) := by
  linarith [abcStatementBound_14 u (n : F), abcStatementLeLog_10 (F := F) n]

theorem abcStatementBound_6 (u : F) (n : ℕ) :
    AbcStatement.ht (u - n) ≤ AbcStatement.ht u + Real.log 2 + Real.log (1 + n) := by
  have h1 := (Arithmetic.F.finrankFinrankPos_2 F (u - n)).2.2.2.2
  have h2 := abcStatementBound_21 (-u) n
  have h3 := (Arithmetic.F.finrankFinrankPos_2 F u).2.2.2.2
  rw [show -(u - n) = -u + n by ring] at h1
  linarith

theorem logBound_225 {d D j : ℕ} (hd : 1 ≤ d) (hj : j ≤ d + D) :
    Real.log (1 + j) ≤ 1 + Real.log d + D := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hj' : (j : ℝ) ≤ d + D := by exact_mod_cast hj
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have h1 : (1 : ℝ) + j ≤ (2 * d) * (1 + D) := by nlinarith
  have h2 : Real.log (1 + j) ≤ Real.log 2 + Real.log d + Real.log (1 + D) := by
    rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
    exact Real.log_le_log (by positivity) h1
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h4 : Real.log (1 + D) ≤ D := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + D by linarith)
    linarith
  linarith

theorem logBound_244 : 1 + Real.log (finrank ℚ F) ≤ cfInProof_2 F := by
  have h0 : 0 ≤ Real.log (finrank ℚ F) := Real.log_natCast_nonneg _
  have h1 := valueNonneg_11 F
  unfold cfInProof_2
  nlinarith

end Arithmetic.AllDegreesForm
