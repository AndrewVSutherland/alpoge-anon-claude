module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PrimesIsCoprimeCondition
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.GeneralTypeAdjoin
public import P.LocalDegreesAtPrimes.PadicLogBounds.LogLogNonneg

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.ModelCondition
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

theorem logNonneg_18 (n : ℕ) : 0 ≤ Real.log (2 * (n : ℝ)) := by
  have h : (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem valueNonneg_2 (p : ℤ × ℤ) : 0 ≤ ht p := Real.log_natCast_nonneg _

theorem logBound_288 {H m : ℝ} (hH : 1 ≤ H) (hm : 1 ≤ m) :
    Real.log (2 * H * (2 * m)) ≤ 2 * Real.log (2 * H * m) := by
  have h2 : 2 ≤ 2 * H * m := by nlinarith
  rw [← Real.log_rpow (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  nlinarith

theorem logBound_65 {H m : ℝ} (hH : 1 ≤ H) (hm : 1 ≤ m) : Real.log (2 * m) ≤ Real.log (2 * H * m) := by
  apply Real.log_le_log (by positivity)
  nlinarith

theorem suppLogLeDegSupp {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) (ν : CharZeroInjectiveCondition A) :
    ∑ v, -d.suppLog ν (E.z v) - 360 * E.sumR ^ 2 * (2 * Real.log (2 * E.H * E.sumR)) ≤
      d.degSupp ν (E.sections (2 * E.sumR)) := by
  have h := RedDisjointEmptyLeftTheory.logBound_59 E d ν (le_refl (2 * E.sumR))
  rcases Nat.eq_zero_or_pos E.sumR with h0 | hR
  · simp only [h0, Nat.cast_zero, mul_zero] at h ⊢
    simpa using h
  · have hR1 : (1 : ℝ) ≤ E.sumR := by exact_mod_cast hR
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast RedDisjointEmptyLeftTheory.oneBound_4 E hR
    have hl := logBound_288 hH hR1
    push_cast at h
    nlinarith

theorem lowGam {C : ℝ} (hC : 920 ≤ C) : d.IsCoprimeLogCondition C := by
  intro k E p hc hp
  have hpe := (logLogNonneg_2 d (le_refl 200) E p (CharZeroInjectiveCondition.triv A) (fun _ => ∅) hc hp
    (fun _ _ _ => Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)).1
  simp only [padicValIntLog, Finset.sum_empty, mul_zero, Finset.sum_const_zero, add_zero, zero_sub,
    d.trivEqDeg, d.trivIdentity] at hpe
  have hg := suppLogLeDegSupp d E (CharZeroInjectiveCondition.triv A)
  simp only [d.trivEqDeg, d.trivIdentity, Finset.sum_neg_distrib] at hg
  have hFinrankIdentity := valueNonneg_2 p
  have hn : 0 ≤ ht p * radius (E.ringHomBound (atTopElim p)) ^ 2 := mul_nonneg hFinrankIdentity (sq_nonneg _)
  rcases Nat.eq_zero_or_pos E.sumR with h0 | hR
  · simp only [h0, Nat.cast_zero] at hpe hg ⊢
    nlinarith
  · have hR1 : (1 : ℝ) ≤ E.sumR := by exact_mod_cast hR
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast RedDisjointEmptyLeftTheory.oneBound_4 E hR
    have hl := logBound_65 hH hR1
    have hAlgebraMapNeZero : 0 ≤ Real.log (2 * E.H  * E.sumR) := Real.log_nonneg (by nlinarith)
    have hsq : (1 : ℝ) ≤ (E.sumR : ℝ) ^ 2 := by nlinarith
    have h1 : 200 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.sumR) ≤ 200 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := by
      have := mul_le_mul_of_nonneg_left   hl (by positivity : (0 : ℝ) ≤ 200 * E.sumR ^ 2)
      linarith
    have h2 : 920 * ((E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR)) ≤ C * ((E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR)) :=
      mul_le_mul_of_nonneg_right hC (by   positivity)
    nlinarith

end ZeroFreeHalfPlane.ModelCondition
