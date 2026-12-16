import P.AbcPolynomialMethod.SubspaceTheoremEstimates.ExplicitBoundsCondition

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

theorem idealNeZero_3 (v : FinitePlace F) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≠ 0 := by
  exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot

theorem logIdentity_64 (T : Finset (FinitePlace F)) :
    Real.log (idealAbsNorm T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
  unfold idealAbsNorm
  exact Real.log_prod fun v _ => idealNeZero_3 v

theorem logNonneg_31 (T : Finset (FinitePlace F)) : 0 ≤ Real.log (idealAbsNorm T) := by
  rw [logIdentity_64]
  exact Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _

theorem logLeLogIdeal_2 {N : ℕ} (T : Finset (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) :
    ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) -
        Real.log (idealAbsNorm T) ≤ logIdeal_3 T a := by
  rw [logIdentity_64, ← Finset.sum_sub_distrib]
  unfold logIdeal_3
  refine Finset.sum_le_sum fun v _ => ?_
  have hl := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
  have hs : (∑ i, (a v i : ℝ)) ≤ (((∑ i, a v i) - 1 : ℕ) : ℝ) + 1 := by
    have h : ∑ i, a v i ≤ (∑ i, a v i) - 1 + 1 := by omega
    exact_mod_cast h
  rw [← Finset.sum_mul]
  have := mul_le_mul_of_nonneg_right hs hl
  linarith

theorem logDiscr_15 : ExplicitBoundsCondition_25 := by
  intro IsUnitSubmonoidCondition expInProof_149 N q d t u hN F _ _ hd B hB T infinitePlaceInProof_42 submoduleZMod_2 y hy c a J hc hw hvImpl hvol hJImpl ξ hξ hMonoIdentity_5
  simp only [arithmeticRothExplicitBounds, arithmeticRoth_26] at hJImpl
  push_cast at hJImpl
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have hT := logNonneg_31 T
  have hB1 : 0 ≤ Real.log (maxHouse B) := Real.log_nonneg (le_max_left _ _)
  have hLtOfLtOfLeIdentity_3 : 0 ≤ logDiscr_6 T B := by unfold logDiscr_6; linarith
  have listHeightLog : logDiscr_3 B ≤ logDiscr_6 T B := by unfold logDiscr_3 logDiscr_6; linarith
  have intermediateFieldInProof_131 : Real.log (idealAbsNorm T) ≤ logDiscr_6 T B := by unfold logDiscr_6; linarith
  have hd1Impl : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) ≤ (IsUnitSubmonoidCondition N q d (2 * t + 1) u : ℝ) := Nat.cast_nonneg _
  have hk : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h1 := mul_nonneg hA hLtOfLtOfLeIdentity_3
  have h2 := mul_le_mul_of_nonneg_left intermediateFieldInProof_131 (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1))
  have h3 := mul_le_mul_of_nonneg_left listHeightLog hA
  have h5 := mul_le_mul_of_nonneg_left intermediateFieldInProof_131 (Nat.cast_nonneg (α := ℝ) (explicitBounds_41 N q (2 * t + 1)))
  have h6Impl := mul_nonneg (Nat.cast_nonneg (α := ℝ) (explicitBounds_41 N q (2 * t + 1))) hLtOfLtOfLeIdentity_3
  have h4 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1)) hLtOfLtOfLeIdentity_3
  have hJ0Impl : 0 ≤ J := by linarith
  have hDMemJ : J ≤ (d : ℝ) * J := le_mul_of_one_le_left hJ0Impl hd1Impl
  have hT2Impl : Real.log (idealAbsNorm T) ≤ (d : ℝ) * J / (2 * ((t : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine expInProof_149 N q d (2 * t + 1) u hN F hd B hB T infinitePlaceInProof_42 submoduleZMod_2 y hy c a J hc hw hvImpl ?_ (by linarith)
      (by linarith) ξ hξ hMonoIdentity_5
  · have hden : ((2 * t + 1 : ℕ) : ℝ) + 1 = 2 * ((t : ℝ) + 1) := by push_cast; ring
    rw [hden]
    have hX : (d : ℝ) * J / ((t : ℝ) + 1) = 2 * ((d : ℝ) * J / (2 * ((t : ℝ) + 1))) := by
      rw [show (2 : ℝ) * ((t : ℝ) + 1) = ((t : ℝ) + 1) * 2 by ring, ← div_div]
      ring
    rw [hX] at hvol
    have hex := logLeLogIdeal_2 T a
    linarith

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
