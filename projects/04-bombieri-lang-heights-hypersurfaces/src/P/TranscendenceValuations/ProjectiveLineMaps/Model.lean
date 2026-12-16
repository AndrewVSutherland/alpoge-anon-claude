import P.TranscendenceValuations.ProjectiveLineMaps.MkOfDetNeZeroGeneralLinearGroup
import P.TranscendenceValuations.ProjectiveLineMaps.IsPreperiodicPt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ProjectiveLineDynamics.mvPolynomialInProof_2
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

theorem modelInProof_31 : modelInProof_2 → M3Impl → NumberFieldFinrankCondition_80 → ∀ de, ContainsSpecialLinearNumberField de → ContainsSpecialLinearNumberField_5 de := by
  intro m0 maxLeMaxRightMap mvPolynomialIInfNonnegMap de h hde factorialBound
  obtain ⟨c, hc, h⟩ := h hde factorialBound
  obtain ⟨C, -, maxLeMaxRightMap⟩ := maxLeMaxRightMap de hde
  refine ⟨c, hc, fun K _ _ f T hT => h K f T fun x hx => ?_⟩
  obtain ⟨m, n, hmn, a, ha, e⟩ := hT x hx
  have it : ∀ n, f.arithmeticActionImpl^[n] (homogeneousCoords x) ≠ 0 ∧ hvImpl f (f.arithmeticActionImpl^[n] (homogeneousCoords x)) = (de : ℝ) ^ n * hvImpl f (homogeneousCoords x) := by
    intro n
    induction n with
    | zero => exact ⟨Pt.valueNeZero_10 x, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(m0 K de f).2.2.2.2.2.2.2.1 _ ih.1, by rw [(maxLeMaxRightMap K f _ ih.1).2.2.2.1, ih.2, pow_succ']; ring⟩
  have k := (it n).2
  rw [e, (maxLeMaxRightMap K f _ (it m).1).2.2.2.2.1 a ha, (it m).2] at k
  have lt : (de : ℝ) ^ m < (de : ℝ) ^ n := pow_lt_pow_right₀ (by exact_mod_cast hde) hmn
  have z : hvImpl f (homogeneousCoords x) = 0 := (mul_eq_mul_right_iff.1 k).resolve_left lt.ne
  rw [sizeIdentity_5, z]
  exact div_nonneg ((Nat.cast_nonneg _).trans (mvPolynomialIInfNonnegMap de hde K f ∅).1)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))

end ProjectiveLineDynamics.mvPolynomialInProof_2
