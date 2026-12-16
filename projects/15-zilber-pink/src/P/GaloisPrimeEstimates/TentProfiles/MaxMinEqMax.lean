module
public import P.GaloisPrimeEstimates.TentProfiles.MaxMvPolynomial
public import P.GaloisPrimeEstimates.TentProfiles.MvPolynomialEqMin
public import P.GaloisPrimeEstimates.DigitExpansions.Submodule
public import P.GaloisPrimeEstimates.TentProfiles.LamNeZeroCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem FilterPrimesPrimesCondition.maxMinEqMax (j : ℕ) {de e : ℝ} (hde : 0 < de) (he : 0 ≤ e) (logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL : ℝ) (i : ℕ) (μ : ℝ) :
    FilterPrimesPrimesCondition.maxMin_7 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i μ =
      max (min (4 * max (MaxLeMaxAntitoneTheory.pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23 μ) e ((4 * j + 2) ^ 3) i - MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j) 0) 1 +
          min (20 / de * MaxLeMaxAntitoneTheory.pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound μ) e ((4 * j + 2) ^ 3) i) 1 +
          min (20 / de * MaxLeMaxAntitoneTheory.pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL μ) e ((4 * j + 2) ^ 3) i) 1 - 2) 0 := by
  unfold FilterPrimesPrimesCondition.maxMin_7
  set x := MaxLeMaxAntitoneTheory.pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23 μ) e ((4 * j + 2) ^ 3) i - MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j with hxdef
  set B := min (20 / de * MaxLeMaxAntitoneTheory.pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound μ) e ((4 * j + 2) ^ 3) i) 1 with hBdefImpl
  set C := min (20 / de * MaxLeMaxAntitoneTheory.pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL μ) e ((4 * j + 2) ^ 3) i) 1 with hCdef
  have hB : B ≤ 1 := min_le_right _ _
  have hC : C ≤ 1 := min_le_right _ _
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_left hx]
  · have h1 : min (4 * x) 1 ≤ 4 * x := min_le_left _ _
    have h2 : min (4 * max x 0) 1 ≤ 0 := by
      rw [max_eq_right hx.le]
      simp
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]

end ZeroFreeHalfPlane
