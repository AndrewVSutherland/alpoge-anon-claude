import P.FixedDegreeWittMethod.WittCoordinateIdeals.SharpInequalityFixedDegree
import P.SzpiroConjecture.SzpiroFromAbc.CorollariesLogHcond

namespace Arithmetic.AddAssocFactorialTheory
open Corollaries

def factorialInProof_181 (d n : ℕ) : ℕ := 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2)

theorem szpiroFieldSharpConstEqFactorial : szpiroFieldSharpConst factorialInProof_181 =
    fun d m => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72 := by
  funext d m
  rw [szpiroFieldSharpConst, factorialInProof_181, szpiroIndex, add_assoc (36 * m)]

theorem factorialIdentity_15 : corollariesInProof_37 factorialInProof_181 =
    fun d m => 2 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (3 * m + 9) ^ 2) + 15 := by
  funext d m
  rw [corollariesInProof_37, factorialInProof_181, corollariesInProof_35, add_assoc (3 * m)]

theorem abcStatementSharpInequalityAt (d t : ℕ) : AbcStatement.SharpInequalityAt d (1 / ((t : ℝ) + 1)) (factorialInProof_181 d t) := by
  rw [factorialInProof_181]
  exact FixedDegree.sharpInequalityFixedDegree d t

theorem szpiroConjectureSharpOverField : ∀ C, (C = fun d m : ℕ => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) →
    SzpiroFieldSharpWith C ∧ JInvariantHeightFieldSharpWith C ∧ GeneralisedSzpiroFieldSharpWith C := fun C hC => by
  rw [hC, ← szpiroFieldSharpConstEqFactorial]
  exact ⟨(corollariesInProof_156 _ abcStatementSharpInequalityAt).1, (corollariesInProof_156 _ abcStatementSharpInequalityAt).2,
    (corollariesInProof_151 _ abcStatementSharpInequalityAt).1⟩

theorem factorialGt_13 :
    NumberFieldFinrankCondition_91 fun d m => 2 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (3 * m + 9) ^ 2) + 15 := by
  rw [← factorialIdentity_15]
  exact (corollariesInProof_151 _ abcStatementSharpInequalityAt).2

end Arithmetic.AddAssocFactorialTheory
