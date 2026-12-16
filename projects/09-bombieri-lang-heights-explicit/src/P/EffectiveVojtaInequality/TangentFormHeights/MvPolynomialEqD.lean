import P.EffectiveVojtaInequality.TangentFormHeights.OrderOneCentersIsolated
import P.EffectiveVojtaInequality.TangentFormHeights.IdealZeroMem
import P.EffectiveVojtaInequality.TangentFormHeights.CoeffPush
import P.EffectiveVojtaInequality.TangentFormHeights.HNNDegree
import P.EffectiveVojtaInequality.TangentFormHeights.AevalIdentitySingle
import P.EffectiveVojtaInequality.TangentFormHeights.TotalDegreeHomogeneousComponent
import P.EffectiveVojtaInequality.TangentFormHeights.PolynomialExistsMulAddMulEq
import P.EffectiveVojtaInequality.TangentFormHeights.Single
import P.EffectiveVojtaInequality.TangentFormHeights.MvPolynomialAeval
import P.EffectiveVojtaInequality.TangentFormHeights.MvPolynomial2
import P.EffectiveVojtaInequality.TangentFormHeights.EvalDistinctHomogeneousComponent
import P.EffectiveVojtaInequality.TangentFormHeights.HRootHzero

namespace Arithmetic.TangentFormHeights

open MvPolynomial CompletionCondition

private def symbolInProof : ℕ → ℕ → ℕ
  | 0, _ => 1
  | q + 1, m => symbolInProof q (m ^ 2) + m - 1

private theorem valuePos_246 : ∀ q m, 0 < m → 0 < symbolInProof q m
  | 0, _, _ => Nat.one_pos
  | q + 1, m, hm => by
    have := valuePos_246 q (m ^ 2) (pow_pos hm 2)
    simp only [symbolInProof]
    omega

private theorem powBoundInProof_1854 : ∀ q m, 0 < m → symbolInProof q m ≤ q * m ^ 2 ^ q + 1
  | 0, _, _ => by simp [symbolInProof]
  | q + 1, m, hm => by
    have ih := powBoundInProof_1854 q (m ^ 2) (pow_pos hm 2)
    have hpowImpl : (m ^ 2) ^ 2 ^ q = m ^ 2 ^ (q + 1) := by rw [← pow_mul, pow_succ, mul_comm]
    have hle : m ≤ m ^ 2 ^ (q + 1) := Nat.le_self_pow (pow_ne_zero _ two_ne_zero) m
    rw [hpowImpl] at ih
    simp only [symbolInProof]
    rw [add_mul, one_mul]
    omega

private theorem singleValuePosLt : ∀ q m, 0 < m → InfiniteMvPolynomialCondition_8 q m (symbolInProof q m)
  | 0, m, _ => idealZeroMem m
  | q + 1, m, hm =>
    totalDegreeHomogeneousComponent aevalIdentitySingle q m _
      (hRootHzero hNNExistsEqAddOfLe polynomialExistsMulAddMulEq singleInProof_17 mvPolynomialAeval_38 algebraMapInjective_2 evalDistinctHomogeneousComponent q m _ hm
        (valuePos_246 q (m ^ 2) (pow_pos hm 2)) (singleValuePosLt q (m ^ 2) (pow_pos hm 2)))

theorem mvPolynomialEqD : InfiniteMvPolynomialCondition := by
  intro q m ι K _ _ _ f hf hz g hg
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · cases q with
    | zero => exact idealZeroMem 0 ι K f hf hz g (by simpa [factorialInProof_4] using hg)
    | succ q => exact coeffPush_2 q _ ι K f hf hz g hg
  · exact hNNExistsEqAddOfLe K q (symbolInProof q m) (factorialInProof_4 q m) _ (powBoundInProof_1854 q m hm)
      (fun g' hg' => singleValuePosLt q m hm ι K f hf hz g' hg') g hg

end Arithmetic.TangentFormHeights
