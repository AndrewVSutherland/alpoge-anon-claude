import P.NumberFieldHouses.IntegralPointsAllDegrees.Model
import P.NumberFieldHouses.PlaneModels.SupportCoeff
import P.NumberFieldHouses.IntegralPointsAllDegrees.FinrankFinrankPos2
import P.NumberFieldHouses.IntegralPointsAllDegrees.LamNonneg
import P.NumberFieldHouses.IntegralPointsAllDegrees.SupportHouse

namespace Arithmetic.IntegralPoints.AllDegrees
open NumberField AllDegreesForm MvPolynomial

theorem supportCoeff_19 : NumberFieldAlgebraicNumbersCondition_6 := by
  intro δ K _ _ i G H Ω _ _ x y hδ hH hgen
  classical
  obtain ⟨m, z, hm0, -, hz⟩ := finrankFinrankPos_9 K _ G.support fun finsuppAntidiagIffDegree => G.coeff finsuppAntidiagIffDegree
  have hH0 : 0 ≤ H := (D.PairFilterLogUpdateCommData.abcStatementNonneg_3 _).trans (hH 0)
  have hf : 1 ≤ cfInProof_2 K := oneBound_11
  have h1 : (1 : ℝ) ≤ ((δ : ℝ) + 1) ^ 2 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg δ))
  have hsum : ∑ finsuppAntidiagIffDegree ∈ G.support, AbcStatement.ht (G.coeff finsuppAntidiagIffDegree) ≤ ((δ : ℝ) + 1) ^ 2 * H := by
    refine (Finset.sum_le_card_nsmul _ _ H fun finsuppAntidiagIffDegree _ => hH finsuppAntidiagIffDegree).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast IntegralPoints.NumberFieldAlgebraicNumbersCondition_6.supportLePow_3 G hδ) hH0
  have hcoImpl : ∀ finsuppAntidiagIffDegree, (∑ n ∈ G.support, monomial n (z n)).coeff finsuppAntidiagIffDegree = if finsuppAntidiagIffDegree ∈ G.support then z finsuppAntidiagIffDegree else 0 := fun finsuppAntidiagIffDegree => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  refine IntegralPoints.NumberFieldAlgebraicNumbersCondition_6.sMemEval δ K i G Ω x y 1 le_rfl (H + cfInProof_2 K - 1) (by linarith) _ ?_ m hm0
    (∑ n ∈ G.support, monomial n (z n)) (MvPolynomial.ext _ _ fun finsuppAntidiagIffDegree => ?_) (fun finsuppAntidiagIffDegree => ?_) hδ hgen
  · rw [Nat.cast_one, mul_one, sub_add_cancel]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) δ]) (by norm_num))
      (by linarith)
  · rw [coeff_map, coeff_C_mul, hcoImpl]
    split_ifs with h
    · exact (hz finsuppAntidiagIffDegree h).1
    · rw [notMem_support_iff.1 h, map_zero, mul_zero]
  · rw [hcoImpl, Nat.cast_one, mul_one, sub_add_cancel]
    have h2 := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hf)
    have h3 := mul_nonneg (zero_le_one.trans h1) hH0
    split_ifs with h
    · exact (hz finsuppAntidiagIffDegree h).2.trans (by linarith)
    · simp only [map_zero, D.PairFilterLogUpdateCommData.houseEqZero, zero_le_one, max_eq_left, Real.log_one]
      linarith

end Arithmetic.IntegralPoints.AllDegrees
