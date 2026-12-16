import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticCondition3

noncomputable section

namespace Arithmetic.TangentFormHeights.IdealMvPolynomialBaseDenData

open MvPolynomial

namespace MvPolynomialSelCondition

theorem mMemUnivImage {q D : ℕ} (ν : Fin q →₀ ℕ) (h : ν.degree = D) : ν ∈ univImage q D := by
  refine Finset.mem_map.2 ⟨⇑ν, Finset.Nat.mem_antidiagonalTuple.2 ?_, ?_⟩
  · rw [← h, Finsupp.degree_eq_sum]
  · ext i
    rfl

end MvPolynomialSelCondition

theorem selMatrix : MvPolynomialSelCondition := by
  intro F _ q D β e selImpl he g hg
  set M : Matrix (univImage q D) (univImage q D) F := Matrix.of fun μ ν => (e (selImpl μ)).coeff ν with hM
  set r : univImage q D → F := fun ν => g.coeff ν with hr
  ext ν
  rw [coeff_C_mul, coeff_sum]
  simp only [coeff_C_mul]
  by_cases hν : ν.degree = D
  · have key := congrFun (Matrix.vecMul_vecMul r M.adjugate M) ⟨ν, MvPolynomialSelCondition.mMemUnivImage ν hν⟩
    rw [Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one] at key
    simpa [Matrix.vecMul, dotProduct, hM, hr] using key.symm
  · rw [hg.coeff_eq_zero hν, mul_zero]
    refine (Finset.sum_eq_zero fun μ _ => ?_).symm
    rw [(he (selImpl μ)).coeff_eq_zero hν, mul_zero]

end Arithmetic.TangentFormHeights.IdealMvPolynomialBaseDenData
