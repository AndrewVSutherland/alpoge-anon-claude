import P.NumberFieldHouses.HomogeneousProjections.IsWeightedHomogeneousLead
import P.NumberFieldHouses.HomogeneousProjections.Subalgebra
import P.NumberFieldHouses.HomogeneousProjections.MvPolynomialIsHomogeneous

noncomputable section
namespace Arithmetic.IntegralPoints
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open D

theorem isHomogeneousXAevalX : PrimeCharPCondition_35 := by
  intro p hp K hK hKpImpl r m P A subalgebraInProof_4 E1Impl e n c k hm hr1 hP hA hE0 hE1 hrel hk1Impl hk
  have hL := powEqAeval_8 (p := p) (K := K) mvPolynomialIsHomogeneous_13 (isHomogeneous_X K (1 : Fin 2))
    (by simp) (T := e) (n := n)
  obtain ⟨a, b, hη, ha, hb⟩ := hL
  simp only [aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero] at hη
  have hg := sumMemRange_10 (p := p) m (e * 1 + n + 1)
  have h1 : (C m : idealMvPowerSeries K notAlgebraicIndependent) ^ p - (X (isTranscendenceBasisEqTrdeg 3 0) * X (isTranscendenceBasisEqTrdeg 0 0) + X (isTranscendenceBasisEqTrdeg 4 0) * X (isTranscendenceBasisEqTrdeg 2 0)) ^ p =
      (r 1).coeff 0 ^ p := by
    rw [hr1, sub_pow_char]
  have h2 := geom_sum₂_mul ((C m : idealMvPowerSeries K notAlgebraicIndependent) ^ p)
    ((X (isTranscendenceBasisEqTrdeg 3 0) * X (isTranscendenceBasisEqTrdeg 0 0) + X (isTranscendenceBasisEqTrdeg 4 0) * X (isTranscendenceBasisEqTrdeg 2 0)) ^ p) (e * 1 + n + 1)
  have hexpImpl : (C m : idealMvPowerSeries K notAlgebraicIndependent) ^ (p * (e * 1 + n + 1)) =
      (X (isTranscendenceBasisEqTrdeg 3 0) * X (isTranscendenceBasisEqTrdeg 0 0) + X (isTranscendenceBasisEqTrdeg 4 0) * X (isTranscendenceBasisEqTrdeg 2 0)) ^ (p * (e * 1 + n + 1)) +
      (r 1).coeff 0 ^ p * ∑ i ∈ Finset.range (e * 1 + n + 1), ((C m : idealMvPowerSeries K notAlgebraicIndependent) ^ p) ^ i *
        ((X (isTranscendenceBasisEqTrdeg 3 0) * X (isTranscendenceBasisEqTrdeg 0 0) + X (isTranscendenceBasisEqTrdeg 4 0) * X (isTranscendenceBasisEqTrdeg 2 0)) ^ p) ^ (e * 1 + n + 1 - 1 - i) := by
    rw [pow_mul, pow_mul]
    linear_combination (-1 : idealMvPowerSeries K notAlgebraicIndependent) * h2 + (∑ i ∈ Finset.range (e * 1 + n + 1), ((C m : idealMvPowerSeries K notAlgebraicIndependent) ^ p) ^ i *
      ((X (isTranscendenceBasisEqTrdeg 3 0) * X (isTranscendenceBasisEqTrdeg 0 0) + X (isTranscendenceBasisEqTrdeg 4 0) * X (isTranscendenceBasisEqTrdeg 2 0)) ^ p) ^ (e * 1 + n + 1 - 1 - i)) * h1
  have hidImpl := mulEqAdd_42 hexpImpl hη hrel
  have hk' : 2 * ((n : ℝ) + 1 + ((e * 1 : ℕ) : ℝ)) + c ≤ k := by
    rw [mul_one]
    exact_mod_cast hk
  have hLr : ((e * 1 + n + 1 : ℕ) : ℝ) = ((e * 1 : ℕ) : ℝ) + n + 1 := by push_cast; ring
  have hLogBound : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
  have ht : (0 : ℝ) ≤ ((e * 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  obtain ⟨hw0, hw1⟩ := coeffMemSubmodule_3 r hk1Impl 0
  have he := (coeffMemSubmodule_3 r hk1Impl 1).1
  have hmem : (C m : idealMvPowerSeries K notAlgebraicIndependent) ^ (p * (e * 1 + n + 1)) * P ∈
      (Submodule.span K {grpOver p notAlgebraicIndependent K (X 0) ^ (n + 1)} ⊔ submoduleInProof_15 p K 2 k r) * submoduleDep p notAlgebraicIndependent K 1 k := by
    rw [hidImpl]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine add_mem (qMemDep (mulMemDep ha hA) ?_) (qMemDep (mulMemDep hb hP) ?_) <;> linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0) (qMemDep (mulMemDep ha hE0) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1) (qMemDep (mulMemDep ha hE1) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right he) (qMemDep (mulMemDep hg hP) (by linarith))
  have hu : (m ^ (p * (e * 1 + n + 1)))⁻¹ • ((C m : idealMvPowerSeries K notAlgebraicIndependent) ^ (p * (e * 1 + n + 1)) * P) = P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one, one_mul]
  rw [← hu]
  exact Submodule.smul_mem _ _ hmem

end Arithmetic.IntegralPoints
