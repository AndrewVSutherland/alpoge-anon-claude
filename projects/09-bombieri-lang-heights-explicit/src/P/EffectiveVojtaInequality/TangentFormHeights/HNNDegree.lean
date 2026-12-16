module
public import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticCompletionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.TangentFormHeights.CompletionCondition

open MvPolynomial

namespace IdealMvPolynomialCondition_59

theorem finsuppIdentity_25 {σ : Type} (μ : σ →₀ ℕ) (i : σ) (h : μ i ≠ 0) :
    μ = Finsupp.single i 1 + (μ - Finsupp.single i 1) := by
  ext j
  by_cases hj : i = j
  · subst hj
    simp
    omega
  · simp [hj]

theorem succImpl {K : Type} [Field K] {q n : ℕ} (J : Ideal (MvPolynomial (Fin q) K))
    (hJImpl : ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous n → g ∈ J) (g : MvPolynomial (Fin q) K)
    (hg : g.IsHomogeneous (n + 1)) : g ∈ J := by
  rw [g.as_sum]
  refine J.sum_mem fun μ hμ => ?_
  have hdegImpl : μ.degree = n + 1 := by
    have := hg (mem_support_iff.mp hμ)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    simp at hdegImpl
  obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by simpa using Finsupp.ne_iff.mp hμ0
  have hsplit := finsuppIdentity_25 μ i hi
  have hrestImpl : (μ - Finsupp.single i 1).degree = n := by
    have := congrArg Finsupp.degree hsplit
    rw [map_add, Finsupp.degree_single] at this
    omega
  have hmono : monomial μ (g.coeff μ) = X i * monomial (μ - Finsupp.single i 1) (g.coeff μ) := by
    rw [X, monomial_mul_monomial, one_mul, ← hsplit]
  rw [hmono]
  exact J.mul_mem_left _ (hJImpl _ (isHomogeneous_monomial _ hrestImpl))

end IdealMvPolynomialCondition_59

theorem hNNExistsEqAddOfLe : IdealMvPolynomialCondition_59 := by
  intro K _ q N N' J hNN' hJImpl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNN'
  clear hNN'
  induction k with
  | zero => simpa using hJImpl
  | succ k ih => exact IdealMvPolynomialCondition_59.succImpl J ih

end Arithmetic.TangentFormHeights.CompletionCondition
