import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticCondition3
import P.ArithmeticVariants.EffectiveNumberFieldBounds.MvPolynomial

noncomputable section

namespace Arithmetic.TangentFormHeights.IdealMvPolynomialBaseDenData

open NumberField Height MvPolynomial Module

namespace UnivGcdCondition_11

theorem degreeEqD_3 {q D : ℕ} {μ : Fin q →₀ ℕ} (h : μ ∈ univImage q D) : μ.degree = D := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp h
  rw [Finsupp.degree_eq_sum]
  simpa using Finset.Nat.mem_antidiagonalTuple.mp ht

theorem monomialLeOne_3 {σ : Type*} (μ : σ →₀ ℕ) :
    ∑ s ∈ (monomial μ (1 : ℤ)).support, |((monomial μ (1 : ℤ)).coeff s : ℝ)| ≤ 1 := by
  classical
  simp [support_monomial]

theorem maxEqOne_4 (F : Type) [Field F] [NumberField F] (q D : ℕ) :
    max (mulHeightBound fun μ : univImage q D => monomial μ.1 (1 : F)) 1 = 1 := by
  refine le_antisymm ?_ (le_max_right _ _)
  have h := Arithmetic.V.BoundedDegreeImpl.maxLeFinrank (F := F)
    (fun μ : univImage q D => monomial μ.1 (1 : ℤ)) le_rfl fun μ => monomialLeOne_3 μ.1
  simpa [map_monomial] using h

end UnivGcdCondition_11

theorem univImageMonomial : UnivGcdCondition_11 := by
  intro F _ _ q D x
  have hhom : ∀ μ : univImage q D, (monomial μ.1 (1 : F)).IsHomogeneous D :=
    fun μ => isHomogeneous_monomial _ (UnivGcdCondition_11.degreeEqD_3 μ.2)
  have key := logHeight_eval_le hhom x
  rw [UnivGcdCondition_11.maxEqOne_4, Real.log_one, zero_add] at key
  exact key

end Arithmetic.TangentFormHeights.IdealMvPolynomialBaseDenData
