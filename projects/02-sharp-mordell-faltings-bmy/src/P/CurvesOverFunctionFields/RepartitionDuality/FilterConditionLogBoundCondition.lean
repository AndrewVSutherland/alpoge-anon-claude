import P.CurvesOverFunctionFields.PlacesAndReductionData.GenusLogBoundCondition

noncomputable section

namespace Arithmetic.FunctionFieldCurves

variable (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def existsMvPolynomialAeval_3 : Subfield F where
  carrier := {f | ∀ (j : F ≃+* F) (σ : Ω ≃ₐ[ℂ] Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → j f = f}
  mul_mem' ha hb j σ h := by rw [map_mul, ha j σ h, hb j σ h]
  add_mem' ha hb j σ h := by rw [map_add, ha j σ h, hb j σ h]
  one_mem' j _ _ := map_one j
  zero_mem' j _ _ := map_zero j
  neg_mem' ha j σ h := by rw [map_neg, ha j σ h]
  inv_mem' a ha j σ h := by rw [map_inv₀, ha j σ h]

def ClosedSubMatrixActData (g n : ℕ) (K : Type) [Field K] [Algebra ℂ K] : Prop :=
  ∃ (i : logBound_13 Ω F →ₐ[ℂ] K) (p : Fin n → existsMvPolynomialAeval_3 Ω F →+* K),
    (∀ l (μ : logBound_13 Ω F) (f : existsMvPolynomialAeval_3 Ω F), f.1 = algebraMap Ω F μ.1 → p l f = i μ) ∧
    IntermediateField.adjoin ℂ (Set.range i ∪ ⋃ l, Set.range (p l)) = ⊤ ∧ Algebra.trdeg ℂ K = (3 * g - 3 + n : ℕ)

def FilterConditionLogBoundCondition : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], FilterCondition Ω F g →
  (∀ σ : Ω ≃ₐ[ℂ] Ω, (∀ μ ∈ logBound_13 Ω F, σ μ = μ) ↔
    ∃ j : F ≃+* F, ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) ∧
  (∀ j : F ≃ₐ[Ω] F, j = 1) ∧ (∀ c, algebraMap Ω F c ∈ existsMvPolynomialAeval_3 Ω F ↔ c ∈ logBound_13 Ω F) ∧
  IntermediateField.adjoin Ω (existsMvPolynomialAeval_3 Ω F : Set F) = ⊤ ∧
  ∀ n, ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K), ClosedSubMatrixActData Ω F g n K

end Arithmetic.FunctionFieldCurves
