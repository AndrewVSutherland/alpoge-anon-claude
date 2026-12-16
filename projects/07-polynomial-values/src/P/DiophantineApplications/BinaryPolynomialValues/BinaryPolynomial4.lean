module
public import P.DiophantineApplications.BinaryPolynomialValues.DistBound

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
namespace MemOfPredEqEtaTheory
open MvPolynomial

def binaryPolynomial_15 (α β γ δ : ℚ) : BinaryPolynomial →ₐ[ℚ] BinaryPolynomial :=
  aeval ![C α * X 0 + C β * X 1, C γ * X 0 + C δ * X 1]

theorem binaryPolynomialEqAlgHom (α β γ δ α' β' γ' δ' : ℚ) (h₁ : α * α' + β * γ' = 1) (h₂ : α * β' + β * δ' = 0)
    (h₃ : γ * α' + δ * γ' = 0) (h₄ : γ * β' + δ * δ' = 1) :
    (binaryPolynomial_15 α' β' γ' δ').comp (binaryPolynomial_15 α β γ δ) = AlgHom.id ℚ BinaryPolynomial := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp only [binaryPolynomial_15, AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_add, map_mul, aeval_C,
      algebraMap_eq, aeval_X, Matrix.cons_val_one]
    refine MvPolynomial.funext fun x => ?_
    simp only [map_add, map_mul, eval_C, eval_X]
    linear_combination x 0 * h₁ + x 1 * h₂
  · simp only [binaryPolynomial_15, AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_mul,
      aeval_C, algebraMap_eq, aeval_X]
    refine MvPolynomial.funext fun x => ?_
    simp only [map_add, map_mul, eval_C, eval_X]
    linear_combination x 0 * h₃ + x 1 * h₄

def binaryPolynomial_51 (α β γ δ : ℚ) (h : α * δ - β * γ ≠ 0) : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial :=
  AlgEquiv.ofAlgHom (binaryPolynomial_15 α β γ δ)
    (binaryPolynomial_15 (δ / (α * δ - β * γ)) (-β / (α * δ - β * γ)) (-γ / (α * δ - β * γ))
      (α / (α * δ - β * γ)))
    (binaryPolynomialEqAlgHom _ _ _ _ _ _ _ _ (by linear_combination mul_inv_cancel₀ h) (by ring) (by ring)
      (by linear_combination mul_inv_cancel₀ h))
    (binaryPolynomialEqAlgHom _ _ _ _ _ _ _ _ (by linear_combination mul_inv_cancel₀ h) (by ring) (by ring)
      (by linear_combination mul_inv_cancel₀ h))

theorem binaryPolynomialIdentity_2 (α β γ δ : ℚ) (h : α * δ - β * γ ≠ 0) (p : BinaryPolynomial) :
    binaryPolynomial_51 α β γ δ h p = binaryPolynomial_15 α β γ δ p := rfl

theorem degreeOfLeOne_2 (p₁ p₂ p₃ p₄ p₅ : ℚ) :
    degreeOf 0 (C p₁ * (X 0 * X 1) + C p₂ * X 1 ^ 2 + C p₃ * X 0 + C p₄ * X 1 + C p₅ : BinaryPolynomial) ≤ 1 := by
  have hClosedBallMembership : degreeOf 0 (X 0 : BinaryPolynomial) ≤ 1 := by simp
  have hX1 : degreeOf 0 (X 1 : BinaryPolynomial) = 0 := degreeOf_X_of_ne (by decide)
  have hAddNeZero_5 : degreeOf 0 (X 1 ^ 2 : BinaryPolynomial) = 0 := degreeOf_X_pow_of_ne 2 (by decide)
  have hC : ∀ a : ℚ, degreeOf 0 (C a : BinaryPolynomial) = 0 := fun a => degreeOf_C a 0
  have hmul : ∀ p q : BinaryPolynomial, degreeOf 0 (p * q) ≤ degreeOf 0 p + degreeOf 0 q := degreeOf_mul_le 0
  have haddImpl : ∀ p q : BinaryPolynomial, degreeOf 0 (p + q) ≤ max (degreeOf 0 p) (degreeOf 0 q) :=
    degreeOf_add_le 0
  have h₁ : degreeOf 0 (C p₁ * (X 0 * X 1) : BinaryPolynomial) ≤ 1 :=
    (hmul _ _).trans (by have := hmul (X 0) (X 1); rw [hC]; omega)
  have h₂ : degreeOf 0 (C p₂ * X 1 ^ 2 : BinaryPolynomial) ≤ 1 := (hmul _ _).trans (by rw [hC, hAddNeZero_5]; omega)
  have h₃ : degreeOf 0 (C p₃ * X 0 : BinaryPolynomial) ≤ 1 := (hmul _ _).trans (by rw [hC]; omega)
  have h₄ : degreeOf 0 (C p₄ * X 1 : BinaryPolynomial) ≤ 1 := (hmul _ _).trans (by rw [hC, hX1]; omega)
  refine (haddImpl _ _).trans (max_le ((haddImpl _ _).trans (max_le ((haddImpl _ _).trans (max_le
    ((haddImpl _ _).trans (max_le h₁ h₂)) h₃)) h₄)) (by rw [hC]; omega))

theorem binaryPolynomialEqPow (A B C' D E G α β γ δ : ℚ) (hz : A * α ^ 2 + B * α * γ + C' * γ ^ 2 = 0) :
    binaryPolynomial_15 α β γ δ (distBound_4 A B C' D E G) =
      C (2 * A * α * β + B * (α * δ + β * γ) + 2 * C' * γ * δ) * (X 0 * X 1) +
        C (A * β ^ 2 + B * β * δ + C' * δ ^ 2) * X 1 ^ 2 + C (D * α + E * γ) * X 0 +
        C (D * β + E * δ) * X 1 + C G := by
  simp only [distBound_4, binaryPolynomial_15, map_add, map_mul, map_pow, aeval_C, algebraMap_eq, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine MvPolynomial.funext fun x => ?_
  simp only [map_add, map_mul, map_pow, eval_C, eval_X]
  linear_combination x 0 ^ 2 * hz

theorem distBound_198 (A B C' D E G α β γ δ : ℚ) (hdetImpl : α * δ - β * γ ≠ 0) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hz : A * α ^ 2 + B * α * γ + C' * γ ^ 2 = 0) :
    PrimeNeZeroCondition (distBound_4 A B C' D E G) arithmeticAbelianHeights_3 := by
  refine ⟨binaryPolynomial_51 α β γ δ hdetImpl, 0, ?_, ?_, ?_⟩
  · simp [finsuppEqAdd, ev, binaryPolynomialIdentity_2, binaryPolynomial_15]
  · rw [binaryPolynomialIdentity_2, binaryPolynomialEqPow A B C' D E G α β γ δ hz]
    exact degreeOfLeOne_2 _ _ _ _ _
  · intro c hc
    refine ⟨0, fun t ht => ?_⟩
    simp only [finsuppEqAdd, ev, binaryPolynomialIdentity_2, binaryPolynomial_15, aeval_X, arithmeticAbelianHeights_3, Set.mem_ofPred_eq]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero, map_add,
      map_mul, eval_C, eval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> positivity

end MemOfPredEqEtaTheory
end Arithmetic.Deduction.BinaryValues
