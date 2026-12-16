import P.BombieriLangHeights.AmpleCotangent.LogConditionCondition

noncomputable section

namespace Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3

open MvPolynomial Module Height AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory

open Classical in
def AbsoluteValueAmpleCotangentCondition : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (τ : Type) [Fintype τ] (Λ : Set τ) (z : τ → F) (q : ℕ)
    (y : Fin q → τ → F) (b : τ), (∀ l, v (z l) ≤ v (z b)) → (∀ l ∈ Λ, z l ≠ 0) → ∀ I : Fin (q + 1) → τ,
    v (AmpleCotangent.matrixCons_2 z y I) / (∏ t, v (if I t ∈ Λ then z (I t) else z b)) * v (z b) ^ (q + 1) ≤
      ⨆ p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ), v (matrixInProof_80 Λ z (Fin.cons z y) p.1 p.2)

def ArithmeticCondition_456 : Prop :=
  AevalIsHomogeneousCondition → MvPolynomialIsHomogeneousCondition_42 → CharZeroMvPolynomialCondition_44 → CharZeroMvPolynomialCondition_36 → AbsoluteValueLinearIndependent → AbsoluteValueAmpleCotangentCondition →
    FinrankHomogeneousSubmoduleCondition → MatrixHomogeneousSubmoduleCondition → AbsoluteValueMvPolynomialCondition_5 → AbsoluteValueMvPolynomialCondition_4 → AbsoluteValueCardCondition → AbsoluteValueMvPolynomialCondition_3 → CharZeroMvPolynomialCondition_40

end Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3
