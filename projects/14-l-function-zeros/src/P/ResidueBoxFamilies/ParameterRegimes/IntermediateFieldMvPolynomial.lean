module
public import P.ResidueBoxFamilies.ParameterRegimes.Update2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FilterExpCondition
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

def elimInrDep_3 (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (s : ℕ) : ℝ :=
  ∑ ℓ : Λ, (MatrixInProof.matrixInProof_42 fun j => f ℓ j + s - m).wt η m 0 (logInProof_3 η)

def LogIntermediateFieldCondition (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (θ : ℝ≥0) (Hn J hToNNRealEqCoeToNNReal_2 hToNNRealEqCoeToNNReal lo U intermediateFieldMvPolynomial_5 ceilInProof_4 ceilInProof_2 ceilInProof_3 intermediateFieldInProof_6 mvPolynomialInProof_23 onePoint_31 intermediateFieldMvPolynomial_4 sqrtBoundCard hFieldSimp intermediateFieldMvPolynomial_3 : ℝ) : Prop :=
  ∀ (s : ℕ) (e : ℕ → ℕ) (A : ℝ≥0) (D R o ε Uc : ℝ), s < m → 1 ≤ e s →
    Hn * J * 2 ^ e s ≤ (2 : ℝ) ^ e (s + 1) → (∀ α ≤ m, hToNNRealEqCoeToNNReal_2 ≤ e α ∧ (e α : ℝ) + 1 ≤ hToNNRealEqCoeToNNReal) →
    1 / 2 + 2 * (θ : ℝ) ≤ A → A ≤ 1 → 0 ≤ D → D + h * elimInrDep_3 η m f (s + 1) * Real.log 2 + intermediateFieldInProof_6 ≤ intermediateFieldMvPolynomial_5 →
    R + mvPolynomialInProof_23 ≤ ceilInProof_4 → 0 ≤ o → o + onePoint_31 ≤ ceilInProof_2 → 0 ≤ ε → ε ≤ ceilInProof_3 → Uc ≤ U →
    hToNNRealEqCoeToNNReal * Real.log 2 + intermediateFieldMvPolynomial_3 ≤ Uc →
    ∀ st : MvPolynomialMatrixCarrier_3 w sc h η m f e A D R o ε,
      ∃ st' : MvPolynomialMatrixCarrier_3 w sc h η m f (updateInProof_2 e s) (A - 2 * θ)
          (D + A * h * (elimInrDep_3 η m f (s + 1) - elimInrDep_3 η m f s) * Real.log 2 + intermediateFieldInProof_6) (R + mvPolynomialInProof_23) (o + onePoint_31) (ε + intermediateFieldMvPolynomial_4),
        ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_119 A (matrixInProof_106 m f))) st.y lo Uc δ →
          ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_119 (A - 2 * θ) (matrixInProof_106 m f))) st'.y lo (Uc - sqrtBoundCard) (δ + hFieldSimp)

def IntermediateFieldMvPolynomial (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (hToNNRealEqCoeToNNReal_2 hToNNRealEqCoeToNNReal lo U intermediateFieldMvPolynomial_5 ceilInProof_4 ceilInProof_2 intermediateFieldInProof_6 mvPolynomialInProof_23 onePoint_31 intermediateFieldMvPolynomial_4 sqrtBoundCard hFieldSimp intermediateFieldMvPolynomial_3 : ℝ) : Prop :=
  ∀ (e₀ : ℕ) (e : ℕ → ℕ) (A : ℝ≥0) (D R o ε Uc : ℝ), (∀ α ≤ m, hToNNRealEqCoeToNNReal_2 ≤ e α ∧ (e α : ℝ) + 1 ≤ hToNNRealEqCoeToNNReal) →
    hToNNRealEqCoeToNNReal_2 ≤ e₀ ∧ (e₀ : ℝ) + 1 ≤ hToNNRealEqCoeToNNReal → A ≤ 1 → 0 ≤ D → D + intermediateFieldInProof_6 ≤ intermediateFieldMvPolynomial_5 → R + mvPolynomialInProof_23 ≤ ceilInProof_4 → 0 ≤ o → o + onePoint_31 ≤ ceilInProof_2 →
    Uc ≤ U → hToNNRealEqCoeToNNReal * Real.log 2 + intermediateFieldMvPolynomial_3 ≤ Uc →
    ∀ st : MvPolynomialMatrixCarrier_3 w sc h η m f e A D R o ε,
      ∃ st' : MvPolynomialMatrixCarrier_3 w sc h η m f (Function.update e 0 e₀) A (D + intermediateFieldInProof_6) (R + mvPolynomialInProof_23) (o + onePoint_31) (ε + intermediateFieldMvPolynomial_4),
        ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_119 A (matrixInProof_106 m f))) st.y lo Uc δ →
          ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_119 A (matrixInProof_106 m f))) st'.y lo (Uc - sqrtBoundCard) (δ + hFieldSimp)

end ArtinLSeries.FilterExpCondition
