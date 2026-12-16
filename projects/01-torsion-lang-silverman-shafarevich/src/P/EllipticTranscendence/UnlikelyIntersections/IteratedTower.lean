import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.RingKrullDimRingKrullDimEqOfRingEquiv
import P.EllipticTranscendence.UnlikelyIntersections.ArithmeticAction
import P.EllipticTranscendence.PeriodLattices.EvalEvalCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds

open UpperHalfPlane JInvariantUnlikelyIntersections

noncomputable section

def iteratedTower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ iteratedTower k x

def zilberPinkHeightsIdentity (B : ℕ) : ℕ := 10 ^ 58 * (B + 4)

def Bd (n δ B e : ℕ) (A : ℝ) (D : ℕ) : ℝ :=
  (iteratedTower 40 (n + δ + B + e + 2 ^ 16) : ℝ) * (2 * A * D) ^ ((1 : ℝ) / e)

def EncArrTopEncData (n δ B e : ℕ) (A : ℝ) (D : ℕ) : ℝ := (2 * A * D * Bd n δ B e A D) ^ zilberPinkHeightsIdentity B

def IntermediateFieldFiniteDimensional {n : ℕ} (δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ i k : Fin n, i ≠ k → ∃ G : MvPolynomial (Fin 2) ℂ, G ≠ 0 ∧ G.totalDegree ≤ δ ∧
    MvPolynomial.rename ![i, k] G ∈ p

def MvPolynomialIsHomogeneousCondition_9 {n : ℕ} (K : Set ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  p = Ideal.span {F | F ∈ p ∧ ∀ m, F.coeff m ∈ K}

def DiscriminantCondition_3 (X : ℝ) (x : ℂ) : Prop :=
  ∃ (τ : ℍ) (a b c : ℤ), a ≠ 0 ∧ (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧
    x = discriminantInProof τ ∧ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) ≤ X

def MatrixDerivationCondition {n r : ℕ} {t : Fin r → ℂ} (K₀ : IntermediateField (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) ℂ) (Y X : ℝ)
    (x : Fin n → ℂ) : Prop :=
  FiniteDimensional K₀ (IntermediateField.adjoin K₀ (Set.range x)) ∧
    (Module.finrank K₀ (IntermediateField.adjoin K₀ (Set.range x)) : ℝ) ≤ Y ∧
      (∀ i, IsCMImpl (x i) → DiscriminantCondition_3 X (x i)) ∧
        ∀ (i k : Fin n) (N : ℕ), ¬ IsCMImpl (x i) → DiscriminantCondition N (x i) (x k) → (N : ℝ) ≤ X

def IdealMvPolynomialCondition_66 : Prop :=
  ∀ (n δ h : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ h → p.IsPrime →
    ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) ≤ 1 → IntermediateFieldFiniteDimensional δ p →
      ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → IsCMAlgebraMapCondition {i, k, i', k'} p →
        ∀ X : ℝ, 1 ≤ X → (ballInProof_6 p i k i' k' X).Finite ∧
          ((ballInProof_6 p i k i' k' X).ncard : ℝ) ≤
            (iteratedTower 36 (n + δ + h + 2 ^ 16) : ℝ) * X ^ ((1 : ℝ) / h)

def isCMCondition_3 {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | x ∈ mvPolynomialAeval_3 p ∧ ∃ i k i' k' : Fin n, s(i, k) ≠ s(i', k') ∧ IsCMCondition_2 x i k ∧ IsCMCondition_2 x i' k'}

def SubringConditionCondition : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B →
    ∀ (n δ e D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) ℂ)
      (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ e → AlgebraicIndependent ℚ t →
      FiniteDimensional (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) K₀ → Module.finrank (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) K₀ ≤ D →
      p.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) = 1 → IntermediateFieldFiniteDimensional δ p →
      MvPolynomialIsHomogeneousCondition_9 (K₀ : Set ℂ) p → IsCMAlgebraMapCondition_2 p →
        (isCMCondition_3 p).Finite ∧ ((isCMCondition_3 p).ncard : ℝ) ≤ Bd n δ B e A D ∧
          ∀ x ∈ isCMCondition_3 p, MatrixDerivationCondition K₀ (Bd n δ B e A D) (EncArrTopEncData n δ B e A D) x

def IntermediateFieldIntermediateField_2 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B →
    ∀ (n δ e D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) ℂ)
      (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ e → AlgebraicIndependent ℚ t →
      FiniteDimensional (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) K₀ → Module.finrank (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) K₀ ≤ D →
      p.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) = 1 → IntermediateFieldFiniteDimensional δ p →
      MvPolynomialIsHomogeneousCondition_9 (K₀ : Set ℂ) p → ∀ i k : Fin n, i ≠ k →
      (∃ x ∈ mvPolynomialAeval_3 p, ∃ y ∈ mvPolynomialAeval_3 p, x i ≠ y i) → (∃ x ∈ mvPolynomialAeval_3 p, ∃ y ∈ mvPolynomialAeval_3 p, x k ≠ y k) →
      (∀ N : ℕ, ∃ x ∈ mvPolynomialAeval_3 p, ¬ DiscriminantCondition N (x i) (x k)) →
        {x | x ∈ mvPolynomialAeval_3 p ∧ IsCMImpl (x i) ∧ IsCMImpl (x k)}.Finite ∧
          (({x | x ∈ mvPolynomialAeval_3 p ∧ IsCMImpl (x i) ∧ IsCMImpl (x k)}.ncard : ℕ) : ℝ) ≤ Bd n δ B e A D ∧
            ∀ x ∈ mvPolynomialAeval_3 p, IsCMImpl (x i) → IsCMImpl (x k) →
              MatrixDerivationCondition K₀ (Bd n δ B e A D) (EncArrTopEncData n δ B e A D) x

theorem depEqZero (x : ℕ) : iteratedTower 0 x = x := rfl
theorem addEqPow (k x : ℕ) : iteratedTower (k + 1) x = 2 ^ iteratedTower k x := rfl
theorem isCMIdealEq : iteratedTower 2 3 = 256 := by decide
theorem DiscriminantCondition_3.isCM_2 {X : ℝ} {x : ℂ} (h : DiscriminantCondition_3 X x) : IsCMImpl x := by
  obtain ⟨τ, a, b, c, h1, h2, h3, -⟩ := h
  exact ⟨τ, a, b, c, h1, h2, h3⟩
theorem univInProof_37 {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : MvPolynomialIsHomogeneousCondition_9 Set.univ p := by
  unfold MvPolynomialIsHomogeneousCondition_9
  have : {F | F ∈ p ∧ ∀ m, F.coeff m ∈ (Set.univ : Set ℂ)} = (p : Set _) := by
    ext F; simp
  rw [this, Ideal.span_eq]

end

end ModularRelationBounds
