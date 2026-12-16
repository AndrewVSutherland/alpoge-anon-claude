import P.AbcPolynomialMethod.ExplicitFieldCounting.ExplicitBoundsExpCondition
import P.AbcPolynomialMethod.FinalStage.AbcStatementTowerCondition

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory MvPolynomial Height _root_.AbcStatement Arithmetic.V.EffectiveForm
open Fintype (card)

def AevalFilterCondition {ι Φ : Type} [Fintype ι] {s : ℕ} (ξ : Φ → MvPolynomial ι ℤ) (y : ι → ℚ)
    (v : Fin s → ι → ℚ) (V : ℝ) :
    Prop := InfinitePlaceFinitePlaceCondition_2 (fun i : {i // aeval y (ξ i) ≠ 0} => aeval y (ξ i))
  (fun i a => filterInProof_3 y (v a) (ξ i) / aeval y (ξ i)) V

def LogCondition_16 (m E : ℕ) (J : ℝ) {k : ℕ} (t : Fin k → ℚ) : Prop :=
  ∃ X : ℕ, 2 ≤ X ∧ m * Real.log X ≤ J ∧ SharpInequalityReduction.MvPolynomialAevalCondition_2 X E t

def AevalFilterCondition_2 {ι Φ κ : Type} [Fintype ι] (ξ : Φ → MvPolynomial ι ℤ) (y : ι → ℚ) (M ρ : ℕ)
    (inlStrictBound_2 : (ι → ℚ) → κ) :
    Prop := ∃ v v', v ≠ v' ∧ inlStrictBound_2 v = inlStrictBound_2 v' ∧ ∀ i, PrimePadicNormCondition M y (v - v') (ξ i) ∧
        (aeval y (ξ i) ≠ 0 →
  |filterInProof_3 y v (ξ i)| ≤ ρ * |aeval y (ξ i)| ∧ |filterInProof_3 y v' (ξ i)| ≤ ρ * |aeval y (ξ i)|)

def MvPolynomialVarsCondition_4 : Prop := ∀ (X b k : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ)
  (y : ι → ℚ) (t : Fin k ↪ ι) (H : MvPolynomial ι ℤ), 2 ≤ X → AevalPderivCondition T ρ y → H ≠ 0 → H.vars ⊆ T →
      SharpInequalityReduction.MatrixDerivationCondition X b H →
  aeval y H = 0 → SharpInequalityReduction.MvPolynomialAevalCondition_2 X b (y ∘ t) ∨ ∃ j ∈ T, j ∉ Set.range t ∧
    ∃ R, SharpInequalityReduction.MatrixDerivationCondition X ((b + 1) ^ 2) R ∧ AevalPderivCondition (T.erase j) (Function.update ρ j R) y

def MvPolynomialUnivCondition_4 : Prop := ∀ (X b c s : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (e : Fin s ↪ ι)
  (ρ : ι → MvPolynomial ι ℤ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ), 2 ≤ X →
      (∀ i, SharpInequalityReduction.MatrixDerivationCondition X b (ρ i)) →
  AevalPderivCondition (Finset.univ.map e) ρ y → (∀ i, Bounded c (ξ i)) → (∀ a, y (e a) ≠ 0) →
    ∃ (v : Fin s → ι → ℚ) (r : ℕ) (ρ' : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)
        (x : Fin s ⊕ Fin r → ℚ)
      (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) (f : {i // aeval y (ξ i) ≠ 0} → Fin s ⊕ Fin r),
          LinearIndependent ℚ v ∧
      0 < r ∧ s + r ≤ card ι + card Φ + 1 ∧
          (∀ i, SharpInequalityReduction.MatrixDerivationCondition X (2 * (b + c) + 2) (ρ' i) ∧ aeval x (ρ' i) = 0) ∧
      aeval x (NumberFieldAbc.GrowthSteps.matrixDependent ρ') ≠ 0 ∧ (∀ l, x l ≠ 0) ∧
          NumberFieldAbc.FinalStage.EqnCondition ρ' x V ∧
          (∀ a, x (.inl a) = y (e a)) ∧
      (∀ i, x (f i) = aeval y (ξ i) ∧ ∀ a, V a (f i) = filterInProof_3 y (v a) (ξ i)) ∧
      ∀ l, ∃ P : MvPolynomial ι ℤ, Bounded (c + 2) P ∧ x l = aeval y P

def NumberFieldInfinitePlaceCondition_34 : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (f : Φ → ℚ) (V : Matrix (Fin s) Φ ℚ)
  (W : ℝ), (∀ i, f i ≠ 0) → (¬ InfinitePlaceFinitePlaceCondition_2 f (fun i a => V a i / f i) W) →
      NumberFieldAbc.FinalStage.FinitePlaceInfinitePlaceCondition f V (W - s ^ 2)

def MvPolynomialBoundedDegreeCondition_17 : Prop := ∀ (c : ℕ) (ι : Type) [Fintype ι] (y : ι → ℚ) (P : MvPolynomial ι ℤ)
  (h : ℝ), Bounded c P → (∀ l, logHeight₁ (y l) ≤ h) → logHeight₁ (aeval y P) ≤ c * (card ι * h + 1)

def dimLog (A L : ℕ) : ℕ := NumberFieldAbc.FinalStage.arithmeticOne_2 (2 ^ (4 * A + 4)) 1 (L + 2)

def MvPolynomialCardCondition_57 : Prop := ∀ (A L m X s : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (e : Fin s ↪ ι)
  (ρ : ι → MvPolynomial ι ℤ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (J : ℝ), card ι + card Φ ≤ A →
      A ≤ L → 0 < s →
  2 ≤ X → (∀ i, SharpInequalityReduction.MatrixDerivationCondition X (2 ^ 2 ^ L) (ρ i)) → AevalPderivCondition (Finset.univ.map e) ρ y →
      (∀ i, Bounded (2 ^ A) (ξ i)) →
  (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) → ((m + 2) ^ 2 ^ 2 ^ dimLog A L : ℕ) * Real.log X ≤ J →
    (∃ v : Fin s → ι → ℚ, LinearIndependent ℚ v ∧ AevalFilterCondition ξ y v (2 * J)) ∨
        SharpInequalityReduction.MvPolynomialTotalDegreeCondition_4 (2 ^ 2 ^ dimLog A L) m J (y ∘ e)

def maxInProof_16 (A : ℕ) : ℕ := tower 3 (100 * (A + 1) ^ 2)

def DerivationSubalgebraCondition : Prop := ∀ (A m k : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (y : ι → ℚ)
    (ξ : Φ → MvPolynomial ι ℤ)
  (t : Fin k ↪ ι) (J : ℝ), card ι + card Φ ≤ A → 0 < k → (∀ i, Bounded (2 ^ A) (ξ i)) →
  (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) → ((m + 2) ^ maxInProof_16 A : ℕ) ≤ J →
    LogCondition_16 m (maxInProof_16 A) J (y ∘ t) ∨ ∃ (s : ℕ) (v : Fin s → ι → ℚ), k ≤ s ∧
        LinearIndependent ℚ v ∧ AevalFilterCondition ξ y v (2 * J)

def MvPolynomialCardCondition_47 : Prop := ∀ (A m k M ρ C : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (y : ι → ℚ)
  (ξ : Φ → MvPolynomial ι ℤ) (t : Fin k ↪ ι) (J : ℝ) (inlStrictBound_2 : (ι → ℚ) → Fin C), card ι + card Φ ≤
      A → 0 < k → 0 < M →
  (∀ i, Bounded (2 ^ A) (ξ i)) → (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) →
      ((m + 2) ^ maxInProof_16 (3 * A + 2) : ℕ) ≤ J →
  4 * ((A + 1) * ρ) ≤ Real.exp (J / 2) →
    C * (4 * ((A + 1) * ρ) + 1) * M * Real.exp (2 * J) < ρ ^ k →
        LogCondition_16 m (maxInProof_16 (3 * A + 2)) J (y ∘ t) ∨ AevalFilterCondition_2 ξ y M ((A + 1) * ρ) inlStrictBound_2

def ExpCardCondition_3 : Prop := ∀ (a k E : ℕ) (J : ℝ) (T : Finset ℚ), 0 < a →
  (4 * a * (E + 2) ^ (k + 1) : ℕ) ≤ J → Real.exp (J / a) ≤ T.card → ∃ t : Fin k → ℚ,
      (∀ j, t j ∈ T) ∧ ¬ LogCondition_16 (4 * a * (E + 2) ^ (k + 1)) E J t

def TowerConditionCondition : Prop := PadicNormAbsoluteValueTheory.ContinuousDifferentiableAtCondition.FinitePlacePrimesCondition → NumberFieldInfinitePlaceCondition_34
def ExpConditionCondition_7 : Prop := MvPolynomialUnivCondition_4 → NumberFieldInfinitePlaceCondition_34 → NumberFieldAbc.FinalStage.NumberFieldMatrixCondition_3 → MvPolynomialBoundedDegreeCondition_17
    → NumberFieldAbc.FinalStage.NumberFieldRelativeInequalityAt → MvPolynomialCardCondition_57
def ExpConditionCondition_10 : Prop := MvPolynomialVarsCondition_4 → MvPolynomialCardCondition_57 → DerivationSubalgebraCondition
def ExpConditionCondition_8 : Prop := MvPolynomialBoundedDegreeCondition → ExpCondition_21 → DerivationSubalgebraCondition → MvPolynomialCardCondition_47

end ExplicitBounds.CountingFieldsBounds.TowerConstants
