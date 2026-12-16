import P.AbcPolynomialMethod.FinalStage.MvPolynomialEffectiveFormCondition
import P.AbcPolynomialMethod.AbcStatements.Tower
import P.AbcPolynomialMethod.FinalStage.ArithmeticSubmoduleMatrix2
import P.AbcPolynomialMethod.FinalStage.ArithmeticSubmoduleMatrix

section

open scoped BigOperators
noncomputable section

def AbcStatement.SharpInequalityAtTowerCondition : Prop := ∀ d n : ℕ,
  SharpInequalityAt d (1 / (n + 1)) (tower 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

namespace ExplicitBounds.NumberFieldAbc.FinalStage
open MvPolynomial NumberField

def mvPolynomialIteratedPreimage {X b s r d : ℕ} {a : Fin d → ℚ} (S : SharpInequalityReduction.MvPolynomialSmallAevalIsLeftData X b s r a) (i : Fin r) : ℚ :=
  S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l

def EqnDerivativeCondition : Prop := ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : SharpInequalityReduction.MvPolynomialSmallAevalIsLeftData X b s r a), 2 ≤ X →
    r ≤ b →
  ∃ S' : SharpInequalityReduction.MvPolynomialSmallAevalIsLeftData X ((b + 2) ^ 3) s r a, S'.imLmEqReLm = S.imLmEqReLm ∧
    ∀ i, (S'.eqn i).derivative.eval₂ (aeval S'.imLmEqReLm).toRingHom (mvPolynomialIteratedPreimage S' i) ≠ 0

def PolynomialPowerSeriesCondition : Prop := ∀ (L : Type) [Field L] (G : Polynomial (PowerSeries L)) (y : L),
  (G.map PowerSeries.constantCoeff).eval y = 0 →
    (G.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 → ∃ η : PowerSeries L, G.eval η = 0 ∧
        PowerSeries.constantCoeff η = y

def PolynomialMvPolynomialCondition_13 : Prop := ∀ (X b s r : ℕ) (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
  (P : MvPolynomial (Fin s ⊕ Fin r) ℤ), 2 ≤ X → (∀ i, (G i).Monic ∧ SharpInequalityReduction.NatDegreeCoeffCondition X b (G i)) →
    SharpInequalityReduction.MatrixDerivationCondition X b P → ∃ R : Polynomial (MvPolynomial (Fin s) ℤ), R.Monic ∧
      SharpInequalityReduction.NatDegreeCoeffCondition X ((b + 2) ^ 16 ^ (r + 1)) R ∧ ∀ (A : Type) [CommRing A] (t : Fin s → A)
        (y : Fin r → A), (∀ i, (G i).eval₂ (aeval t).toRingHom (y i) = 0) →
            R.eval₂ (aeval t).toRingHom (aeval (Sum.elim t y) P) = 0

def NumberFieldMvPolynomialCondition_43 : Prop := ∀ (X b e d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (P : MvPolynomial (Fin d) ℤ), Module.finrank ℚ F = d → 2 ≤ X → P.totalDegree ≤ e →
    ExplicitBounds.supportCoeff P ≤ X ^ b → Height.logHeight₁ (aeval (SharpInequalityReduction.lmulCharpoly d x₀) P) ≤
        e * d ^ 2 * (AbcStatement.ht x₀ + 1) + b * Real.log X

def NumberFieldMatrixCondition_3 : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] (f : ι → ι') (x : ι' → ℚ)
  (V : Matrix σ ι' ℚ) (G G' : ℝ), G' ≤ G → FinitePlaceInfinitePlaceCondition (x ∘ f) (V.submatrix id f) G →
      FinitePlaceInfinitePlaceCondition x V G'

def inlInr_33 {X b s r d : ℕ} {a : Fin d → ℚ} (S : SharpInequalityReduction.MvPolynomialSmallAevalIsLeftData X b s r a) (w : Fin s → Fin r
    → ℚ)
    (c : Fin s) (l : Fin d) : ℚ :=
  S.right l (.inl c) + ∑ i, S.right l (.inr i) * (w c i / S.scale)

def LocLocalTensorTensorData {X b s r d : ℕ} {a : Fin d → ℚ} (S : SharpInequalityReduction.MvPolynomialSmallAevalIsLeftData X b s r a) (w : Fin s → Fin r → ℚ) :
    Prop :=
  ∀ i, (S.eqn i).derivative.eval₂ (aeval S.imLmEqReLm).toRingHom (mvPolynomialIteratedPreimage S i) ≠ 0 ∧ ∀ c,
    (S.eqn i).derivative.eval₂ (aeval S.imLmEqReLm).toRingHom (mvPolynomialIteratedPreimage S i) * w c i +
      (S.eqn i).sum (fun k P => aeval S.imLmEqReLm (pderiv c P) * mvPolynomialIteratedPreimage S i ^ k) = 0

def NumberFieldMatrixCondition_15 : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : SharpInequalityReduction.MvPolynomialSmallAevalIsLeftData X b s r a)
    (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → LocLocalTensorTensorData S w →
    (∀ i, SharpInequalityReduction.MatrixDerivationCondition 2 c (ξ i)) → SharpInequalityReduction.MvPolynomialAevalCondition_2 X ((4 * (c + 1) * (b + 1)) ^ 16 ^ (d +
        1)) S.imLmEqReLm ∨
        PowerSeriesCoeffCondition_3 ξ a (Matrix.of (inlInr_33 S w))

def NumberFieldMatrixCondition_6 : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : SharpInequalityReduction.MvPolynomialSmallAevalIsLeftData X b s r a)
    (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → LocLocalTensorTensorData S w →
      (∀ i, SharpInequalityReduction.MatrixDerivationCondition 2 c (ξ i)) →
  (∀ i, S.imLmEqReLm i ≠ 0) → ∃ (r' : ℕ) (ρ : Fin r' → MvPolynomial (Fin s ⊕ Fin r') ℤ)
      (x : Fin s ⊕ Fin r' → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r') ℚ) (f : {i // aeval a (ξ i) ≠ 0} → Fin s ⊕ Fin r'),
        0 < r' ∧ s + r' ≤ d + N + 1 ∧
    (∀ i, SharpInequalityReduction.MatrixDerivationCondition X (4 * (c + 1) * (b + 1)) (ρ i) ∧ aeval x (ρ i) = 0) ∧
        aeval x (NumberFieldAbc.GrowthSteps.matrixDependent ρ) ≠ 0 ∧ (∀ l, x l ≠ 0) ∧
    EqnCondition ρ x V ∧ (∀ i, x (.inl i) = S.imLmEqReLm i) ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l,
        aeval a (pderiv l (ξ i)) * inlInr_33 S w j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ ExplicitBounds.supportCoeff P ≤ X ^ (c + 3 * b + 1) ∧
        x l = aeval a P

def factorialInProof_18 (d n L : ℕ) : ℕ := arithmeticOne_2 (factorialInProof_3 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3))

def MatrixTranslateIsSymmPhaseCases : Prop := ∀ (d n L m X s r : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (S : SharpInequalityReduction.MvPolynomialSmallAevalIsLeftData X (2 ^ 2 ^ L) s r (SharpInequalityReduction.lmulCharpoly d x₀)), Module.finrank ℚ F = d → x₀ ≠
      0 → x₀ ≠ 1 → s + r =
      d → 0 < s → 2 ≤ X →
  d + n + 2 ≤ L → AbcStatement.ht x₀ / (n + 2) ≤
      AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d →
  ((m + 2) ^ 2 ^ 2 ^ factorialInProof_18 d n L : ℕ) * Real.log X ≤ AbcStatement.ht x₀ →
  SharpInequalityReduction.MvPolynomialTotalDegreeCondition_4 (2 ^ 2 ^ factorialInProof_18 d n L) m (AbcStatement.ht x₀) S.imLmEqReLm

def ArithmeticRelativeFormCondition_6 : Prop := PolynomialPowerSeriesCondition → PolynomialMvPolynomialCondition_13 → NumberFieldMatrixCondition_15
def LiftCondition : Prop := EqnDerivativeCondition → NumberFieldMatrixCondition_15 → NumberFieldMatrixCondition_6 → NumberFieldMvPolynomialCondition_43 → NumberFieldMatrixCondition_3 → MvPolynomialEffectiveFormCondition →
    NumberFieldRelativeInequalityAt → MatrixTranslateIsSymmPhaseCases

def sizeMvPolynomial (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => SharpInequalityReduction.arithmeticSubmoduleMatrix_4 (2 ^ 2 ^ L)
  | s + 1, L => (4 * sizeMvPolynomial d n s (factorialInProof_18 d n L + 6) + 2) ^ 2 ^ 2 ^ factorialInProof_18 d n L

def abcStatementSharpInequalityAll (d n : ℕ) : ℕ := sizeMvPolynomial d n d (d + n + 2)

def AbcRelativeFixedDegreeCondition : Prop := SharpInequalityReduction.ArithmeticSubmoduleMatrixCondition_2 SharpInequalityReduction.ArithmeticSubmoduleMatrixCondition_2.arithmeticSubmoduleMatrix_3 →
    SharpInequalityReduction.NumberFieldFinrankCondition_28 SharpInequalityReduction.arithmeticSubmoduleMatrix_4 →
  SharpInequalityReduction.ArithmeticSubmoduleMatrixCondition_4 → MatrixTranslateIsSymmPhaseCases → ∀ d n : ℕ, AbcStatement.SharpInequalityAt d (1 / (n + 1)) (abcStatementSharpInequalityAll d n)

def AbcStatementTowerCondition_4 : Prop := ∀ d n : ℕ,
  abcStatementSharpInequalityAll d n ≤ AbcStatement.tower 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end ExplicitBounds.NumberFieldAbc.FinalStage
