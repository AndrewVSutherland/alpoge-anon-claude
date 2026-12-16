import P.AbcPolynomialMethod.FinalStage.ArithmeticOneCondition

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.FinalStage
open Polynomial NumberField

def valuationIdentity_5 {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F) (u : Fin d → ℚ) : F :=
  let μ := rootMultiplicity x₀ ((arithmeticOne_3 (SharpInequalityReduction.lmulCharpoly d x₀)).map (algebraMap ℚ F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀
      (derivative (hasseDeriv μ (arithmeticOne_3 (SharpInequalityReduction.lmulCharpoly d x₀))))

def PowerSeriesCoeffCondition {d : ℕ} (t u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ rangeCoeffSymbols γ, PowerSeries.coeff 0 f = 0 → f = 0

def valuationIdentity_9 {d : ℕ} (t u : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) : ℚ :=
  (∑ l, MvPolynomial.eval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.eval t f

def NumberFieldCharZeroCondition_3 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L] (d : ℕ) (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d →
  PowerSeriesCoeffCondition (SharpInequalityReduction.lmulCharpoly d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    arithmeticOne_3 (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (valuationIdentity_5 x₀ u)

def NumberFieldAbsoluteValueCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ) (d : ℕ)
    (x₀ : F) (u : Fin d → ℚ)
  (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
      PowerSeriesCoeffCondition (SharpInequalityReduction.lmulCharpoly d x₀) u γ →
  (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (valuationIdentity_9 (SharpInequalityReduction.lmulCharpoly d x₀) u f : F) ≤ 1) →
    w (valuationIdentity_5 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → (∀ z : ℚ, w z = padicNorm q z) → w (valuationIdentity_5 x₀ u) ≤
      min (w x₀) (w (1 - x₀)) ∧ ∀ ρ : ℚ, padicNorm q ρ ≤ 1 →
        (∀ f ∈ 𝒮, MvPolynomial.eval (SharpInequalityReduction.lmulCharpoly d x₀) f ≠ 0 → padicNorm q (valuationIdentity_9
            (SharpInequalityReduction.lmulCharpoly d x₀) u f - ρ * padicValRat q (MvPolynomial.eval
                (SharpInequalityReduction.lmulCharpoly d x₀) f)) < 1) →
        w x₀ = 1 → w (valuationIdentity_5 x₀ u) < 1

def NumberFieldMatrixCondition_8 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ)
    (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d →
      LinearIndependent ℚ v.row →
  (∀ b, ∃ γ, PowerSeriesCoeffCondition (SharpInequalityReduction.lmulCharpoly d x₀) (v b) γ) →
    ∃ A : Fin s → Fin d, (Matrix.of fun b a => σ (A a) (valuationIdentity_5 x₀ (v b))).det ≠ 0

def MatrixPrimeCondition_2 : Prop := ∀ (ι : Type) (s q : ℕ) (x : ι → ℚ) (V : Matrix (Fin (s + 1)) ι ℚ)
  (C : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ), q.Prime → (∀ a, IdealAbsNormCondition q x ((C * V) a)) →
    ∃ (C' : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ) (a₀ : Fin (s + 1)), C'.det = C.det ∧
      IdealAbsNormCondition q x ((C' * V) a₀) ∧ ∀ a ≠ a₀, ∀ l, 0 ≤ padicValRat q ((C' * V) a l / x l)

def NumberFieldMatrixCondition_9 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] (d s e : ℕ) (x₀ : F)
    (v : Matrix (Fin s) (Fin d) ℚ)
  (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
      LinearIndependent ℚ v.row →
  (∀ c : Fin s → ℚ, ∃ γ, PowerSeriesCoeffCondition (SharpInequalityReduction.lmulCharpoly d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
    MvPolynomial.eval (SharpInequalityReduction.lmulCharpoly d x₀) f ≠ 0 → ∃ l, x l =
      (d.factorial : ℚ) ^ e * MvPolynomial.eval (SharpInequalityReduction.lmulCharpoly d x₀) f ∧ ∀ b, V b l / x l =
      valuationIdentity_9 (SharpInequalityReduction.lmulCharpoly d x₀) (v b) f) →
  FinitePlaceInfinitePlaceCondition x V (s * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| /
      d) - factorialInProof_3 d)

def ArithmeticRelativeFormCondition_4 : Prop := MvPolynomialFactorialCondition → CharZeroIsAlgClosedCondition_24 → NumberFieldCharZeroCondition_3
def ArithmeticRelativeFormCondition_10 : Prop := MvPolynomialFactorialCondition → NumberFieldCharZeroCondition_3 → CharZeroIsAlgClosedCondition_19 → CharZeroIsAlgClosedCondition_18 →
    NumberFieldAbsoluteValueCondition
def ArithmeticRelativeFormCondition_9 : Prop := NumberFieldCharZeroCondition_3 → NumberFieldMatrixCondition_8
def ArithmeticRelativeFormCondition_11 : Prop := NumberFieldAbsoluteValueCondition → NumberFieldMatrixCondition_8 → MatrixPrimeCondition_2 → NumberFieldMatrixCondition_9
def ArithmeticRelativeFormCondition_8 : Prop := MvPolynomialFactorialCondition → NumberFieldMatrixCondition_9 → MvPolynomialEffectiveFormCondition

theorem rootsInProof_3 (h₀ : PolynomialPowerSeriesCondition) (h₁ : MvPolynomialFactorialCondition) (h₂ : CharZeroIsAlgClosedCondition_12) (h₃ : IsDomainAevalCondition)
    (h₄ : ArithmeticOneCondition)
    (h₅ : ArithmeticOneCondition_2) (h₆ : ArithmeticRelativeFormCondition_4) (h₇ : ArithmeticRelativeFormCondition_10) (h₈ : ArithmeticRelativeFormCondition_9)
    (h₉ : MatrixPrimeCondition_2)
    (h₁₀ : ArithmeticRelativeFormCondition_11) (h₁₁ : ArithmeticRelativeFormCondition_8) : MvPolynomialEffectiveFormCondition :=
  have split := h₄ h₀ h₃
  have roots := h₅ h₃ split h₂
  have iooNeHasDerivAt := h₆ h₁ split
  h₁₁ h₁ (h₁₀ (h₇ h₁ iooNeHasDerivAt roots.1 roots.2) (h₈ iooNeHasDerivAt) h₉)

end ExplicitBounds.NumberFieldAbc.FinalStage
