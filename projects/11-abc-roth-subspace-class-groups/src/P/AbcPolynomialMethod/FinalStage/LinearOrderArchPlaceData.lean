import P.AbcPolynomialMethod.FinalStage.ArithmeticRelativeFormCondition
import P.AbcPolynomialMethod.FinalStage.NumberFieldIsGaloisCondition

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.SymbolBound
open Polynomial NumberField IsDedekindDomain NumberFieldAbc.FinalStage

def matrixInProof_164 {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ} (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) : Matrix (Fin s) (Fin s) L :=
  Matrix.of fun a a' => ψ a' (FinalStage.valuationIdentity_5 x₀ (u a))

def valuationValuationIdentity {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ)
    (x₀ : F) : ℝ := by
  classical exact if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
              1 then 1 - 1 / (SharpInequalityReduction.sInfMatrixGt P (q : F) : ℝ) else 1

def NumberFieldValuationIdentity_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (x₀ : F) (c : ℚ)
  (u u' : Fin d → ℚ), FinalStage.valuationIdentity_5 x₀ (c • u + u') = (c : F) * FinalStage.valuationIdentity_5 x₀ u + FinalStage.valuationIdentity_5 x₀ u'

def NumberFieldCharZeroCondition_10 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ)
    (x₀ : F)
  (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ),
  (matrixInProof_164 x₀ ψ (C * v)).det = (C.det : L) * (matrixInProof_164 x₀ ψ v).det

def NumberFieldHeightOneSpectrum_25 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (q s : ℕ)
  (N : Matrix (Fin s) (Fin s) L) (β : Fin s → ℝ) (ℓ : Fin s → Fin s → ℝ), SharpInequalityReduction.AlgebraMapDefsCondition w q →
      (∀ a a', 0 ≤ ℓ a a') →
  (∀ a a', N a a' ≠ 0 → β a' - ℓ a a' ≤ SharpInequalityReduction.clsInProof_2 w q (N a a')) → N.det ≠ 0 →
    ∑ a', β a' - ∑ a, ∑ a', ℓ a a' ≤ SharpInequalityReduction.clsInProof_2 w q N.det

def MatrixDetCondition_10 : Prop := ∀ (s : ℕ) (N : Matrix (Fin s) (Fin s) ℂ) (K : ℝ) (m : Fin s → ℝ), 0 ≤ K →
  (∀ a a', ‖N a a'‖ ≤ K * m a') → ‖N.det‖ ≤ s.factorial * K ^ s * ∏ a', m a'

def NumberFieldHeightOneSpectrum_86 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (ψ : F →ₐ[ℚ] L)
  (w : HeightOneSpectrum (𝓞 L)) (q d : ℕ) (x₀ : F) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ),
  Module.finrank ℚ F = d → SharpInequalityReduction.AlgebraMapDefsCondition w q → x₀ ≠ 0 → x₀ ≠ 1 → PowerSeriesCoeffCondition (SharpInequalityReduction.lmulCharpoly d
      x₀) u γ →
      FinalStage.valuationIdentity_5 x₀ u ≠ 0 →
  let 𝒮 := rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, padicNorm q (valuationIdentity_9 (SharpInequalityReduction.lmulCharpoly d x₀) u f) ≤ 1) →
    SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 w q) (ψ x₀) - d * (padicValNat q d.factorial +
        Real.logb q (4 * d * 4 ^ d)) ≤
      SharpInequalityReduction.clsInProof_2 w q (ψ (FinalStage.valuationIdentity_5 x₀ u)) ∧
    (d < q → SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 w q) (ψ x₀) ≤ SharpInequalityReduction.clsInProof_2
        w q (ψ (FinalStage.valuationIdentity_5 x₀ u))) ∧
    (d < q → ∀ ρ : ℚ, padicNorm q ρ ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.eval (SharpInequalityReduction.lmulCharpoly d x₀) f ≠
        0 →
      padicNorm q (valuationIdentity_9 (SharpInequalityReduction.lmulCharpoly d x₀) u f - ρ * padicValRat q
      (MvPolynomial.eval (SharpInequalityReduction.lmulCharpoly d x₀) f)) < 1) → w.valuation L (ψ x₀) = 1 → ∀ P :
        HeightOneSpectrum (𝓞 F), (∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) →
            1 / (SharpInequalityReduction.sInfMatrixGt P (q : F) : ℝ) ≤ SharpInequalityReduction.clsInProof_2 w q (ψ (FinalStage.valuationIdentity_5
                x₀ u)))

def FinrankLinearIndependentCondition {F ι : Type} [Field F] [NumberField F] (d s e : ℕ) (x₀ : F)
    (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ)
    (V : Matrix (Fin s) ι ℚ) : Prop :=
  Module.finrank ℚ F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent ℚ v.row ∧
  (∀ c : Fin s → ℚ, ∃ γ, PowerSeriesCoeffCondition (SharpInequalityReduction.lmulCharpoly d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
    MvPolynomial.eval (SharpInequalityReduction.lmulCharpoly d x₀) f ≠ 0 → ∃ l, x l =
      (d.factorial : ℚ) ^ e * MvPolynomial.eval (SharpInequalityReduction.lmulCharpoly d x₀) f ∧ ∀ b, V b l / x l =
          valuationIdentity_9 (SharpInequalityReduction.lmulCharpoly d x₀) (v b) f

def NumberFieldMatrixCondition_2 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (P : Fin s → HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (q : ℕ)
  (C : Matrix (Fin s) (Fin s) ℚ),
  FinrankLinearIndependentCondition d s e x₀ v x V → SharpInequalityReduction.AlgebraMapDefsCondition w q → d < q →
      (∀ a' y, (P a').valuation F y < 1 ↔ w.valuation L (ψ a' y) < 1) →
  (matrixInProof_164 x₀ ψ v).det ≠ 0 → C.det ≠ 0 → (∀ a, IdealAbsNormCondition q x ((C * V) a)) →
    ∑ a', (SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 w q) (ψ a' x₀) - valuationValuationIdentity (P a') q x₀) ≤
        SharpInequalityReduction.clsInProof_2 w q (matrixInProof_164 x₀ ψ (C * v)).det

def NumberFieldMatrixCondition_54 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) (C : Matrix (Fin s) (Fin s) ℚ),
  FinrankLinearIndependentCondition d s e x₀ v x V → SharpInequalityReduction.AlgebraMapDefsCondition w q → (matrixInProof_164 x₀ ψ v).det ≠ 0 → C.det ≠ 0 →
    (∀ a, IdealAbsNormCondition q x ((C * V) a)) → ∑ a', SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 w q) (ψ
        a' x₀) - s *
      (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) ≤
          SharpInequalityReduction.clsInProof_2 w q (matrixInProof_164 x₀ ψ (C * v)).det

def NumberFieldMatrixCondition_45 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (τ : L →+* ℂ)
  (C : Matrix (Fin s) (Fin s) ℚ), FinrankLinearIndependentCondition d s e x₀ v x V → (matrixInProof_164 x₀ ψ v).det ≠ 0 →
      C.det ≠ 0 →
  (∀ a l, |(C * V) a l / x l| ≤ 1) →
    ∑ a', SharpInequalityReduction.maxInProof_10 (fun y => -Real.log ‖τ y‖) (ψ a' x₀) -
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      -Real.log ‖τ (matrixInProof_164 x₀ ψ (C * v)).det‖

def NumberFieldIsGaloisCondition_44 : Prop := ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F]
    [NumberField F]
  (σ : F →ₐ[ℚ] L) (w : Nat.Primes → HeightOneSpectrum (𝓞 L)) (τ : L →+* ℂ) (x : F)
  (S : Finset Nat.Primes),
  (∀ q : Nat.Primes, SharpInequalityReduction.AlgebraMapDefsCondition (w q) q) → x ≠ 0 → x ≠ 1 →
  (∀ q ∉ S, ∀ g : L ≃ₐ[ℚ] L, (w q).valuation L (g (σ x)) = 1 ∧
    (w q).valuation L (1 - g (σ x)) = 1) → AbcStatement.ht x - Real.log 2 ≤
      ((∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 (w q) q) (g (σ
          x)) * Real.log (q : ℕ)) +
        ∑ᶠ g : L ≃ₐ[ℚ] L, SharpInequalityReduction.maxInProof_10
            (fun y => -Real.log ‖τ y‖) (g (σ x))) / Nat.card (L ≃ₐ[ℚ] L)

def NumberFieldFinrankCondition_150 : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L), Nonempty (Fin d ≃ (F →ₐ[ℚ] L))

def ArithmeticVariantsCondition_7 : Prop := NumberFieldFinrankCondition_150 → NumberFieldMatrixCondition_8 → NumberFieldCharZeroCondition_10 → NumberFieldMatrixCondition_2 → NumberFieldMatrixCondition_54 →
  NumberFieldMatrixCondition_45 → NumberFieldIsGaloisCondition_44 → SharpInequalityReduction.NumberFieldIsGaloisCondition_13 → SharpInequalityReduction.NumberFieldIsGaloisCondition_8 → SharpInequalityReduction.NumberFieldIsGaloisCondition_15 →
      NumberFieldMatrixCondition_9

def ArithmeticVariantsCondition_29 : Prop := MatrixPrimeCondition_2 → NumberFieldValuationIdentity_2 → NumberFieldCharZeroCondition_10 → NumberFieldHeightOneSpectrum_86 → NumberFieldHeightOneSpectrum_25 → NumberFieldMatrixCondition_2
def ArithmeticVariantsCondition_24 : Prop := NumberFieldValuationIdentity_2 → NumberFieldCharZeroCondition_10 → NumberFieldHeightOneSpectrum_86 → NumberFieldHeightOneSpectrum_25 → NumberFieldMatrixCondition_54
def ArithmeticVariantsCondition_25 : Prop := NumberFieldCharZeroCondition_10 → NumberFieldAbsoluteValueCondition → MatrixDetCondition_10 → NumberFieldMatrixCondition_45
def ArithmeticVariantsCondition_30 : Prop := NumberFieldAbsoluteValueCondition → NumberFieldHeightOneSpectrum_86
def ArithmeticVariantsCondition_22 : Prop := SharpInequalityReduction.NumberFieldIsGaloisCondition_13 → SharpInequalityReduction.NumberFieldIsGaloisCondition_8 → SharpInequalityReduction.NumberFieldIsGaloisCondition_16 → NumberFieldIsGaloisCondition_44
def ArithmeticVariantsCondition_28 : Prop := NumberFieldValuationIdentity_2 → NumberFieldCharZeroCondition_10

structure LinearOrderArchPlaceData : Prop where
  linear : NumberFieldValuationIdentity_2
  mul : ArithmeticVariantsCondition_28
  order : NumberFieldHeightOneSpectrum_25
  arch : MatrixDetCondition_10
  place : ArithmeticVariantsCondition_30
  powDvdIdeal : ArithmeticVariantsCondition_29
  multiplicityLeMul : ArithmeticVariantsCondition_24
  infinity : ArithmeticVariantsCondition_25
  avg : ArithmeticVariantsCondition_22
  frame : NumberFieldFinrankCondition_150
  mvPolynomialInProof_4 : ArithmeticVariantsCondition_7

theorem linearPlace (s : LinearOrderArchPlaceData) (hP : SharpInequalityReduction.NumberFieldIsGaloisCondition_13) (hC : SharpInequalityReduction.NumberFieldIsGaloisCondition_8) (hH :
    SharpInequalityReduction.NumberFieldIsGaloisCondition_16)
    (hR : SharpInequalityReduction.NumberFieldIsGaloisCondition_15) :
    ArithmeticRelativeFormCondition_11 := fun hB hM hL =>
  have mul := s.mul s.linear
  have place := s.place hB
  s.mvPolynomialInProof_4 s.frame hM mul (s.powDvdIdeal hL s.linear mul place s.order) (s.multiplicityLeMul s.linear mul place s.order)
      (s.infinity mul hB s.arch)
    (s.avg hP hC hH) hP hC hR

end ExplicitBounds.NumberFieldAbc.SymbolBound
