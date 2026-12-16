module
public import P.SerreUniformityBounds.WeilRepresentationForms.CorollariesCondition

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries AbcStatement IsDedekindDomain NumberField Real Matrix
open scoped MatrixGroups Classical

def NumberFieldWeierstrassCurveCondition_110 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    3 ≤ p → ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧ IsGalois F L ∧
      ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        σ ∈ L.fixingSubgroup ↔ ∀ T : Corollaries.AlgebraMapCarrier W, p • T = 0 → pointsAlgebraicClosure W σ T = T

def ArithmeticVariantsCondition_58 : Prop := FInProof_2 → NumberFieldWeierstrassCurveCondition_110

def PrimeMatrixCondition_19 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J g : Matrix (Fin 2) (Fin 2) (ZMod p), TraceZModCondition J →
    (g * J = J * g ∨ g * J = -(J * g)) → g ^ p = 1 → g = 1

def PrimeMatrixCondition_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 3 = 1 → ∀ J g : Matrix (Fin 2) (Fin 2) (ZMod p), TraceZModCondition J →
    g.det = 1 → (g * J = J * g ∨ g * J = -(J * g)) → g ^ 3 = 1 → g = 1

def NumberFieldWeierstrassCurveCondition_82 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    20 ≤ p → CorollariesCondition_9 W p → ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) = 1 →
      vAdd w (jInv W) < 0 → (p : ℤ) ∣ vAdd w (jInv W)

def ArithmeticVariantsCondition_75 : Prop :=
  NumberFieldWeierstrassCurveCondition_6 → FInProof_2 → NumberFieldWeierstrassCurveCondition_110 → PrimeMatrixCondition_19 → NumberFieldWeierstrassCurveCondition_82

def NumberFieldPrimeCondition_21 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F) (p : ℕ), p.Prime →
    (∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) = 1 → vAdd w x < 0 → (p : ℤ) ∣ vAdd w x) →
      heightOneSpectrumValuation_3 x ≤ 1 / p * ht x + log p

def NumberFieldWeierstrassCurveCondition_123 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    (∀ (T : Corollaries.AlgebraMapCarrier W) (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L), p • T = 0 →
      pointsAlgebraicClosure W σ T = T) → ∀ w : HeightOneSpectrum (𝓞 L), w.valuation L (6 * p : L) = 1 →
        0 ≤ vAdd w (jInv W) → (12 : ℤ) ∣ vAdd w W.Δ

def NumberFieldWeierstrassCurveCondition_64 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    20 ≤ p → CorollariesCondition_9 W p → p % 3 = 1 → ∀ w : HeightOneSpectrum (𝓞 F),
      w.valuation F (6 * p : F) = 1 → 0 ≤ vAdd w (jInv W) → 3 ∣ vAdd w W.Δ

def ArithmeticVariantsCondition_98 : Prop :=
  NumberFieldWeierstrassCurveCondition_123 → NumberFieldWeierstrassCurveCondition_110 → PrimeMatrixCondition_14 → NumberFieldWeierstrassCurveCondition_3 → CorollariesCondition_12 →
    NumberFieldIdealSheafDataCondition → ModularGroupMaxCondition → NumberFieldWeierstrassCurveCondition_64

end Arithmetic.Variants.ModularFormHeights
