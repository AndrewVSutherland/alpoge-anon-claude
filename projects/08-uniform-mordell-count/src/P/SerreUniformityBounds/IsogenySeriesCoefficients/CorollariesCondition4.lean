module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.ArithmeticConditionCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def ZModAlgebraicClosureCondition {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (P : Subgroup SL(2, ZMod p) → Prop) : Prop :=
  ∀ e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W, InjectiveRangeCondition W p e → ∃ H, P H ∧
    ∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : SL(2, ZMod p)),
      (∀ a, pointsAlgebraicClosure W σ (e a) = e (a ᵥ* g.1)) → g ∈ H

def NumberFieldWeierstrassCurveCondition_124 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (P : Subgroup SL(2, ZMod p) → Prop), W.Δ ≠ 0 → 2 ^ 2 ^ 20 ≤ p → CorollariesCondition_3 p n s k →
    ZMODIsCoprimeCondition n κ → SubringZModCondition ρ → ZModAlgebraicClosureCondition W p P →
    (∀ H (M : GL (Fin 2) (ZMod p)), P H → ∃ H', P H' ∧
      ∀ g : SL(2, ZMod p), g ∈ H' ↔ ∃ h ∈ H, g.1 = M.1 * h.1 * M⁻¹.1) →
    (∀ H, P H → ∀ (φ : F →+* ℂ) (τ : ℍ) (w : HeightOneSpectrum (𝓞 F)),
      φ (jInv W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 →
        1 < w.valuation F (jInv W) → w.valuation F (p : F) = 1 →
          zMod_80 ρ H (expInProof_4 κ τ) ≠ 0) →
    (∀ H, P H → ∀ (φ : F →+* ℂ) (τ : ℍ),
      φ (jInv W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → τ ∈ ModularGroup.fd →
        log p ^ 20 ≤ τ.im → zMod_80 ρ H (expInProof_4 κ τ) ≠ 0) →
    (∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) < 1 →
      -(p ^ 2 - 1) * vAdd w (jInv W) ≤ 12 * vAdd w (p : F)) →
      ht (jInv W) ≤ log p ^ 21 ∨ NumberFieldIsCyclotomicExtension W p k

def ArithmeticConditionCondition_117 : Prop :=
  PrimeZModCondition_6 → ArithmeticCondition_13 → ModularFormGammaCondition → ModularGroupMaxCondition → NumberFieldWeierstrassCurveCondition_3 → NumberFieldWeierstrassCurveCondition_124

def CorollariesCondition_675 : Prop :=
  CorollariesCondition_12 → NumberFieldIdealSheafDataCondition → PrimeZModCondition_6 → NumberFieldWeierstrassCurveCondition_124 → PrimeZModCondition_31 → NumberFieldWeierstrassCurveCondition_58 → PrimeZModCondition_24 →
    NumberFieldWeierstrassCurveCondition_42

end Corollaries
