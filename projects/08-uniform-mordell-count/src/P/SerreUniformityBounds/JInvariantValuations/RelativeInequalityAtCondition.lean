module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.NumberFieldWeierstrassCurveCondition

@[expose] public section

namespace Corollaries

open AbcStatement NumberField Real Module
open scoped Classical

def NumberFieldWeierstrassCurveCondition_51 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p → FiniteDimensional F K →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : AlgebraMapCarrier W, p • T = 0 →
      pointsAlgebraicClosure W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def CorollariesCondition_702 : Prop :=
  AbsoluteValueWeierstrassCurve → WeierstrassCurveVariableChange → FInProof_2 → NumberFieldWeierstrassCurveCondition_3 → CorollariesCondition_12 → NumberFieldIdealSheafDataCondition →
    ModularGroupMaxCondition → NumberFieldWeierstrassCurveCondition_51

def NumberFieldWeierstrassCurveCondition_26 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    corollariesInProof_4 ≤ p → 720 * finrank ℚ F < p → ¬ ZModMatrixCondition W p →
      ht (jInv W) ≤ log p ^ 21 ∨ logarithmicRadical (jInv W / 1728) ≤ 47 / 48 * ht (jInv W) + log p ^ 4

def NumberFieldWeierstrassCurveCondition_132 : Prop :=
  FInProof_2 → PrimeSubgroupCondition → PrimeSubgroupCondition_3 → IsAdmissibleIsIntegrallyClosed → NumberFieldIsGaloisCondition_12 → NumberFieldWeierstrassCurveCondition →
    NumberFieldWeierstrassCurveCondition_27 → NumberFieldWeierstrassCurveCondition_51 → NumberFieldWeierstrassCurveCondition_7 →
    (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
      3 ≤ p → ¬ ZModMatrixCondition W p → heightOneSpectrumValuation_3 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + 80) →
      NumberFieldWeierstrassCurveCondition_26

def RelativeInequalityAtCondition_4 : Prop :=
  NumberFieldWeierstrassCurveCondition_26 → NumberFieldWeierstrassCurveCondition_13 → ∀ (c γ : ℕ) (A : ℕ → ℕ), 360 ≤ c → 1 ≤ γ →
    NumberFieldWeierstrassCurveCondition_16 c γ → (∀ d, RelativeInequalityAt d (1 / 100) (A d)) →
      NumberFieldWeierstrassCurveCondition_4 (fun d D => explicitInequalities_3 c γ d (A d) D) ∧
        WeierstrassCurvePrimeCondition_3 (explicitInequalities_3 c γ 1 (A 1) 1)

end Corollaries
