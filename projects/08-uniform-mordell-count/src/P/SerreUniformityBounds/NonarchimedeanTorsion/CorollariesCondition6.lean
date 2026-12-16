module
public import P.SerreUniformityBounds.JInvariantValuations.RelativeInequalityAtCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module
open scoped Classical

def NumberFieldWeierstrassCurveCondition_130 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    FiniteDimensional F K →
    (∃ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 ∧ 1 < v.valuation F (jInv W)) →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : AlgebraMapCarrier W, p • T = 0 →
      pointsAlgebraicClosure W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def CorollariesCondition_170 : Prop :=
  AbsoluteValueWeierstrassCurve → WeierstrassCurveVariableChange → FInProof_2 → NumberFieldWeierstrassCurveCondition_3 → CorollariesCondition_12 → NumberFieldIdealSheafDataCondition →
    ModularGroupMaxCondition → NumberFieldWeierstrassCurveCondition_130

def NumberFieldWeierstrassCurveCondition_87 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    FiniteDimensional F K →
    (∀ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 → v.valuation F (jInv W) ≤ 1) →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : AlgebraMapCarrier W, p • T = 0 →
      pointsAlgebraicClosure W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def CorollariesCondition_488 : Prop := NumberFieldWeierstrassCurveCondition_130 → NumberFieldWeierstrassCurveCondition_87 → NumberFieldWeierstrassCurveCondition_51

end Corollaries
