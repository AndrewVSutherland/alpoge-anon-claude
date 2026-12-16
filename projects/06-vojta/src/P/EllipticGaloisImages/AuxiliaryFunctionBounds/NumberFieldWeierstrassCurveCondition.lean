module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.NumberFieldWeierstrassCurveCondition

@[expose] public section

namespace Corollaries

open AbcStatement NumberField Real Module
open scoped MatrixGroups Classical

def ZModMatrixCondition_2 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, InjectiveRangeCondition W p e ∧ ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v,
    pointsAlgebraicClosure W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

def explicitInequalities_3 (c γ d A D : ℕ) : ℕ :=
  corollariesInProof_38 + 120 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
    c * (2 * (d + 100 * A * (2 + Nat.log 2 D))) ^ γ

def NumberFieldWeierstrassCurveCondition_4 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → PeriodPairLatticeCondition_2 W →
    p.Prime → B (finrank ℚ F) (discr F).natAbs < p → ¬ (p : ℤ) ∣ discr F → ZModMatrixCondition_2 W p

def WeierstrassCurvePrimeCondition_3 (B : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (p : ℕ), W.Δ ≠ 0 → PeriodPairLatticeCondition_2 W → p.Prime → B < p → ZModMatrixCondition_2 W p

def NumberFieldWeierstrassCurveCondition_13 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    ¬ (p : ℤ) ∣ discr F → ZModMatrixCondition W p → ZModMatrixCondition_2 W p

def CorollariesCondition_280 : Prop := NumberFieldWeierstrassCurveCondition_3 → CorollariesCondition_12 → NumberFieldIdealSheafDataCondition → ModularGroupMaxCondition → NumberFieldWeierstrassCurveCondition_13

def RelativeInequalityAtCondition_11 : Prop :=
  RelativeInequalityAtNumberField_4 → NumberFieldWeierstrassCurveCondition_13 → ∀ (c γ : ℕ) (A : ℕ → ℕ), NumberFieldWeierstrassCurveCondition_16 c γ →
    (∀ d, RelativeInequalityAt d (1 / 100) (A d)) → NumberFieldWeierstrassCurveCondition_4 (fun d D => explicitInequalities_3 c γ d (A d) D) ∧
      WeierstrassCurvePrimeCondition_3 (explicitInequalities_3 c γ 1 (A 1) 1)

def NumberFieldWeierstrassCurveCondition_65 : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    ¬ IsIntegral ℤ (jInv W) → PeriodPairLatticeCondition_2 W) ∧ ¬ PeriodPairLatticeCondition_2 (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ)

end Corollaries
