module
public import P.SerreUniformityBounds.JInvariantValuations.RelativeInequalityAtCondition
public import P.SerreUniformityBounds.JInvariantValuations.CorollariesCondition2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module
open scoped MatrixGroups Classical

def NumberFieldWeierstrassCurveCondition_73 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    corollariesInProof_4 ≤ p → 720 * finrank ℚ F < p → ¬ ZModMatrixCondition W p →
      heightOneSpectrumValuation_3 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + log p ^ 2

def CorollariesCondition_429 : Prop :=
  FInProof_2 → PrimeSubgroupCondition → PrimeSubgroupCondition_3 → NumberFieldWeierstrassCurveCondition_38 → NumberFieldIsGaloisCondition_12 →
    NumberFieldWeierstrassCurveCondition → NumberFieldWeierstrassCurveCondition_27 → NumberFieldWeierstrassCurveCondition_51 → NumberFieldWeierstrassCurveCondition_7 → NumberFieldWeierstrassCurveCondition_73 →
      NumberFieldWeierstrassCurveCondition_26

end Corollaries
