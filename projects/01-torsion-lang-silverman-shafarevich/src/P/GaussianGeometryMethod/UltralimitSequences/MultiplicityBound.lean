module

public import P.GaussianGeometryMethod.UltralimitSequences.CleanHw
public import P.GaussianGeometryMethod.UltralimitSequences.TendstoGtLog

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.AsymptoticsIsLittleOLogIdAtTopTheory
open UltrafilterFilterAtTopUniformOnData
variable {R : UltrafilterFilterAtTopUniformOnData} {a b c : ℕ → ℕ}

variable {r : ℕ} {𝔭 𝔮 : valuationSubringInProof} {u v w : ℕ → ℕ}

theorem multiplicityBound (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) : ∀ᶠ i in (R.U : Filter ℕ), (𝔭.finInf i : ℝ) ≤ 𝔭.u i := by
  filter_upwards [hWeightedHomogeneousComponent.1] with i hu
  cases 𝔭 with
  | fin u => simp [valuationSubringInProof.finInf, valuationSubringInProof.u]
  | inf u => simpa [valuationSubringInProof.finInf] using one_le_two.trans hu

variable (W : DistGtValuationSubringFilterDepth R a b c)

end ArithmeticProofFramework.Ultralimits.AsymptoticsIsLittleOLogIdAtTopTheory
