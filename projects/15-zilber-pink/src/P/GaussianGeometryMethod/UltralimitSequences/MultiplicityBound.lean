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
  refine hWeightedHomogeneousComponent.1.mono fun i h2 => ?_
  rcases 𝔭 with u | u
  · simp [valuationSubringInProof.finInf, valuationSubringInProof.u, coeffEqSupport]
  · have : (2 : ℝ) ≤ u i := by exact_mod_cast h2
    simp only [valuationSubringInProof.finInf, valuationSubringInProof.u, Pi.one_apply, Int.cast_one]
    linarith

variable (W : DistGtValuationSubringFilterDepth R a b c)

end ArithmeticProofFramework.Ultralimits.AsymptoticsIsLittleOLogIdAtTopTheory
