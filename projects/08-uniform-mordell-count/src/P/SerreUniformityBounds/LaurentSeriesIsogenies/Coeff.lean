module
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.CorollariesCondition

@[expose] public section

namespace Corollaries

open PowerSeries

theorem coeffInProof_31 : CorollariesCondition_388 := by
  intro weierstrassPInProof_13 optionEquivLeftInProof_7 hPBound_23 K _ _ p j₀ a b l θ T x₁ toAffinePoint_54 hp hPBound hπ hT h₁ hₗ matrixZMod_46
  obtain ⟨φ, hφ⟩ := weierstrassPInProof_13 K p j₀ a b l θ T x₁ toAffinePoint_54 hp hPBound hπ hT h₁ hₗ matrixZMod_46
  exact ⟨coeff 1 φ, φ, optionEquivLeftInProof_7 K p j₀ a b l θ T x₁ toAffinePoint_54 φ hp hPBound hπ hT h₁ hₗ matrixZMod_46 hφ,
    hPBound_23 K p j₀ a b l θ T x₁ toAffinePoint_54 φ hp hPBound hπ hT h₁ hₗ matrixZMod_46 hφ, hφ.2⟩

end Corollaries
