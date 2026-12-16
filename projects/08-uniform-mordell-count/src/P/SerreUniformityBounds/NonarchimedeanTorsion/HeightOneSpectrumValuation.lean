module
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition6

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField

theorem heightOneSpectrumValuation_22 : CorollariesCondition_488 := by
  intro argumentInProof_10 filterInProof_55 F _ _ W p K hΔ hp memComplSingletonIff hK complexInProof_16
  by_cases h : ∃ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 ∧ 1 < v.valuation F (jInv W)
  · exact argumentInProof_10 F W p K hΔ hp memComplSingletonIff hK h complexInProof_16
  · push Not at h
    exact filterInProof_55 F W p K hΔ hp memComplSingletonIff hK h complexInProof_16

end Corollaries
