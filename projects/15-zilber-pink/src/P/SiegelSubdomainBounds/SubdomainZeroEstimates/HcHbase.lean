import Mathlib
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.DifferentiableOnVanishingIdeal
set_option autoImplicit false

namespace SiegelModularVarieties

theorem hcHbase : SubmoduleMatrixSpanBoundCondition_3 := by
  intro baseInProof_25 hRed hbaseInProof_4 g
  obtain ⟨c, hc, homogeneousComponentMemMove⟩ := hRed g
  obtain ⟨c', η, hc', hCInProof_5, hη, logInProof_154⟩ := hbaseInProof_4 g c hc
  obtain ⟨M₀, hOneBound_23, hlev⟩ := baseInProof_25 g c' hc'
  refine ⟨M₀, hOneBound_23, fun M hM hdvd => ?_⟩
  obtain ⟨h4, 𝒯, hbase⟩ := hlev M hM hdvd
  exact ⟨𝒯, hM, h4, c, c', η, hc', hCInProof_5, hη, homogeneousComponentMemMove, logInProof_154, hbase⟩

end SiegelModularVarieties
