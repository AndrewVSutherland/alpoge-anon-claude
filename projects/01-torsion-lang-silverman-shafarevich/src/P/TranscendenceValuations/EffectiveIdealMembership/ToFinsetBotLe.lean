import P.TranscendenceValuations.EffectiveIdealMembership.LiminfIsProbabilityMeasure
import P.TranscendenceValuations.EffectiveIdealMembership.DegreeDistinct

set_option autoImplicit false
namespace subgroupInProof_32.DegreeCDegreeLeIffTheory

theorem toFinsetBotLe : subgroupInProof_32.LiminfLimUnderTheory.IsNoetherianRingMonomialOrder := fun _ k _ _ _ _ _ m J => by
  obtain ⟨G, f, h⟩ := degreeDistinct (k := k) m J ⊥
  exact ⟨f.toFinset, fun φ p q z => (h φ bot_le p q z).imp fun _ a => ⟨f.mem_toFinset.2 a.1, a.2⟩⟩

end subgroupInProof_32.DegreeCDegreeLeIffTheory
