import P.TranscendenceValuations.DualDerivationBases.PosLogLogHeight
import P.TranscendenceValuations.ResidueMaps.TransitionMap
import P.TranscendenceValuations.SmoothHypersurfaceCharts.MvPolynomialIffHyperfilter

set_option autoImplicit false
noncomputable section
namespace submoduleInProof_65.ValueGroupZeroLtIffTheory

theorem existsValuationSubringAlgebraMap : submoduleInProof_65.UltrafilterFilterCondition := by
  intro Ω R _ _ _ _
  refine ⟨fun A q hY h => existsValuationSubringAlgebraMap_2 A q hY h, fun ι _ y f h => ?_⟩
  obtain ⟨T, hT⟩ := valuationLeMul (Ω := Ω) y f fun hf O hO hlt => by
    have pos : (⊥ : O.ValueGroup) < O.valuation f :=
      lt_of_le_of_lt bot_le (zero_lt_iff.2 ((map_ne_zero O.valuation).2 hf))
    exact absurd (h O hO) (not_le.2 ((Finset.sup_lt_iff pos).2 fun i _ => hlt i))
  exact ⟨T, fun O => hT O _ _ (UniformBounds.oneBound_2 _ O) (fun c m => UniformBounds.heightBound (fun c : T => algebraMap Ω R c) O ⟨c, m⟩)
    (UniformBounds.valuationBound_24 O y)⟩

end submoduleInProof_65.ValueGroupZeroLtIffTheory
