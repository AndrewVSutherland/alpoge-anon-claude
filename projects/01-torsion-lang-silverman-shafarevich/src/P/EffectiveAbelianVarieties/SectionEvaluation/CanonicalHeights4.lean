import P.EffectiveAbelianVarieties.SectionEvaluation.MvPolynomialCardCondition
import P.EffectiveAbelianVarieties.SectionEvaluation.RangeEqIdeal
import P.EffectiveAbelianVarieties.LangSilvermanBound.LogIdentity
import P.EllipticTranscendence.IsogenyEstimates.LogLeFinrank
set_option autoImplicit false

theorem CanonicalHeights.P.canonicalHeights_42 : CanonicalHeights.GroundNumberFieldCondition_17 := by
  intro K L _ _ N le inlInr_2 h
  letI : Algebra K L := (IntermediateField.inclusion le).toAlgebra
  refine CanonicalHeights.P.NotDvdDifferentIdealIffTheory.rangeEqIdeal K L inlInr_2 IsogenyEstimates.F.CountFilterOfPosExistsIsMaximalDvdTheory.discrLeFinrank_3 fun v c => BotLtDvdMulTheory.asIdealEqOne (fun _ => rfl) v ?_
  rintro g ⟨E, a⟩
  refine h _ (AlgEquiv.ofRingEquiv (f := g.1) fun q => map_ratCast g.1 q) (fun m => c ?_) (fun x => g.2 x x.2) ⟨E.p, E.prime, E.e, E.above, fun z l => ?_⟩
  · have k : algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) N ∈ v.asIdeal := m
    rwa [map_natCast] at k
  · have k := a z l
    rw [pow_one] at k
    exact k
