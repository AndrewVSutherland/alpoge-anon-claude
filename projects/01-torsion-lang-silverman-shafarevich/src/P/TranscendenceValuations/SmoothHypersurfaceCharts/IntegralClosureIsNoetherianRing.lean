import P.TranscendenceValuations.SmoothHypersurfaceCharts.Tangent
import P.TranscendenceValuations.SmoothHypersurfaceCharts.ValuationSubringIntegralClosure
import P.TranscendenceValuations.SmoothHypersurfaceCharts.DifferentialMapCoeffs
set_option autoImplicit false

namespace ProjectiveVarieties.K

theorem submonoidInProof.ex (o : SmoothHypersurfacesProjectiveData) {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] (A : Subalgebra k E) (fg : A.FG)
    (fr : IsFractionRing A E) : ∃ 𝓛, submonoidInProof.HasDerivAtCondition A 𝓛 := by
  have singleMembership := o.projectiveVarieties_4 k E A fg
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 fg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Module.Finite A (integralClosure A E) := singleMembership
  have : IsNoetherianRing (integralClosure A E) := Algebra.FiniteType.isNoetherianRing A _
  have : IsFractionRing (integralClosure A E) E := integralClosure.isFractionRing_of_finite_extension E E
  refine ⟨{O | ProjectiveVarieties.B.LieToRCondition.IsOpenIsConnectedCondition (integralClosure A E) O}, fun O h => ⟨⟨h.1, (ProjectiveVarieties.IsFractionalOfFgMapCoeffsCTheory.detLog A 0 (fun _ _ => isIntegral_zero) O h.2).1⟩,
    fun a ha => ProjectiveVarieties.B.LieToRCondition.IsOpenIsConnectedCondition.intermediateFieldGt h (algebraMap A (integralClosure A E) ⟨a, ha⟩)⟩, fun f => ?_,
    fun δ hδ O h => (ProjectiveVarieties.IsFractionalOfFgMapCoeffsCTheory.detLog A δ (o.projectiveVarieties_5 k E A fg δ hδ) O h.2).2, fun q hq O hO => ?_⟩
  · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := integralClosure A E) f
    have b0Impl := nonZeroDivisors.ne_zero hb
    refine (ProjectiveVarieties.B.LieToRCondition.fin (K := E) b0Impl).subset fun O h => ⟨h.1, fun h1 => h.2 ((h.1.2 _).2 ⟨a, b, h1, ?_⟩)⟩
    exact div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective (integralClosure A E) E)).2 b0Impl)
  · exact ProjectiveVarieties.B.LieToRCondition.zModIff (R := A) O (fun r => hO r r.2)
      (ProjectiveVarieties.IsFractionalOfFgMapCoeffsCTheory.differentiableAtGtTop A fg singleMembership q fun _ _ _ => o.qMemAlgebraMap (integralClosure A E) E q fun O' natDegreeBound h => hq O' ⟨natDegreeBound, h⟩)

theorem submonoidMapInProof : SmoothHypersurfacesProjectiveData → SubringCondition → GenIndexLocRedData := fun o _ _ _ _ _ _ _ _ _ _ _ y μ F fixedFieldMemIcc => submonoidInProof.rangeEqIdeal o (submonoidInProof.ex o) y μ F fixedFieldMemIcc

end ProjectiveVarieties.K
