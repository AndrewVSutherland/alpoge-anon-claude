import P.ShafarevichVarieties.ReductionOfIdeals.ProjectiveVarieties

set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.D

attribute [local irreducible] elimInr_3 aevalInProof elimInrMonomial

theorem fibTopLt : SmoothHypersurfacesBGtSummandData → CharZeroValuationSubringCondition_4 → ProjectiveVarietiesCondition_16 → ∀ a b, 0 < a → 0 < b → CharZeroMvPolynomialCondition_13 a b := by
  intro o fib evalEqSuccAbove a b ha hb s N n d t E _ _ x ψ top aMemIntermediateField valuationLtOne
  obtain ⟨𝒯, fin, hT⟩ := SubmoduleFinrankCondition.valuationConditionIff x ψ
  obtain ⟨p, m, τ, π, g, algebraicIndependentElim, hAlgebraMapNeZero_2, ga, fr⟩ := fib s N n d a b E (elimInrMonomial x) 𝒯 ha hb aMemIntermediateField fin
    fun T q O pMemIdeal l => ⟨_, 1, valuationLtOne O ((hT O pMemIdeal).1 ⟨T, q, l⟩), (o.aevalInProof _ _ _ _).1.symm⟩
  exact ⟨p, τ, g, evalEqSuccAbove E _ t p m x ψ τ π top algebraicIndependentElim hAlgebraMapNeZero_2 fun O pMemIdeal => by simpa only [hT O pMemIdeal, ValuationCondition] using fr O pMemIdeal,
    fun α => SubmoduleFinrankCondition.isAlgebraicIntermediateField_3 _ _ _ _ (ga α)⟩

end ProjectiveVarieties.D
