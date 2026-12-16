import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas3
import P.EffectiveAbelianVarieties.EtaleCoordinates.ProjectiveVarietiesCondition
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable
import P.EffectiveAbelianVarieties.ComplexUniformization.RingAutAlgebraicNumbers
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap2

namespace subringMvPolynomial_2.W.elimInProof_16

open AlgebraicNumberSetting AllData Filter
variable {K : snocLast} {M X : Type} [AddCommGroup M] {F : Set AlgebraicNumbers} {U V : Subgroup (DualCondition K)} {S : Finset AlgebraicNumbers}
  {g g' h h' : DualCondition K}

theorem rangeGt_6 (z : AlgebraicNumbers) : (Set.range fun g : DualCondition K => g.1 z).Finite := by
  have hz : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  refine ((minpoly ℚ z).rootSet_finite AlgebraicNumbers).subset ?_
  rintro _ ⟨g, rfl⟩
  rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hz)]
  have := Polynomial.aeval_algHom_apply (g.1 : AlgebraicNumbers →+* AlgebraicNumbers).toRatAlgHom z (minpoly ℚ z)
  rw [minpoly.aeval, map_zero] at this
  exact this

end subringMvPolynomial_2.W.elimInProof_16
