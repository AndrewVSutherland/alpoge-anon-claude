module
public import P.EffectiveFaltingsCosets.RegularPowerSeries.RegAtIdentity

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent

instance instIsDomainMvPowerSeries {σ R : Type} [CommRing R] [IsDomain R] :
    IsDomain (MvPowerSeries σ R) :=
  NoZeroDivisors.to_isDomain _

abbrev FractionRingMvPowerSeriesCarrier (F : Type) [Field F] (d : ℕ) : Type :=
  FractionRing (MvPowerSeries (Fin d) (AlgebraicClosure F))

abbrev intermediateFieldAlgebraicClosure_3 {ι T F : Type} [Field F] {r d : ℕ}
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (w : ι → MvPowerSeries T F) (pointSubmodule : Fin (r + 1) → ι) :
    IntermediateField (AlgebraicClosure F) (FractionRingMvPowerSeriesCarrier F d) :=
  IntermediateField.adjoin (AlgebraicClosure F)
    (Set.range fun l =>
      algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (FractionRingMvPowerSeriesCarrier F d) (Φ (w (pointSubmodule l))))

end Corollaries.GeneratedCotangent
