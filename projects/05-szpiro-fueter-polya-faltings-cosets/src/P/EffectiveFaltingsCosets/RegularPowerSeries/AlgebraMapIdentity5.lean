module
public import P.EffectiveFaltingsCosets.RegularPowerSeries.IntermediateFieldAlgebraicClosure
public import P.EffectiveFaltingsCosets.RegularPowerSeries.FEqAlgebraMap

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

variable {ι F : Type} [Field F] {T : Finset ι} {x : ι → F} {w : ι → MvPowerSeries T F}
  {r d : ℕ}

theorem algebraMapIdentity_113 [CharZero F] (pointSubmodule : Fin (r + 1) → ι)
    (cUImpl : Fin d → T → MvPowerSeries T F)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (mvPowerSeriesConstantCoeff_4 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (mvPowerSeriesPderiv_3 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, cUImpl j t * MvPowerSeries.pderiv t f))
    (ψ : subalgebraMvPowerSeries x w →ₐ[F] intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule)
    (hψ : ∀ f, (ψ f : FractionRingMvPowerSeriesCarrier F d) = algebraMap _ (FractionRingMvPowerSeriesCarrier F d) (Φ f))
    (g : subalgebraMvPowerSeries x w)
    (hg : ∀ j, ∑ t, cUImpl j t * MvPowerSeries.pderiv t (g : MvPowerSeries T F) = 0) :
    ψ g = algebraMap (AlgebraicClosure F) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule)
      (algebraMap F (AlgebraicClosure F)
        (MvPowerSeries.constantCoeff (g : MvPowerSeries T F))) := by
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have hD : ∀ j, MvPowerSeries.pderiv j (Φ (g : MvPowerSeries T F)) = 0 := fun j => by
    rw [mvPowerSeriesPderiv_3, hg j, map_zero]
  have hc := fEqAlgebraMap (Φ (g : MvPowerSeries T F)) hD
  rw [mvPowerSeriesConstantCoeff_4] at hc
  apply Subtype.ext
  rw [hψ, hc, ← IsScalarTower.algebraMap_apply]
  rfl

end Corollaries.GeneratedCotangent
