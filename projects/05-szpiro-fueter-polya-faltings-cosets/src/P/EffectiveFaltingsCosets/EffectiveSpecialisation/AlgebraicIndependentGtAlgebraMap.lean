module
public import Mathlib

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
open MvPolynomial

theorem algebraicIndependentGtAlgebraMap_3 {T F : Type} [Field F] [CharZero F] (c : T → F) :
    AlgebraicIndependent ℚ (fun t => algebraMap (MvPowerSeries T F)
      (FractionRing (MvPowerSeries T F))
      (algebraMap F (MvPowerSeries T F) (c t) + MvPowerSeries.X t)) := by
  set σ : MvPolynomial T F →ₐ[F] MvPolynomial T F := aeval fun t => C (c t) + X t with mvPolynomialAeval_76
  set τ : MvPolynomial T F →ₐ[F] MvPolynomial T F := aeval fun t => X t - C (c t)
  have hRingHomIdentity_5 : τ.comp σ = AlgHom.id F _ := by
    ext t
    simp [σ, τ]
  have hσ : Function.Injective σ :=
    Function.LeftInverse.injective (g := τ) fun p => by simpa using DFunLike.congr_fun hRingHomIdentity_5 p
  have aevalEqEvalEval : AlgebraicIndependent ℚ (fun t => (C (c t) + X t : MvPolynomial T F)) := by
    rw [algebraicIndependent_iff_injective_aeval]
    intro p q h
    refine MvPolynomial.map_injective _ (algebraMap ℚ F).injective (hσ ?_)
    rwa [mvPolynomialAeval_76, MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_map_algebraMap]
  let ψ : MvPolynomial T F →ₐ[ℚ] FractionRing (MvPowerSeries T F) :=
    (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))).toRatAlgHom.comp
      ((MvPolynomial.coeToMvPowerSeries.algHom F).restrictScalars ℚ)
  have hψ : Function.Injective ψ :=
    (IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))).comp
      (MvPolynomial.coe_injective T F)
  convert aevalEqEvalEval.map' hψ using 1
  funext t
  simp [ψ]
  rfl

end Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
