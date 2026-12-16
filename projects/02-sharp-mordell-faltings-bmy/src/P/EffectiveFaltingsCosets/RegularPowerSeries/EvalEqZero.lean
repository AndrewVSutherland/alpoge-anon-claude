module
public import P.EffectiveFaltingsCosets.RegularPowerSeries.IntermediateFieldAlgebraicClosure

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

variable {ι F : Type} [Field F] {T : Finset ι} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}

theorem evalEqZero_63
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (pointSubmodule : Fin (r + 1) → ι) (z : Fin (r + 1) → F) (o : Fin (r + 1)) (hzo : z o = 1)
    (hxc : ∀ l, x (pointSubmodule l) = z l)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (mvPowerSeriesConstantCoeff_4 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (ψ : subalgebraMvPowerSeries x w →ₐ[F] intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule)
    (hψ : ∀ f, (ψ f : FractionRingMvPowerSeriesCarrier F d) = algebraMap _ (FractionRingMvPowerSeriesCarrier F d) (Φ f))
    (G : MvPolynomial (Fin (r + 1)) (AlgebraicClosure F))
    (hG : aeval (fun l => ψ ⟨w (pointSubmodule l), regAt (pointSubmodule l)⟩) G = 0) :
    eval (fun l => algebraMap F (AlgebraicClosure F) (z l) /
      algebraMap F (AlgebraicClosure F) (z o)) G = 0 := by
  set E := AlgebraicClosure F
  set A := MvPowerSeries (Fin d) E
  set M := FractionRingMvPowerSeriesCarrier F d
  have h1 : aeval (fun l => algebraMap A M (Φ (w (pointSubmodule l)))) G = 0 := by
    have h := congrArg (IntermediateField.val (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule)) hG
    rw [map_zero, comp_aeval_apply] at h
    simpa only [IntermediateField.coe_val, hψ] using h
  have h2 : aeval (fun l => Φ (w (pointSubmodule l))) G = 0 := by
    apply IsFractionRing.injective A M
    rw [map_zero, ← h1]
    exact comp_aeval_apply _ (IsScalarTower.toAlgHom E A M) G
  have h3 := congrArg (MvPowerSeries.constantCoeff (σ := Fin d) (R := E)) h2
  rw [map_aeval, map_zero] at h3
  have hc : (MvPowerSeries.constantCoeff (σ := Fin d) (R := E)).comp (algebraMap E A) =
      RingHom.id E := by
    ext a
    simp [A, MvPowerSeries.algebraMap_apply]
  rw [hc] at h3
  simp only [coe_eval₂Hom, mvPowerSeriesConstantCoeff_4, hw0, hxc] at h3
  simp only [hzo, map_one, div_one]
  exact h3

end Corollaries.GeneratedCotangent
