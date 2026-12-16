module
public import P.EffectiveFaltingsCosets.RegularPowerSeries.RegAtGtCoord
public import P.EffectiveFaltingsCosets.RegularPowerSeries.DIdentity
public import P.EffectiveFaltingsCosets.RegularPowerSeries.AlgebraMapIdentity4

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}

theorem derivationEqMvPowerSeries (hx : Arithmetic.V.EffectiveForm.AevalPderivCondition T mvPolynomialInProof_19 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0) (pointSubmodule : Fin (r + 1) → ι) (cUImpl : Fin d → T → MvPowerSeries T F)
    (hcU : ∀ j t, RegAt x w (cUImpl j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (mvPowerSeriesPderiv_3 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, cUImpl j t * MvPowerSeries.pderiv t f))
    (ψ : subalgebraMvPowerSeries x w →ₐ[F] intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule)
    (hψ : ∀ f, (ψ f : FractionRingMvPowerSeriesCarrier F d) = algebraMap _ (FractionRingMvPowerSeriesCarrier F d) (Φ f)) :
    ∃ Θ : Fin d → Derivation (AlgebraicClosure F) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule), ∀ j f,
      Θ j (ψ f) = ψ ⟨∑ t, cUImpl j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
        regAt_2 (hcU j) fun t =>
          (regAtIff.mp f.2).evalGt_2 hx hw0 hwTImpl hw t⟩ := by
  classical
  choose D hD using fun j : Fin d =>
    algebraMapIdentity_164 (MvPowerSeries.pderiv (R := AlgebraicClosure F) j)
  have hgen : ∀ j (f : subalgebraMvPowerSeries x w),
      D j (algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (FractionRingMvPowerSeriesCarrier F d) (Φ f)) =
        (ψ ⟨∑ t, cUImpl j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
          regAt_2 (hcU j) fun t =>
            (regAtIff.mp f.2).evalGt_2 hx hw0 hwTImpl hw t⟩ : FractionRingMvPowerSeriesCarrier F d) := by
    intro j f
    rw [hD, mvPowerSeriesPderiv_3, hψ]
  have hS : ∀ j, ∀ s ∈ Set.range fun l => algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F))
      (FractionRingMvPowerSeriesCarrier F d) (Φ (w (pointSubmodule l))), D j s ∈ intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule := by
    rintro j _ ⟨l, rfl⟩
    rw [hgen j ⟨w (pointSubmodule l), regAt _⟩]
    exact (ψ _).2
  choose Θ hΘ using fun j => existsDerivationIntermediateField (D j) (hS j)
  refine ⟨Θ, fun j f => Subtype.ext ?_⟩
  rw [hΘ, hψ]
  exact hgen j f

end Corollaries.GeneratedCotangent
