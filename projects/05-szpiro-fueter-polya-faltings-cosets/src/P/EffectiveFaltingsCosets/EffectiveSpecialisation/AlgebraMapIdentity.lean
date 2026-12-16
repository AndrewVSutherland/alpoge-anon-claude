module
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.Chart

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
open NumberField MvPolynomial

theorem aevalEqAlgebraMap_12 {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : IsAlgClosedCharZeroCondition_2 k r)
    {σ F : Type} [Field F] [Algebra k F]
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries σ F))
    (u : Fin (r + 1) → MvPowerSeries σ F) (mvPowerSeries_47 : ∀ l, e (Z.ξ l) = algebraMap _ _ (u l))
    (p : MvPolynomial (Fin (r + 1)) k) :
    e (aeval Z.ξ p) = algebraMap _ _ (aeval u p) := by
  rw [MvPolynomial.comp_aeval_apply]
  simp only [mvPowerSeries_47]
  exact MvPolynomial.aeval_algebraMap_apply (FractionRing (MvPowerSeries σ F)) u p

theorem algebraMapIdentity_188 {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : IsAlgClosedCharZeroCondition_2 k r)
    {carrierInProof_17 : Type} {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} (ω : MvPolynomialHomogeneousIsData_2 ρ) {σ F : Type} [Field F]
    [Algebra k F] (e : Z.K →ₐ[k] FractionRing (MvPowerSeries σ F))
    (u : Fin (r + 1) → MvPowerSeries σ F) (mvPowerSeries_47 : ∀ l, e (Z.ξ l) = algebraMap _ _ (u l))
    (ν : Fin Z.n → σ)
    (hmaxIdx : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries σ F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (a : Fin ω.g) (s : Fin Z.n) :
    e (Z.natDegreeIdentity ω a (Z.D s)) =
      algebraMap _ _ (∑ l, aeval u (ω.c a Z.o l) * MvPowerSeries.pderiv (ν s) (u l)) := by
  simp only [IsAlgClosedCharZeroCondition_2.natDegreeIdentity, map_sum, map_mul, aevalEqAlgebraMap_12 Z e u mvPowerSeries_47, hmaxIdx s _ _ (mvPowerSeries_47 _)]

end Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
