module
public import P.EffectiveFaltingsCosets.RegularPowerSeries.IntermediateFieldAlgebraicClosure

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] {T : Finset ι}
  {mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}
variable {k : Type} [Field k] [Algebra k F] {carrierInProof_17 : Type} {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k}

omit [Fintype ι] [DecidableEq ι] in
theorem pointSubmoduleEqOne (pointSubmodule : Fin (r + 1) → ι) (o : Fin (r + 1)) (hwo : w (pointSubmodule o) = 1)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : subalgebraMvPowerSeries x w →ₐ[F] intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule) :
    ψ ⟨w (pointSubmodule o), regAt (pointSubmodule o)⟩ = 1 := by
  rw [show (⟨w (pointSubmodule o), regAt (pointSubmodule o)⟩ : subalgebraMvPowerSeries x w) = 1 from
    Subtype.ext hwo, map_one]

omit [Fintype ι] [DecidableEq ι] in
theorem intermediateFieldEqTop_14 (pointSubmodule : Fin (r + 1) → ι)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : subalgebraMvPowerSeries x w →ₐ[F] intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule)
    (hψ : ∀ f, (ψ f : FractionRingMvPowerSeriesCarrier F d) = algebraMap _ (FractionRingMvPowerSeriesCarrier F d) (Φ f)) :
    IntermediateField.adjoin (AlgebraicClosure F)
      (Set.range fun l => ψ ⟨w (pointSubmodule l), regAt (pointSubmodule l)⟩) = ⊤ := by
  have hcomp : (Subtype.val ∘ fun l => ψ ⟨w (pointSubmodule l), regAt (pointSubmodule l)⟩) =
      fun l =>
        algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (FractionRingMvPowerSeriesCarrier F d) (Φ (w (pointSubmodule l))) :=
    funext fun l => hψ _
  apply IntermediateField.lift_injective (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp, hcomp]

omit [Fintype ι] [DecidableEq ι] in
theorem aevalEqZero_41 (pointSubmodule : Fin (r + 1) → ι)
    (hAevalGt_3 : ∀ i, aeval (fun l => w (pointSubmodule l)) (ρ i) = 0)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : subalgebraMvPowerSeries x w →ₐ[F] intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule) (i : carrierInProof_17) :
    aeval (fun l => ψ ⟨w (pointSubmodule l), regAt (pointSubmodule l)⟩)
      (map (algebraMap k (AlgebraicClosure F)) (ρ i)) = 0 := by
  let p : Fin (r + 1) → subalgebraMvPowerSeries x w := fun l => ⟨w (pointSubmodule l), regAt (pointSubmodule l)⟩
  have hvalImpl : aeval p (ρ i) = 0 := by
    apply Subtype.ext
    have hvImpl := MvPolynomial.comp_aeval_apply (R := k) p
      ((subalgebraMvPowerSeries x w).val.restrictScalars k) (ρ i)
    simp only [AlgHom.restrictScalars_apply, Subalgebra.coe_val] at hvImpl
    rw [hvImpl]
    exact hAevalGt_3 i
  rw [MvPolynomial.aeval_map_algebraMap]
  have : IsScalarTower k F (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k (AlgebraicClosure F) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule),
      IsScalarTower.algebraMap_apply F (AlgebraicClosure F) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule),
      IsScalarTower.algebraMap_apply k F (AlgebraicClosure F)]
  have hContinuousAtEqContinuousAtConst := MvPolynomial.comp_aeval_apply (R := k) p (ψ.restrictScalars k) (ρ i)
  simp only [hvalImpl, map_zero] at hContinuousAtEqContinuousAtConst
  exact hContinuousAtEqContinuousAtConst.symm

end Corollaries.GeneratedCotangent
