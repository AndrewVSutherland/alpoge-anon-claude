module
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.MeasureTheoryBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n r : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

theorem matrixNonneg_27 {Γ : Type} {Y : MixedSampleSpace → Γ} (hY : Loc Y) {ξ ζ : MonotoneCharZeroCondition p W.M}
    (hξ : ∀ s, IsFixedByStabilizer Y (ξ.ringHomBound s)) (hζ : ∀ u : W.M.F, SubmoduleMatrixSubmoduleSize u → 0 ≤ conePairing (submonoidEnd.coeffEqSupport _ u) ζ) : 0 ≤ conePairing ξ ζ := by
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hlim := submonoidEnd.tendstoGtMatrix (ξ := ξ) (η := ζ)
  refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun s => ?_)
  have h1 := submonoidEnd.matrixBound_5 (ξ := submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (ξ.ringHomBound s)) (η := ζ) (s := s)
  rw [submonoidEnd.zIdentity_3] at h1
  exact (hζ _ ((hξ s).impMono hY)).trans h1

end ArtinLSeries.ProjectiveLineCones.MeasureTheoryBigOperatorsTheory
