import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.IsLocalRingPrimeRegEqLocusData
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring3
import P.PadicFrobeniusMethod.FormalEtaleness.MvPowerSeriesConstantCoeff
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
open IsLocalRing
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : LtImpl l}
variable {p : ℕ} {W : Type} [CommRing W] [IsLocalRing W] {σ : W →+* W}
theorem matrixSubringLeRfl (elimBound : PadicFrobenius.SubringCountableCondition) : PadicEtaleCharts.MvPolynomialTopCondition_121 := fun s => by
  obtain ⟨c, -, hc⟩ := s.hH.1.matrixSubring_3
  refine ⟨c + 17, by omega, ?_⟩
  rintro p e rfl hp k S
  obtain ⟨γ, δ⟩ := hc c le_rfl _ ((elimBoundIdeal elimBound e).cardEqAlgebraMap (by omega))
  exact evalConditionIdentity (elimBoundIdeal elimBound e) (by omega) γ δ
end PureShimura.ChevalleyGroups
