import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PadNat
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.PrimeSubalgebraCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialPointFrobenius
open Matrix Finset Dt PureShimura.L Complex
open matrixInProof_3 (Frame EtaleCoordinates Over DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open PadicFrobenius (padicAlgCl MatrixLiftCondition PrimrecPrimrecRelCondition repEqZero submoduleInProof_38 distLeAdd AddSubgroupMonoEqZeroOfNegEqZeroOf DerivationSubmoduleDiagonalCondition MvPowerSeriesLiftCondition)
variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ}
section
variable {s : matrixInProof_3.DepTauCardDepData} {E : Matrix (Fin s.N) (Fin D.n) ℂ}
variable (F : Frame s y E)
include F
variable (hy : y ∈ D.X)
include hy
end
variable {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] (e : padicAlgCl D C p) {R : Type} [CommRing R]
theorem onePosElimBound (valuationEqMinpoly : PadicFrobenius.CoprimeSubalgebraConditionCondition) (elimBound : PadicFrobenius.SubringCountableCondition) : MvPolynomialTopCondition_56 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ e _ _ _ a _ => xIdentity_74 e valuationEqMinpoly elimBound a⟩
end PureShimura.SpecialPointFrobenius
