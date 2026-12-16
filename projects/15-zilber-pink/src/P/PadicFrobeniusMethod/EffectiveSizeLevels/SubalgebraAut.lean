import P.PadicFrobeniusMethod.FrobeniusLiftConnections.ComapSubmodule
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.ExplicitInequalities
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SubringIsAdicComplete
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
variable {g g' s s' : FlipCondition n R} {w w' : diagonalFMembershipDiagonal l}
theorem subalgebraAut : MvPolynomialTopCondition_3 :=
  PureShimuraBounds.EffectiveWitnesses.impCoprimeFactorialOfLt comapIdentityConnectedComponentIn (PureShimuraBounds.subalgebraInProof_2.localResolutionDataNeZero PureShimuraBounds.EffectiveWitnesses.submoduleCompletion_6).aut
end PureShimura.ChevalleyGroups
