import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.MinpolyIdentitySubalgebra
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.SubgroupTop
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ExponentiationCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices SplitTorusWeights
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open ChevalleyGroups.Decompositions (subMemSubmodule logBound_4)
open matrixInProof_3 (idealEqFinrank algebraicIndependentEqZero)
open LT.A (valuationSubringArithmeticAction)
variable {n p : ℕ} {A B : Type} [CommRing A] [CommRing B]
variable {l : ℕ} {D : Dt} {𝔱 : CoeffConstantZeroCondition D.n} {H : SingleSubmoduleSpanCoprimeData D.n l} {P : FlipCondition D.n ℂ}
theorem minpolyIdentitySubalgebra_2 : ExponentiationCondition_2 :=
  fun w minpolyIdentity finrankEqProd => PureShimuraBounds.EffectiveWitnesses.subgroupTop (minpolyIdentitySubalgebra w minpolyIdentity finrankEqProd) (PureShimuraBounds.subalgebraInProof_2.subalgebraSubmodule w)
end PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
