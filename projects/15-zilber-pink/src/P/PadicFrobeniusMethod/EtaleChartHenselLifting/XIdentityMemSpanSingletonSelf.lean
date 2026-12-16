import P.PadicFrobeniusMethod.EtaleChartHenselLifting.DotProductNegDvdZero
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.MemSpanSingletonSelf
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.IsOpenConvexCondition
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices
open PureShimura.FrobeniusLifts (PadEtaleLamValuationBoundLeData valuationBound_17 elimMono_2 flatInProof_2 spanInProof_3 atomBound spanInProof_2 flatStarIdentity Et cEqZero)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ Λ' : ChevalleyGroups.LtImpl l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : HasDerivAtCondition n m R} {b : HasDerivAtCondition n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : FlipCondition n A}
  {Z Z' : MatrixMvPolynomialCondition n A}
variable {s : ℤ} {c : A} {u : FlipCondition n A} {ν : Fin l → ℤ}
theorem xIdentityMemSpanSingletonSelf : MvPolynomialTopCondition_104 := PureShimura.PadicEtaleCharts.ValuationSubringLiftCondition.up ( mvPolynomialTop_5 fun _ _ _ _ _ _ _ K _ _ _ _ _ _ _ _ _ _ w natDegreeEqQ _ I _ _ _ _ _ P complexCondition f =>
  ⟨K.subalgebraEqDerivationSubmodule I.ok.1 P I.ok.2.2 f, fun _ q _ h => have := P.2
    (K.mvPolynomialSubmodule_4 I.ok.1 P I.ok.2.2 f q w.2.1 (xIdentity_32 (mem_span_singleton_self _) (powDivisibility_6 w) (spanInProof_3 complexCondition natDegreeEqQ)) h).2⟩)
end PureShimura.PadicEtaleCharts.IsOpenConvexCondition
