import P.PadicFrobeniusMethod.EtaleChartHenselLifting.PadMemSpanSingletonSelf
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
variable {U V : PadEtaleLamMvPolynomialMvPowerData p W m} {σ : W →+* W}
local notation "mk" => Ideal.Quotient.mk
namespace submoduleSubmonoidEnd
variable (K : submoduleSubmonoidEnd p H μ) (ok : a.SubringLamCondition p H μ ⊤)
include K ok
variable (el : IdealIsAdicCompleteCondition) (mvPolynomialSubring : IsHausdorffCondition) (w : valuationSubringInProof_5 p W) (natDegreeEqQ : Lift p σ)
include el mvPolynomialSubring w natDegreeEqQ
end submoduleSubmonoidEnd
theorem xIdentity_101 (el : IdealIsAdicCompleteCondition) (mvPolynomialSubring : IsHausdorffCondition) : MvPolynomialTopCondition_16 := PureShimura.PadicEtaleCharts.ValuationSubringLiftCondition.up ( mvPolynomialTop_5 fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ e _ _ w natDegreeEqQ => by
  subst e
  exact ⟨K.xIdentity_77 ok el mvPolynomialSubring w natDegreeEqQ, fun _ I => ⟨K.existsPadPairIdentity el mvPolynomialSubring w natDegreeEqQ I, fun _ _ _ z _ => K.iffPairIdentityAevalIdentity ok I z⟩⟩)
end PureShimura.PadicEtaleCharts.IsOpenConvexCondition
