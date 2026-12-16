import P.PadicFrobeniusMethod.FormalEtaleness.MvPowerSeriesIsRegular
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.ValuationEqMinpoly
import P.IntegralShimuraModels.EtaleCompletions.Noeth

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts
open PadicFrobenius

instance : E.OutSurjectiveEtaleAdicCompletion := ⟨EqLiftRingHomFactorPowTheory.etaleEqRingHom⟩
theorem analyticAtIdentity : IdealIsAdicCompleteCondition := fun _ _ _ _ _ _ _ _ _ c h _ a m => E.analyticAtIdentity c h a m
theorem ex : SubmonoidSubmoduleCondition := fun _ _ _ _ _ => E.ex
theorem toAffinePoint : PrimeMatrixCondition := fun _ _ _ _ _ _ _ _ _ => E.toAffinePoint
theorem inlEqOne : EtaleIsNoetherianRingCondition := fun _ _ _ _ => E.inlEqOne
def PadEtaleLamMvPolynomialMvPowerData.pMemIdeal {p m : ℕ} {W V : Type} [CommRing W] [CommRing V] (U : PadEtaleLamMvPolynomialMvPowerData p W m) (π : U.S →+* V) (c : IsRegularIsAdicCompleteCondition p V) (h : EtaleIdealCondition p π) : PadEtaleLamMvPolynomialMvPowerData p W m where
  S := V
  j := π.comp U.j
  t i := π (U.t i)
  pad := c
  etaleLam := MvPolynomial.comp_eval₂Hom U.j U.t π ▸ E.Et.comp U.etaleLam h
theorem padEtaleLam_2 : ProdSymCondition := fun _ _ _ _ U w => ⟨E.isNoetherianRingInProof_3 w U.pad U.etaleLam, E.idealMembership w U.etaleLam, fun _ => E.mvPolynomialEqAeval w U.pad U.etaleLam,
  fun f d => E.totalDegreeIffEval w U.pad U.etaleLam f fun z a => d z a trivial,
  fun h => let ⟨_, _, π, a, b, c⟩ := E.detLog U.pad.1 h; ⟨U.pMemIdeal π a b, π, ⟨rfl, fun _ => rfl⟩, c⟩, E.existsCompleteOrthogonalIdempotents w U.pad U.etaleLam⟩

end PureShimura.PadicEtaleCharts
