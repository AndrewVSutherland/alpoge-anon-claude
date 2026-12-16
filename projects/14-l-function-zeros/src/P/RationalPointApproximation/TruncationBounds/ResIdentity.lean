module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.ValuationLamCondition
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MonoMonotoneTopValEqData
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.TendstoGtNatAbs
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

theorem resIdentity_16 (c : SaturatedFiltration M) {p : AlgebraicClosureZMod P × AlgebraicClosureZMod P} (hp : p ≠ 0) {p' : 𝔽 × 𝔽} (hp' : p' ≠ 0) :
    (Z.resInProof_2 c p).rankMeasure = (c.fiber p').rankMeasure := by
  refine L2Filtration.leAntisymmStepBoundEq (l := (⊤ : Filter Unit)) tendsto_const_nhds tendsto_const_nhds fun _ a => ?_
  show val (((Z.stepRes c).stepGt_2 p).toL2Filtration.step a) = val ((c.stepGt_2 p').toL2Filtration.step a)
  rw [IsL2Filtration.stepEqApp, IsL2Filtration.stepEqApp, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq, SaturatedFamily.tendstoNhdsUniqueEq _ hp, SaturatedFamily.tendstoNhdsUniqueEq _ hp']
  exact (Z.resIdentity_11 (c.deg a)).2.1

end DepSubalgebraEndDegreeDepData

end ZeroFreeHalfPlane.Field
