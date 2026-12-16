module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedFiltration
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

def famRes (𝔟 : SaturatedFamily M) : GradedFamily R := fun e => Z.red (𝔟.b e)

end DepSubalgebraEndDegreeDepData

end ZeroFreeHalfPlane.Field
