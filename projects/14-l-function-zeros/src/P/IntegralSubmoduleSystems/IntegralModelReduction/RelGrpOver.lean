module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings

@[expose] public section

noncomputable section
open scoped ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

def matrixInProof_31 {O : Type} [CommRing O] (u : O) : Matrix (Fin 2) (Fin 2) O := !![1, -u; 0, 1]

namespace PairCondition
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓)

def relGrpOver_3 (𝔟 : SaturatedFamily M) (s : O) (E : ℝ) : ℝ :=
  ⨅ e : ℕ, (B.T.rel (B.grpOver (𝔟.fiber (algebraMap O 𝔽 s, 1)))
    (B.optionEquivLeftEqAeval_3 (monomialRow (s, 1) e) (B.grpOver (𝔟.b e)) ⊔ B.T.scale E (B.grpOver (𝔟.fiber (algebraMap O 𝔽 s, 1))))).toReal

end PairCondition
end ZeroFreeHalfPlane.Field
