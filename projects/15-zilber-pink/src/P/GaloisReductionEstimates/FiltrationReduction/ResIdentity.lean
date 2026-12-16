module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData
open ArithmeticProofFramework RadialMetricAction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

theorem resIdentity_10 (A : ℝ≥0) (y : M.F) : Z.resInProof (y.truncate A) = (Z.resInProof y).truncate A :=
  L2Filtration.stepIdentityApplyIteEq_2 _ _ _ A y

theorem resIdentity (t : ℝ≥0) (y : M.F) : Z.resInProof (t • y) = t • Z.resInProof y :=
  L2Filtration.lipschitzWithMkOneEq _ _ _ t y

theorem resIdentity_6 (y : M.F) : Z.resInProof y.shiftByNegFirstMoment = (Z.resInProof y).shiftByNegFirstMoment := by
  unfold L2Filtration.shiftByNegFirstMoment
  rw [(Z.resIdentity_2 y).1]
  exact L2Filtration.xEqY_3 dense_univ fun a _ => by simp only [resInProof, L2Filtration.stepIdentity_2, L2Filtration.natAbsEqStep]

end ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData
