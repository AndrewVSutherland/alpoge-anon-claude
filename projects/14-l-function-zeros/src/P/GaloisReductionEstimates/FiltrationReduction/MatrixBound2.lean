module
public import P.GaloisReductionEstimates.FiltrationReduction.SubmonoidEndHaveIPrime
public import P.RationalPointApproximation.TruncationBounds.MatrixBound

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms Filter

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

theorem matrixBound_283 {k : ℕ} (D : BinaryForms.Data M k) (s : OnePoint (AlgebraicClosureZMod P)) (y : M.F) :
    ∑ v, conePairing (D.z v) y ≤ conePairing ((Z.submonoidEndHaveIPrime D.saturatedFiltration).ringHomBound s) (Z.resInProof y) := by
  rw [Z.resIdentity_23]
  exact Z.matrixBound_26 D (valueNeZero_4 s) y

theorem matrixBound_126 {k : ℕ} (D : BinaryForms.Data M k) (y : M.F) :
    ∑ v, conePairing (D.z v) y ≤ conePairing (Z.submonoidEndHaveIPrime D.saturatedFiltration) (submonoidEnd.coeffEqSupport (haveIPrime_2 P) (Z.resInProof y)) := by
  haveI : Infinite (OnePoint (AlgebraicClosureZMod P)) := Infinite.of_injective _ OnePoint.coe_injective
  refine ge_of_tendsto (submonoidEnd.tendstoGtMatrix (Z.submonoidEndHaveIPrime D.saturatedFiltration) (submonoidEnd.coeffEqSupport (haveIPrime_2 P) (Z.resInProof y)))
    (Eventually.of_forall fun s => ?_)
  rw [submonoidEnd.zIdentity_3]
  exact Z.matrixBound_283 D s y

end DepSubalgebraEndDegreeDepData
end ZeroFreeHalfPlane.Field
