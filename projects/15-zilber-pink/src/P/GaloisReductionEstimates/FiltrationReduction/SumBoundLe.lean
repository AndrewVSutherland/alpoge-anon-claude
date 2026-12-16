module
public import P.GaloisReductionEstimates.FiltrationReduction.SubmonoidEndHaveIPrime
public import P.GaloisReductionEstimates.FiltrationReduction.FlatCondition

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

theorem sumBound_42 (c : SaturatedFiltration M) (V : Finset (OnePoint (AlgebraicClosureZMod P))) (q : ℕ) :
    (Z.submonoidEndHaveIPrime c).ringHomEqSupport + ∑ x ∈ V, Z.ValuationLamCondition c x q ≤ c.ringHomEqSupport := by
  have h1 := Z.FlatCondition c V q
  have h2 := (Z.haveIPrimeNNRealLe c).2
  linarith

theorem sumBoundLe (c : SaturatedFiltration M) : (Z.submonoidEndHaveIPrime c).ringHomEqSupport ≤ c.ringHomEqSupport := by
  simpa using Z.sumBound_42 c ∅ 0

end DepSubalgebraEndDegreeDepData
end ZeroFreeHalfPlane.Field
