module
public import P.RationalPointApproximation.TruncationBounds.ResIdentity
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixEqZero
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

def haveIPrime_2 (P : Nat.Primes) : Frobenius (AlgebraicClosureZMod P) :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  Frobenius.ofPerfectRing (AlgebraicClosureZMod P) P.1

theorem haveIPrimeEqOne (P : Nat.Primes) : (haveIPrime_2 P).Q 0 = 1 := by
  simp [Frobenius.Q]

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

def submonoidEndHaveIPrime (c : SaturatedFiltration M) : submonoidEnd (haveIPrime_2 P) R := (Z.stepRes c).submonoidEnd_3 (haveIPrime_2 P) 0

theorem resIdentity_23 (c : SaturatedFiltration M) (s : OnePoint (AlgebraicClosureZMod P)) : (Z.submonoidEndHaveIPrime c).ringHomBound s = Z.resInProof_2 c (homogeneousCoords s) := by
  unfold submonoidEndHaveIPrime
  rw [SaturatedFiltration.matrixTendstoNhdsUniqueEq]
  cases s <;> rfl

theorem submonoidEndEqMatrix (c : SaturatedFiltration M) (s : OnePoint (AlgebraicClosureZMod P)) (z : R.F) :
    submonoidEnd.isIntegralToSubring s z (Z.submonoidEndHaveIPrime c) = (Z.stepRes c).isIntegralToSubring (toZeroMatrix s) z := by
  unfold submonoidEndHaveIPrime
  rw [SaturatedFiltration.constSubmonoidEndEq, haveIPrimeEqOne, one_smul, NNReal.coe_one, div_one]
  cases s <;> rfl

theorem haveIPrimeNNRealLe (c : SaturatedFiltration M) : (Z.submonoidEndHaveIPrime c).MatrixSubmonoidEndCondition ∧ (Z.submonoidEndHaveIPrime c).ringHomEqSupport ≤ (Z.stepRes c).ringHomEqSupport := by
  have h := (Z.stepRes c).matrixENNRealLe (Λ := haveIPrime_2 P) 0
  rw [haveIPrimeEqOne, NNReal.coe_one, div_one] at h
  exact h

theorem valueNeZero_4 (s : OnePoint (AlgebraicClosureZMod P)) : homogeneousCoords s ≠ 0 := by
  cases s <;> simp [homogeneousCoords]

theorem submonoidEndOnePointEq_3 (c : SaturatedFiltration M) {p : 𝔽 × 𝔽} (hp : p ≠ 0) : (Z.submonoidEndHaveIPrime c).rankMeasure = (c.fiber p).rankMeasure := by
  rw [← submonoidEnd.arithmeticActionDistinct_2 (Z.submonoidEndHaveIPrime c) OnePoint.infty, resIdentity_23]
  exact Z.resIdentity_16 c (valueNeZero_4 _) hp

theorem submonoidEndOnePointEq (c : SaturatedFiltration M) {p : 𝔽 × 𝔽} (hp : p ≠ 0) : radius (Z.submonoidEndHaveIPrime c) = radius (c.fiber p) := by
  rw [← submonoidEnd.matrixIdentityMatrixEq (Z.submonoidEndHaveIPrime c) OnePoint.infty]
  have h : radius ((Z.submonoidEndHaveIPrime c).ringHomBound OnePoint.infty) ^ 2 = radius (c.fiber p) ^ 2 := by
    rw [L2Filtration.powEqIntegral, L2Filtration.powEqIntegral, submonoidEnd.arithmeticActionDistinct_2, Z.submonoidEndOnePointEq_3 c hp]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h

end DepSubalgebraEndDegreeDepData
end ZeroFreeHalfPlane.Field
