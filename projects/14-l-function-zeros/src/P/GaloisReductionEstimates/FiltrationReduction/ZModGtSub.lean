module
public import P.GaloisReductionEstimates.FiltrationReduction.SubmonoidEndHaveIPrime
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixIdentity

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

def zModGtSub (c : SaturatedFiltration M) (k : ℕ) (a₀ : ℝ≥0) : submonoidEnd (haveIPrime_2 P) R := ((k : ℝ≥0) * a₀)⁻¹ • Z.submonoidEndHaveIPrime c

theorem resIdentity_19 (c : SaturatedFiltration M) (k : ℕ) (a₀ : ℝ≥0) (s : OnePoint (AlgebraicClosureZMod P)) :
    (Z.zModGtSub c k a₀).ringHomBound s = ((k : ℝ≥0) * a₀)⁻¹ • Z.resInProof_2 c (homogeneousCoords s) := by
  simp only [zModGtSub, submonoidEnd.matrixMatrixIdentityEq, Z.resIdentity_23]

theorem submonoidEndIdentity_11 (c : SaturatedFiltration M) (k : ℕ) (a₀ : ℝ≥0) (s : OnePoint (AlgebraicClosureZMod P)) (z : R.F) :
    submonoidEnd.isIntegralToSubring s z (Z.zModGtSub c k a₀) = submonoidEnd.isIntegralToSubring s z (Z.submonoidEndHaveIPrime c) / ((k : ℝ) * a₀) := by
  rw [zModGtSub, submonoidEnd.mulIdentity_37, div_eq_inv_mul]
  push_cast
  ring

theorem mulIdentity_134 (c : SaturatedFiltration M) (k : ℕ) (a₀ : ℝ≥0) :
    radius (Z.zModGtSub c k a₀) = radius (Z.submonoidEndHaveIPrime c) / ((k : ℝ) * a₀) := by
  rw [zModGtSub, valuationIdentity_3, div_eq_inv_mul]
  push_cast
  ring

theorem unfoldSubmonoidEnd (c : SaturatedFiltration M) (k : ℕ) (a₀ : ℝ≥0) : (Z.zModGtSub c k a₀).MatrixSubmonoidEndCondition := by
  unfold submonoidEnd.MatrixSubmonoidEndCondition
  rw [zModGtSub, submonoidEnd.matrixIdentity_64]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (Z.haveIPrimeNNRealLe c).1

theorem mulIdentity_553 (c : SaturatedFiltration M) (k : ℕ) (a₀ : ℝ≥0) :
    (Z.zModGtSub c k a₀).ringHomEqSupport = (Z.submonoidEndHaveIPrime c).ringHomEqSupport / ((k : ℝ) * a₀) := by
  unfold submonoidEnd.ringHomEqSupport
  rw [zModGtSub, submonoidEnd.matrixIdentity_64, ENNReal.toReal_mul, ENNReal.coe_toReal, div_eq_inv_mul]
  push_cast
  ring

end DepSubalgebraEndDegreeDepData

end ZeroFreeHalfPlane.Field
