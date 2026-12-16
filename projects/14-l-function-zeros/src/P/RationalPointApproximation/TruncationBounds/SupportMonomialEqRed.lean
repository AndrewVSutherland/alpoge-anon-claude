module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.GaloisGeometryBaseChange.MatrixProductPolynomials.RedEqSupportMonomial

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData
open ArithmeticProofFramework RadialMetricAction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

theorem supportMonomialRes_2 {z : M.F} {R' : ℕ} (h : BinaryForms.IsIntegerStepWithin z R') : BinaryForms.IsIntegerStepWithin (Z.resInProof z) R' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [resEqRed, resEqRed, h1 a]
  · rw [resEqRed, h2]
    exact redEqTop_4 Z
  · rw [resEqRed, h3]
    exact redEqBot_2 Z

theorem supportMonomialEqRed (z : M.F) (R' : ℕ) : BinaryForms.mulEqPrime (Z.resInProof z) R' = Z.red (BinaryForms.mulEqPrime z R') := by
  unfold BinaryForms.mulEqPrime
  rw [redEqSupportMonomial]
  simp only [resEqRed]

end ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData
