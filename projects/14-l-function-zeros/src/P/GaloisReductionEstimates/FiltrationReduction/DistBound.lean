module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
import P.Framework.SubmoduleSystems.CAT0Geometry.DistBound

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData
open ArithmeticProofFramework RadialMetricAction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

@[simp] theorem resEqRed (y : M.F) (a : ℝ) : (Z.resInProof y).step a = Z.red (y.step a) :=
  L2Filtration.stepIdentity_2 _ _ _ y a

theorem resIdentity_2 (y : M.F) : (Z.resInProof y).firstMoment = y.firstMoment ∧ radius (Z.resInProof y) = radius y := by
  have hn : radius (Z.resInProof y) = radius y :=
    (L2Filtration.matrixIdentity_18 (Z.red (κ := Unit)) (fun S => Z.finrankBoundPolynomialIdentity S) Z.redEqTop y y).2
  refine ⟨?_, hn⟩
  have hip : conePairing (Z.resInProof y) (Z.resInProof y) ≤ conePairing y y := by
    unfold conePairing
    rw [dist_self, dist_self, hn]
  have hl : L2Filtration.jointRankMeasure (Z.resInProof y) (Z.resInProof y) = L2Filtration.jointRankMeasure y y :=
    L2Filtration.InfEqLeftStepTheory.distEq (Z.red (κ := Unit)) (fun S => Z.finrankBoundPolynomialIdentity S) Z.redEqTop hip
  simp only [L2Filtration.firstMoment, L2Filtration.rankMeasure, hl]

theorem matrixBound_4 (x y : M.F) : conePairing x y ≤ conePairing (Z.resInProof x) (Z.resInProof y) :=
  (L2Filtration.matrixIdentity_18 (Z.red (κ := Unit)) (fun S => Z.finrankBoundPolynomialIdentity S) Z.redEqTop x y).1

theorem distBound_9 (y y' : M.F) : dist (Z.resInProof y) (Z.resInProof y') ≤ dist y y' := by
  have h := (L2Filtration.lipschitzWithInProof (Z.red (κ := Unit)) (fun S => Z.finrankBoundPolynomialIdentity S) Z.redEqTop).dist_le_mul y y'
  rw [NNReal.coe_one, one_mul] at h
  exact h

end ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData
