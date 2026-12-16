module
public import P.GaloisReductionEstimates.FiltrationReduction.SubmonoidEndHaveIPrime
public import P.RationalPointApproximation.TruncationBounds.ToFLeStepRes
public import P.RationalPointApproximation.TruncationBounds.SupportMonomialEqRed
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.PullEqMul

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

theorem toFLeSubmonoidEnd_3 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (AlgebraicClosureZMod P)} (hgx : g.map ι = toZeroMatrix x) {y : M.F} {n : ℕ} (hy : IsIntegerStepWithin y n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.matrixLimUnder (toF g) y n ≤ submonoidEnd.isIntegralToSubring x (Z.resInProof y) (Z.submonoidEndHaveIPrime c) + Z.ValuationLamCondition c x q := by
  have hd : (toZeroMatrix x).det ≠ 0 := by cases x <;> simp [toZeroMatrix, Matrix.det_fin_two]
  rw [Z.submonoidEndEqMatrix, SaturatedFiltration.natAbsInlBoundEq hd (Z.stepRes c) (Z.supportMonomialRes_2 hy)]
  exact Z.toFLeMatrix c hg hgx hy hq

theorem toFLeSubmonoidEnd_5 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (AlgebraicClosureZMod P)} (hgx : g.map ι = toZeroMatrix x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * (n + 2) ≤ q) :
    c.isIntegralToSubring (toF g) z ≤ submonoidEnd.isIntegralToSubring x (Z.resInProof z) (Z.submonoidEndHaveIPrime c) + Z.ValuationLamCondition c x q := by
  rw [Z.submonoidEndEqMatrix]
  exact Z.toFLeStepRes c hg hgx hlo hhi hq

end DepSubalgebraEndDegreeDepData
end ZeroFreeHalfPlane.Field
