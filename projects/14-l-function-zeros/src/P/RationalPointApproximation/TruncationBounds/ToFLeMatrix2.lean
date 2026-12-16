module
public import P.RationalPointApproximation.TruncationBounds.ToFLeMatrix
public import P.RationalPointApproximation.TruncationBounds.SupportMonomialEqRed
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixBound

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

theorem toFLeMatrix_3 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (AlgebraicClosureZMod P)} (hgx : g.map ι = toZeroMatrix x) {y : M.F} {n : ℕ} (hy : IsIntegerStepWithin y n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.matrixLimUnder (toF g) y n ≤ conePairing (Z.resInProof y) (Z.resInProof_2 c (onePointMatrix (toZeroMatrix x))) + Z.ValuationLamCondition c x q := by
  have hG := Z.toFLeMatrix c hg hgx hy hq
  have hd : (toZeroMatrix x).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero
  have hyR := Z.supportMonomialRes_2 hy
  rw [← SaturatedFiltration.natAbsInlBoundEq hd (Z.stepRes c) hyR] at hG
  have hf := SaturatedFiltration.matrixBound_3 hd (Z.stepRes c) (Z.resInProof y)
  have he : Z.resInProof_2 c (onePointMatrix (toZeroMatrix x)) = (Z.stepRes c).fiber (onePointMatrix (toZeroMatrix x)) := rfl
  rw [he]
  linarith

end DepSubalgebraEndDegreeDepData

end ZeroFreeHalfPlane.Field
