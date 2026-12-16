module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.FamRes
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

theorem famRes_2 (𝔟 : SaturatedFamily M) : (Z.famRes 𝔟).FamIsSaturatedCondition := by
  intro α β e
  have key : ∀ a b : O,
      (Z.red (𝔟.b e)).map (linearMulMatrix (ι a) (ι b) e) ≤ Z.red (𝔟.b (e + 1)) := by
    intro a b
    have h1 := Z.polynomialIdentityBound (linearMulMatrix a b e) (𝔟.b e)
    rw [matrixIdentity_130] at h1
    refine h1.trans (Z.red.monotone ?_)
    simp only [toF]
    rw [matrixIdentity_130]
    exact 𝔟.sat.mul _ _ e
  have hsplit : linearMulMatrix α β e = α • linearMulMatrix (1 : AlgebraicClosureZMod P) 0 e + β • linearMulMatrix (0 : AlgebraicClosureZMod P) 1 e := by
    ext i j
    simp only [linearMulMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  show (Z.red (𝔟.b e)).map (linearMulMatrix α β e) ≤ Z.red (𝔟.b (e + 1))
  rw [hsplit]
  refine (PadicValIntPureTheory.addBound_21 _ _ _).trans (sup_le ?_ ?_)
  · refine (SubmoduleSystem.Sub.matrixLeS _ _ _).trans ?_
    simpa using key 1 0
  · refine (SubmoduleSystem.Sub.matrixLeS _ _ _).trans ?_
    simpa using key 0 1

end DepSubalgebraEndDegreeDepData

end ZeroFreeHalfPlane.Field
